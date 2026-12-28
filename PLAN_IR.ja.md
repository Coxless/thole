# 極小 IR カーネル生成計画（天文計算向け・ハイブリッド方式）

## ゴールと背景

隣接リポジトリ `lean-rust-lab/06-mini-fiat-ir` の実験結果（依存ゼロ・`unsafe` ゼロ・警告ゼロの pure Rust を生成し、手書き `01-oracle` と同等以上の性能を達成）を踏まえ、**天文系計算（`PLAN_A.ja.md`）** に適した形で **極小 IR → pure Rust 生成** を `thole` に段階導入する。

### 方針の前提

- **対象ドメイン**: 天文系計算（多項式 / Chebyshev 展開、3D ベクトル・回転行列、座標変換、積分器の 1 ステップ式など）に集中する。
- **ハイブリッド方式**:
  - **IR 生成（内側）**: 純粋な数値カーネル（ホットパス）のみを Lean 4 の極小 IR から生成する。
  - **手書き pure Rust（外側）**: 反復ソルバー（`bisect`, `brent`, `newton`）、カレンダー等の整数分岐ロジック（`cal2jd` / `jd2cal`）、ファイル I/O、エラー型、Python バインディングは従来どおり手書き＋ `thole-oracle` / `Kani` で検証する。
- **再利用と構成（最重要）**: アルゴリズム A が B を呼ぶ際に AST を展開（コピペ生成）せず、**再帰なしの関数モジュール（DAG）** として 1 回だけ出力し、生成された Rust では通常の `#[inline]` 関数呼び出しで再利用する。

`thole` の基本原則（pure Rust・外部エンジン不使用・ランタイムに Lean をリンクしない・`sorry` ゼロ）は [CONCEPT.md](CONCEPT.md) および [VERIFICATION.md](VERIFICATION.md) に従う。

---

## アーキテクチャ（3 階層 IR ＋ `extern` 境界）

```text
Layer 0: 外部プリミティブ (sin, cos, sqrt, atan2 など / TCB・Assumed)
Layer 1: 基礎数値カーネル (IR 生成: poly_horner, chebyshev_eval, sum_neumaier, dot3, cross3, norm3)
Layer 2: 天文の純粋な計算ブロック (IR 生成: rot_x/y/z, mat3_mul_vec3, mat3_mul_mat3, 座標変換コア式)
          └─ Layer 1 を `call`（Rust 関数呼び出し）で再利用（展開しない）
Layer 3: 外側の制御フロー・API (手書き pure Rust: newton/bisect, cal2jd/jd2cal, SPK I/O, Python 連携)
          └─ Layer 2 の生成関数を普通に呼び出す
```

### クレート境界との対応

Lean 側の `Module` 境界を Rust のクレート境界にそのまま揃える。

```text
thole-core   (generated: poly / chebyshev / sum / sign_change)
   ↑
thole-linalg (generated: vec3 / mat3 / rot)
   ↑
天文リポジトリ (generated: precession / ephem 補間 等 + 手書き: cal2jd, newton, I/O)
```

- **同一クレート内**: 同じ `Module` に入れ、`call` で参照する（重複出力ゼロ）。
- **別クレートの下位関数**: `ExternSig`（例: `thole_core::poly_horner`）として宣言して参照し、仕様定理は Lean の `import` で再利用する。

---

## 極小 IR の拡張設計（`06-mini-fiat-ir` からの主な変更点）

`06-mini-fiat-ir` では単一の `Expr` AST を関数ごとに出力していたため、再利用や `FnDef` 間の依存を表現できなかった。本計画では **3 層構造（`Expr` → `FnDef` → `Module`）** に拡張する。

```lean
/-- 外部（手書き Rust / libm / 他クレート）の関数シグネチャ -/
structure ExternSig where
  name   : String
  params : List Ty
  ret    : Ty

/-- 1 つのカーネル関数定義 -/
structure FnDef where
  name   : String
  params : List (String × Ty)
  ret    : Ty
  body   : Expr ret   -- `call` と `externCall` を追加

/-- 再帰なし（DAG）・トポロジカル順のモジュール -/
structure Module where
  externs : List ExternSig
  fns     : List FnDef
```

### 追加する最小の部品

1. **`call`（生成済み関数の呼び出し）**: AST をインライン展開せず、Rust の `foo(a, b)` として出力する。
2. **`externCall`（外部関数の呼び出し）**: `sin`, `cos`, `sqrt`, `atan2` や別クレートの下位関数を宣言だけで呼べるようにする。
3. **再帰禁止（DAG 限定）**: トポロジカル順の `Module` のみ許可することで、停止性証明とコード生成を単純に保つ。
4. **`let` 束縛（局所変数）**: 共通部分式（CSE）や 3×3 回転行列の中間値（`let s = x.sin(); let c = x.cos(); ...`）を自然に表現する。

### 避けること（スコープ外）

- 関数ごとの個別生成によるコード重複・AST の毎回インライン展開
- 相互再帰、高階クロージャ、動的ディスパッチ（`bisect` 等の制御構造は手書き Rust に残す）
- `CodegenRust.lean` の完全な形式健全性証明（当面は TCB として明記し、差分テスト＋負例＋`Kani` で担保する）

---

## 証明と検証の戦略（4 区分）

`VERIFICATION.md` に沿い、すべてのモジュールで以下を明記する。

| 区分 | 内容 |
|---|---|
| **Proved** | `Module` 意味論（下位関数の仕様環境 `fnEnv` を参照するモジュラー証明）。A の証明では B の本体を展開せず、B の仕様定理を再利用する（`sorry` ゼロ）。`FloatLib` による具体値・負例検証も併用。 |
| **Tested** | 生成された pure Rust に対する参照値テスト（`pyerfa` 等）・`thole-oracle`（`bound` / 不変量 + 負例）・差分テスト。 |
| **Assumed** | `CodegenRust`（IR → Rust 文字列出力器）、`rustc` / LLVM と CPU 命令、`extern` 宣言した `libm` 関数（`sin`/`cos`/`sqrt` 等）、未証明の任意長丸め誤差境界。 |
| **Out of scope** | `NaN` / `Inf` / オーバーフロー（一部は `Kani` や単体テストで補完）、複雑な制御フロー、GPU / SIMD intrinsics。 |

---

## 段階的フェーズ計画

各機能は [CONCEPT.md](CONCEPT.md) §3.3 の **5 点セット**（Rust + 参照値テスト / ドキュメント / Python バインディング / Lean 証明 / オラクル検証 + 負例）と組み合わせて進める。

### Phase 0: `lean-rust-lab/06-mini-fiat-ir` の知見固定・配置決め

- [ ] `thole` 内の Lean IR ジェネレータ配置場所を決める（例: `ir/` または `oracle/` と並ぶ独立ディレクトリ）。
  - 既存の `lake build`（依存ゼロ・高速ビルド）を重くしないよう、`FloatLib`（Mathlib 依存）が必要な検証は別ディレクトリ／別プロジェクトに分離する。
- [ ] `scripts/check.sh` への組み込み方（生成物の差分チェック等）を決める。

### Phase 1: DAG モジュール IR の最小プロトタイプ（`dot3` / `norm3`）

- **目的**: 「関数呼び出しによる再利用」「`externCall`」「モジュラー証明」が一気通貫で動くことを最小例で確認する。
- **対象カーネル**:
  - `dot3(a, b) -> f64`
  - `norm3(a) -> f64`（`dot3` を `call` し、`sqrt` を `externCall` する）
- **完了条件**:
  - 生成 Rust で `dot3` が 1 回だけ出力され、`norm3` が `dot3` を呼んでいること（重複ゼロ・依存ゼロ・`unsafe` ゼロ・警告ゼロ）。
  - Lean 側で `norm3` の証明が `dot3` の仕様定理を再利用して通ること（`sorry` ゼロ）。
  - 負例テスト（例: `dot3` の符号/成分ミス）が検出されること。

### Phase 2: `thole-core` への基礎カーネル移植

- **対象カーネル**:
  - `poly_horner` / `poly_horner_fma`（および将来 `chebyshev_eval` / `Estrin`）
  - `sum_naive` / `sum_lanes4` / `sum_neumaier` / `sum_neumaier_lanes4`
  - `sign_change`
- **確認点**:
  - `06-mini-fiat-ir` のベンチマーク性能（手書き比 ≒ 1.0x）が `thole-core` 上で再現できること。
  - `crates/thole-core/src/generated/` をコミットし、Lean なしでも `cargo build` / `cargo test` が通ること。

### Phase 3: `thole-linalg` の 3D ベクトル・回転行列カーネル

- **対象カーネル**:
  - `dot3`, `cross3`, `norm3`, `normalize3`
  - `rot_x`, `rot_y`, `rot_z`（`let s = angle.sin(); let c = angle.cos();` を利用）
  - `mat3_mul_vec3`, `mat3_mul_mat3`
- **Lean 証明対象**:
  - 回転行列の直交性（$R^\top R = I$）と行列式 $+1$（`extern` 化した `sin`/`cos` の性質 $\sin^2\theta + \cos^2\theta = 1$ を仮定として明記）
- **完了条件**:
  - `PLAN_A.ja.md` Phase 3 の土台として使えること。
  - 生成コード内で `dot3` / `mat3_mul_vec3` 等が重複なく再利用されていること。

### Phase 4: 天文系カーネルとハイブリッド統合

- **対象例**:
  - 座標変換・歳差/章動行列のコア式、エフェメリス多項式/Chebyshev 補間評価（IR 生成）
  - ケプラー方程式 `newton`、`cal2jd` / `jd2cal`、SPK I/O（手書き pure Rust）
- **検証**:
  - `pyerfa` / `astropy` 等の参照値とのクロスチェック。
  - `thole-oracle`（`bound` / 不変量 + 負例）と必要に応じた `Kani` ハーネス。

### Phase 5: 最適化パス・誤差境界の強化（継続）

- **IR → IR 最適化**: FMA 融合、共通部分式除去（CSE）、Horner ↔ Estrin 変換などを IR 変換関数として実装し、保存性を Lean で証明する。
- **誤差境界（`FloatLib`）**: 固定次数・固定サイズのカーネルから、`roundoff` / `interval` を用いた全称誤差上界の証明を段階的に広げる。

---

## リスクと対策

| リスク | 対策 |
|---|---|
| `IR` の肥大化（ミニコンパイラ化） | 制御フロー・クロージャ・I/O は IR に入れず手書き Rust に残す。新しい IR 構築子を足す前に既存の `call` / `let` で組めないか確認する。 |
| `CodegenRust.lean` の出力バグ | 明確な括弧付け、`f64::from_bits(0x...)` リテラル、差分テスト＋負例テスト＋生成 Rust 上の `Kani` で挟み撃ちにする。 |
| `FloatLib`（Mathlib）のビルド遅延 | コア IR プロジェクトと `FloatLib` 検証プロジェクトを分離し、日常のコード生成・`Int` 証明を 1 秒前後で回す。 |
| `thole` 側の「Lean なしビルド」破壊 | 生成済み `generated/*.rs` をリポジトリにコミットし、通常ビルドは pure Rust のみで完結させる。CI では `scripts/check.sh` で生成結果の再現性を確認する。 |

---

## 最初に着手する具体タスク（Next Action）

1. Phase 0: `thole` 内に Lean IR ジェネレータを置くディレクトリ構成を決める（`crates/` の pure Rust 原則・依存なしビルドを壊さない配置）。
2. Phase 1: `Expr` / `FnDef` / `Module` の最小プロトタイプを作り、`dot3` → `norm3`（`call` + `externCall` `sqrt`）を生成・証明・テストする。
3. Phase 2 以降: `PLAN_A.ja.md` の実装順（`thole-roots` / `thole-core` / `thole-linalg`）に合わせて必要なカーネルから順次移行する。
