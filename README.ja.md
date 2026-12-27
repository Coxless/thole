# thole

[English](README.md) | 日本語

Pure Rust、C/Fortran 不使用: すべてのアルゴリズムをゼロから実装する科学技術計算ライブラリ。

純粋な Rust で書かれた科学技術計算クレート群です。BLAS や LAPACK などの外部計算エンジンには依存せず、すべての数値アルゴリズムをゼロから実装しています。すべての機能は Python からも呼び出せます。アルゴリズムは Lean 4 でも定義されており、その数学的性質を証明したうえで、Rust の実装結果をその定義に対して検証しています。

**ステータス: 開発初期段階。** 現在は二分法とブレント法を実装しています。設計方針とロードマップは [CONCEPT.md](CONCEPT.md) を参照してください。

```rust
use thole::roots::{Options, bisect};

let root = bisect(|x| x * x - 2.0, 0.0, 2.0, &Options::default())?;
assert!((root.x - 2.0_f64.sqrt()).abs() < 1e-11);
```

```python
from thole.roots import bisect

root = bisect(lambda x: x * x - 2, 0, 2)
assert abs(root.x - 2**0.5) < 1e-11
```

## 構成

| パス | 内容 |
|---|---|
| `crates/thole` | 他のクレートを再エクスポートするファサード |
| `crates/thole-core` | 共通部品: スカラートレイト、エラー型、許容誤差 |
| `crates/thole-roots` | 求根 |
| `crates/thole-quad` | 数値積分 |
| `crates/thole-linalg` | 行列型、LU 分解など |
| `crates/thole-ode` | 常微分方程式 |
| `bindings/python` | Python パッケージ `thole` (PyO3 + maturin) |
| `oracle` | Lean オラクルと、それに対して Rust の結果を検証するテスト（非公開） |

各分野は、`src/` の Rust コードの隣に、Lean の定義・証明を `crates/<crate>/lean/`、Python テストを `crates/<crate>/python/`、ノートブックを `crates/<crate>/notebooks/` に置いています。

| 分野 | アルゴリズム | Lean の証明 | オラクル検証 |
|---|---|---|---|
| `thole-roots` | 二分法: `thole::roots::bisect`, `thole.roots.bisect` | [`Bisection.lean`](crates/thole-roots/lean/Thole/Roots/Bisection.lean): 区間が常に解を含むこと、`n` ステップ後の誤差が最大 `(b - a) / 2 ^ (n + 1)` であること、停止条件の保証、収束性。 | [`Roots.lean`](oracle/lean/Thole/Oracle/Roots.lean): `f64` 演算が厳密な場合に Lean の定義と同じ結果・ステップ数・区間になること。任意の有限入力に対して、証明された性質が丸め誤差の範囲内で成り立つこと。 |
| `thole-roots` | ブレント法: `thole::roots::brent`, `thole.roots.brent` | [`Brent.lean`](crates/thole-roots/lean/Thole/Roots/Brent.lean): 近似解と異符号点の間に常に解が存在すること、停止条件の保証、許容誤差が `t` 以上なら最大 `2 * (b - a) / t` ステップで反復が停止すること。 | [`Roots.lean`](oracle/lean/Thole/Oracle/Roots.lean): `f64` 演算モデル（[`Brent.lean`](oracle/lean/Thole/Oracle/Brent.lean), [`BrentProofs.lean`](oracle/lean/Thole/Oracle/BrentProofs.lean)）上で実行した Lean 定義と、結果・ステップ数・近似解・区間がビット単位で一致すること。任意の有限入力に対して、証明された性質が丸め誤差の範囲内で成り立つこと。 |

## 開発

開発環境は [Canonical Workshop](https://ubuntu.com/workshop/docs/) で提供されています。Rust、Python (uv)、Lean (elan) はすべて workshop 内にのみ存在するため、ホスト側へのインストールは不要です。

```sh
workshop launch          # 初回のみ: 環境のビルドと起動
workshop start           # 停止している場合の再開
workshop run -- setup    # 依存関係の取得、Python 環境の作成、Lean と Mathlib の取得（.lake/ 配下におよそ 8 GB）

workshop run -- test     # cargo test（引数はそのまま渡されます）
workshop run -- fmt      # cargo fmt
workshop run -- check    # CI で実行される全チェック
workshop run -- check rust     # 個別指定: python, lean, oracle, package
workshop run -- notebook # Python / Rust カーネル付き JupyterLab

workshop exec -- cargo <args>   # 単発コマンドの実行
workshop shell                  # workshop 内でシェルを開く
workshop refresh                # .workshop/ 配下の base / sdks / hooks を変更した後に実行
```

### オラクル

各アルゴリズムは Lean で任意の順序体上の定義として 1 度だけ記述されます（`crates/<crate>/lean/.../Defs.lean`）。定理はその定義を実数上で扱ったものについて証明されています。同じ定義を実行可能ファイル `thole-oracle` 内で有理数上の厳密演算として実行し、`oracle/tests/` のテストが Rust の戻り値を判定します。テストは多項式と引数をランダムに生成し、Rust 関数を呼び出し、その呼び出しと結果をオラクルに送信します。

除算を伴うアルゴリズムでは `f64` 演算が厳密になることはほとんどないため、オラクルの比較方法が異なります。Rust コードの演算を有理数上の `f64` 演算モデルで実行し、Rust の結果とビット単位で一致しなければなりません。厳密演算の下ではその演算が元の定義と一致することも定理として示されています。詳細は `CONCEPT.md` の 3.5 節を参照してください。

```sh
workshop run -- check oracle                    # オラクルをビルドしてテストを実行
workshop exec -- cargo test -p thole-oracle     # `lake build` 済みならテストのみ実行
```

オラクルは別プロセスであり、これらのテストのためだけに存在します。公開されるクレートは Rust のみを含み、オラクルには依存しません。ルートの `cargo test` はこれらのテストを実行しないため、Lean は不要です。

失敗した入力は `oracle/tests/<area>.proptest-regressions` に書き出されます。次回以降その入力が最初に試されるよう、このファイルをコミットしてください。

### ノートブック

`crates/<crate>/notebooks/` のノートブックは、Python と Rust からアルゴリズムを手動で試すためのものです（参照値、Lean の定理が予測する量、失敗ケース、エッジケースなど）。テストを補完するものであり、CI では実行されません。

`workshop run -- notebook` は workshop 内で JupyterLab を起動し、ホストから開くための URL を表示します。Python カーネルは作業ツリーからリビルドした `thole` を使用します。Rust カーネル（[evcxr](https://github.com/evcxr/evcxr)）は初回にインストールされるため、数分かかります。Rust コードを変更した後は、Python カーネルを再起動するか、Rust ノートブックの `:dep` セルを再実行してください。

ノートブックは出力なしでコミットします。コミット前に出力をクリアしてください（Edit > Clear Outputs of All Cells）。

### ブランチと CI

このリポジトリは [GitHub flow](https://docs.github.com/en/get-started/using-github/github-flow) に従います。長期ブランチは `main` のみで、常にリリース可能な状態を保ちます。

1. 最新の `main` から変更ごとに短命なブランチを作成する。
2. プッシュして `main` への Pull Request を作成する（未完成なら draft で）。
3. `ci` チェックが通ったらマージする。ブランチはマージ時に削除される。

`main` は保護されており、Pull Request を通じてのみ変更を取り込めます。マージには `ci` チェックの成功と、ブランチが最新の `main` に追従していることが必要です。

CI は Pull Request 上でのみ実行されます（作成時に 1 回、その後はそのブランチへのプッシュごとに 1 回）。Pull Request がないブランチはチェックされないため、早めに Pull Request を開くか、`workshop run -- check` を実行してください。変更されたファイルに対応するジョブ（Rust、Python、Lean、および Rust か Lean が変更された場合の oracle）のみが実行され、すべて `workshop run -- check` と同じ `scripts/check.sh` を呼び出します。

### リリース

クレート群と Python パッケージは、ルートの `Cargo.toml`（`workspace.package.version` および `workspace.dependencies` の各エントリ）で設定された単一のバージョンを共有します。

1. 他の変更と同様に、ブランチ上でバージョンを上げ、Pull Request を通じて `main` にマージする。
2. `main` 上のそのコミットに `v<version>` のタグを付けてプッシュする。

これにより `Release` ワークフローが全チェックを実行し、Linux 用 wheel（x86_64 と aarch64）および sdist をビルドし、クレートを crates.io に、パッケージを PyPI に公開し、GitHub Release を作成します。Actions タブからワークフローを手動実行すると、アップロード以外のすべての処理が実行されます。

クレートは `scripts/publish-crates.sh` によって、依存関係順に 1 つずつ公開されます。すでに crates.io に存在するバージョンはスキップされ、短時間に作成できる新規クレート数の制限に達した場合は待機して再試行します。そのため多数のクレートを追加するリリースでは時間がかかりますが失敗はせず、万一ジョブが失敗しても再実行すれば未公開分のみが公開されます。`scripts/publish-crates.sh --dry-run` で公開対象を確認できます。

## ライセンス

[MIT](LICENSE-MIT) または [Apache-2.0](LICENSE-APACHE) のいずれかのライセンスを選択できます。
