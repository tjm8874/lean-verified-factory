# 要件の境界を Lean の定義と照合する

[公開例](../examples/cycle-consistency/requirements.json) の W1 は「3 から 8 までを受け入れ、6 は除く」という要件です。上限を `n < 9` から `n ≤ 9` に変えると、入力 9 で判定が変わります。検査はこの入力と両方の判定を記録します。

## 公開例を試す

Python 3.12 以上、Lean 4.36.0、Lake を使います。ビルドとモジュールの読み込みがあるため、内容を確認したプロジェクトを隔離した環境で実行してください。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
work=$(mktemp -d)
cp -R examples/cycle-consistency "$work/spec"
pin=734017a06a7a78f6e4932f3c4b0605d9d3ad1e9445ad76c425b923d8f9eb057b
python3 scripts/check_cycle_consistency.py "$work/spec" \
  --requirements "$work/spec/requirements.json" --requirements-sha256 "$pin" \
  --out "$work/clause_inventory.json"
python3 scripts/check_cycle_consistency.py --self-test
```

`check_all_gates.sh` で有効にするには、`LEAN_SPEC_DIR` にプロジェクトを、`CYCLE_REQUIREMENTS` と `CYCLE_REQUIREMENTS_SHA256` に承認済みの要件とその独立したハッシュを、`CLAUSE_INVENTORY` に新しい出力ファイル名を指定します。候補の変更と一緒に承認値まで更新しないでください。

## 要件の記録と判定

要件レビューで文章と条件の対応を人が確認し、`factory.cycle-requirements.v1` の `targets` に記録します。各項目に要件文、モジュール、完全修飾名、宣言の種類、順序付きの前提 `guards`、結論または戻り値 `result` を含めます。検査は文章から条件を推測しません。対象はプロジェクト直下を起点にしたモジュールの 1〜32 宣言で、実行可能な定義を最低 1 件含めます。

- `definition` は引数が自然数 1 個、戻り値が `Bool` または `Option String` の関数です。`theorem` は自然数 1 個に続いて命題の前提を取れます。定理は前提と結論を照合します。
- `lake env lean` 上でコンパイル済みの式をたどり、自然数の引数を `"$0"` に統一します。自然数リテラル、真偽値、`null`、`["some","open"]` と、前置形式の `lt le eq ne add and or not if` を扱います。例えば `["lt","$0",9]` は「引数が 9 未満」です。判定用の `decide` を除き、結合順と左右の順序は維持します。対応外の式はエラーです。
- 自然数の比較・加算では、精緻化後の演算が標準の `Nat.lt`、`Nat.le`、`Nat.beq`、`Nat.add` と定義上等しいことを Lean カーネルで確認します。数値は `OfNat` の式全体を添字と同じ自然数リテラルと照合します。明示的に渡したインスタンスも対象です。等しさを確認できない場合は終了値 2 で停止し、検査記録を出力しません。
- 定義ごとに `lt/le`、`eq/ne`、`and/or` の交換と、各自然数リテラルの ±1 を一か所ずつ試します。0 の減算は除き、変異数は 1〜64 件です。出力の `path` は `result` の配列を 0 起点でたどる添字、`replacement` は置換後の値です。
- [仕様の比較](../scripts/check_spec_clarification.py) と共通の方法で、0 から `maximum` 以下の先頭 256 件、端点、範囲内のリテラルと隣接値、固定シードの標本を調べます。元の Lean 関数と生成した Lean 関数を実行し、各入力について要件側の元の式と同じ位置を変えた式の判定にもそれぞれ一致することを確認します。最初の差を `witness` に残します。

終了値 0 は全件合格、1 は構造の不一致 `SLOT_MISMATCH` または差を示す入力が見つからない `NO_WITNESS`、2 は入力・実行・投影照合の異常です。有限の探索なので、差が見つからなければ冗長な条件か探索範囲の不足かを確認してください。全入力の同値性は証明しません。

## 失敗した証明で使う

[証明診断](../examples/proof-diagnostics/README.md) に `--clause-inventory` と `--clause-inventory-sha256` を追加すると、合格済みの記録からソースのハッシュが一致する定理を検索します。既存の宣言解析で位置を確認でき、ログに型が表示された自然数変数 1 個の単一行ゴールが対象です。ログは固定の Lean 構文解析器でデータとして読み、候補プロジェクトは実行しません。変数名をそろえた結論の構造が一致すると、`anchors` に補題名、前提、構造のハッシュが入ります。前提を満たせるかは別途確認してください。編集可能範囲、命題ロック、終了値の判定は従来どおりです。

`python3 -m unittest discover -s tests -p test_cycle_consistency.py` で、実際の証明失敗からの候補検索、異なる上限の除外、20 個の変異の入力証人、記録の不一致を確認できます。`--self-test` は比較の反転、上限の +1、冗長な境界を検出し、正常な 3 宣言がすべて通ることも確認します。ターン数については[既存の固定済み試験記録](../examples/proof-diagnostics/README.md)を再集計できます。これは新しい補題候補を使った修復試験とは区別してください。
