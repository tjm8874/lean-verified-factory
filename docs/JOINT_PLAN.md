# 実装と証明の計画を照合する

[公開例の計画](../examples/joint-plan/joint_plan.json)では、Go の `Reserve` と `Settle` にそれぞれ Lean の定義と定理を対応させます。さらに `Billing.ordered` が両 API の結果の順序を保証します。`Billing.settleValid` を証明するには、この関係と `Billing.reserveValid` を組み合わせます。

## 計画から監査まで

Lean 4.36.0 のコンパイル済み式を読みます。Lake とモジュールを実行するので、信頼できるプロジェクトを隔離した環境で扱ってください。依存物を準備した後の検索に外部サービスは使いません。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
work=$(mktemp -d)
spec=examples/joint-plan/spec
python3 scripts/check_joint_plan.py "$spec" --index --out "$work/index.json"
pin=e2ec91f9b1eeb66b2085bfea6c493b65f06443c5b7bbdc0779f96919bdd3d2a9
python3 scripts/check_joint_plan.py "$spec" \
  --plan examples/joint-plan/joint_plan.json --plan-sha256 "$pin" \
  --out "$work/audit.json"
python3 -m unittest discover -s tests -p test_joint_plan.py
```

1. 実装前にビルド可能な仕様で `--index` を実行し、定理ごとの `candidates` から使う補題を選びます。局所定義の依存閉包の Jaccard 類似度を 2 倍し、引数型列と結論の先頭記号が一致すれば 1、さらにガード式の Jaccard 類似度を加えます。同点は完全修飾名順です。対象自身と、対象の証明に依存する補題を除外します。
2. 下記の `joint_plan.v1` をレビューし、承認済みの SHA-256 を候補変更と独立に保管します。仕様や計画を改訂するときもこの手順を踏みます。
3. 既存の公理・仕様忠実性・定理ロック検査と併せて `--plan` を実行します。終了値 0 は合格、1 は監査所見あり、2 は契約・ビルド・入出力などの異常です。出力は毎回新しいファイルを指定します。

`check_all_gates.sh` では `LEAN_SPEC_DIR` を設定し、`JOINT_PLAN` に計画ファイル、`JOINT_PLAN_SHA256` に固定したハッシュ、`JOINT_PLAN_REPORT` に新しい出力先を指定すると Gate 2 で検査を実行します。3 つとも未設定の場合は無効です。

## 契約と検査範囲

- `definitions` にはローカル定義の全名、`closure_sha256` には全定理名と索引に出た命題・依存定義のハッシュ、`baseline` には変更前からある定理名を記録します。プロジェクトの対象宣言は定義と定理に限定します。
- `units` の各項目で、計画の隣の `impl/` からの相対パスと関数名を `target` に記録し、`definition` とその定義を結論に含む `theorem` に一対一で対応させます。`relations` の `targets` は 2 件以上で、関係定理の結論に現れる API 定義と一致し、全関係で全 API を網羅します。残る証明は `helpers` に登録し、全定理を一度ずつ割り当てます。
- 各定理には `invariants` として `induction`、`loop`、`preservation`、`progress`、`boundary` から 1 個以上のタグを付けます。`premises` は推移的に利用できるローカル定理名の集合です。直接使う定理だけを列挙すると間接依存が漏れます。タグの妥当性や関係式が業務要件を満たすかは人が確認します。
- 新規定理を含む組で、インポートした補題も含めた直接の定理依存集合を比較します。Jaccard 類似度が 0.75 以上なら `overlaps` に記録し、1 なら失敗します。両方が空の場合は 0 とします。命題の構造の一致や、新規の自明な結論（`True`、仮定の繰り返し、定義上同じ両辺の等式や同値）も失敗します。異なる証明でも同一の補題だけを使えば検出されるため、所見は数学的な新規性の判定とは区別してください。
- 実装の検査範囲は関数台帳です。`impl/` には Go のパッケージ宣言と単純な関数、Rust の `fn`・`pub fn`、CUDA の `__device__`・`__global__` 関数だけを置きます。コメント、文字列、ネストした本体、複雑な型や他形式のファイルは対象外です。言語ごとのビルドと差分テストを別途実施してください。例の `uint64` と Lean の `Nat` のオーバーフロー時の一致は保証しません。

## 証明失敗の診断と対照試験

[証明診断](../examples/proof-diagnostics/README.md) のコマンドに `--joint-report` と `--joint-report-sha256` で合格済みの監査記録と保管済みのハッシュを渡します。ファイル、宣言、命題ハッシュの一致する診断に、別の結論を持つ補題も含めた `premise_candidates` が付きます。適用可能性は現在の仕様で再確認してください。候補によって編集権限や診断の終了値は変わりません。

対照試験では既存の `factory.repair-study.v1` の各課題に `joint_plan_sha256` を追加して事前固定します。両群の `REPAIR_ATTEMPT` に非負整数の `tokens` と `edits` を記録します。計画を使う `diagnosed` 群では `joint_plan_sha256` と実測した監査合否 `plan_adherent`（真偽値）も記録し、`control` 群ではこの 2 項目を `null` にします。合格した修復は計画遵守も必要です。

```sh
python3 scripts/eval_agent_efficiency.py events.jsonl --joint-study \
  --repair-plan study.json --repair-plan-sha256 "$study_pin" --json
```

`turns_saved` は対照群から計画群を引いた総試行数の差、`edit_density` は試行あたりの編集回数、`plan_adherence` は計画群の全試行に占める監査合格の割合です。トークン数と編集回数は群ごとの合計も表示します。計測値は実験者の記録に依存します。単体テストの合成データから効率改善は主張できません。
