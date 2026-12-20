# 参照仕様と結果が違ったときの採点監査（#67）

[台帳](cases.json) に固定した3リポジトリ6件を再分類します。事例数が少ないため、任意の監査として使います。実行には Python 3.11 以上と Lean 4.36.0 が必要です。リポジトリのルートで実行します。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
python3 scripts/check_spec_grading.py examples/spec-grading/cases.json --clarification-dir examples/spec-clarification
python3 -m unittest discover -s tests -p 'test_spec_grading.py'
```

終了コード0は全件を分類できたことだけを表します。仕様の合格判定には使えません。根拠不足、両案とも要件違反、同じ結果、重複 ID、差し戻し先との不一致は終了コード2です。

| 要件が許す結果に含まれる案 | 分類 | 次の作業 |
|---|---|---|
| 候補のみ | `reference_error` 3件 | 正本修正 Issue の起案候補。既存 Issue の解決状況を調べ、発行・承認は人が判断 |
| 両案 | `alternative` 2件 | [#60](../spec-clarification/README.md) で質問し、確定後に採点し直す |
| 参照のみ | `candidate_failure` 1件 | 候補を却下して修正 |

## 記録と再計算

1件に `id`、記録日 `date`、要件の引用元 `source`（コミット SHA と行番号）、同じリポジトリの `issue` 番号、引用 `requirement`、判断理由 `rationale`、原因 `cause` を記録します。反例 `input` で観測した `reference` と `candidate` は、要件から別に整理した許容結果の配列 `allowed` と照合します。許容結果と引用の整合性はレビュー対象です。採点結果を入力に書き込むことはできません。

`domain` に調べた入力域、全数か標本か、深さの単位を、`depth` に調べた段数を残します。出力は反例に限る `witness_only` です。有界証明だけの一致はこの不一致台帳に入れず、範囲外の同値性を推定しません。出力 JSON には全件の根拠と、日ごとに原因別件数を再計算した `causes_by_date` が残ります。日付は各反例の公開日または例の初回収録日です。

- [LeanRein #175](https://github.com/tjm8874/LeanRein/issues/175) の同時刻の行を落とす反例は比較キーの欠落（`missing_key`）、[#226](https://github.com/tjm8874/LeanRein/issues/226) の NULL で親をたどる旧仕様は前提条件の欠落（`missing_guard`）です。
- [Factory #60](https://github.com/tjm8874/lean-verified-factory/issues/60) の2つのデモと [LeanSonic #1137](https://github.com/tjm8874/LeanSonic/issues/1137) の CTA 上限は境界条件（`boundary`）です。[LeanSonic #1246](https://github.com/tjm8874/LeanSonic/issues/1246) は加算時の残差消失（`lost_residual`）です。

外部2リポジトリは固定版の報告と反例を再採点します。外部コードの取得や再実行はしません。テストでは参照に重複行を混ぜて誤りを検出し、BF16 の中点との差も有理数で再計算します。

## 実際に未回答へ差し戻す

別読みには #60 の `topic` と `basis_sha256` を記入します。信頼済みの Lean を含むディレクトリだけを指定してください。監査が #60 を実行し、検査対象のハッシュ、入力、A（参照）、B（候補）を照合します。デモの回答を除いて再検査すると、上限10件と空き枠0件で `clarify` の質問が2件返ります。

```sh
d=$(mktemp -d)
cp examples/spec-clarification/Candidates.lean examples/spec-clarification/topics.json "$d/"
python3 scripts/check_spec_grading.py examples/spec-grading/cases.json --clarification-dir "$d"
```

回答の記録と確定は #60 の手順で行います。監査自体は回答を書き込みません。#60 が `final` になると `rescore_after_decision` に変わり、採用案が表示されます。未回答、古い回答、生成物のずれが残る間は再採点に進めません。
