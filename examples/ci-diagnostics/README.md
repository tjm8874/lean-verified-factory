# CIの診断と提案だけを再現する (#53)

```sh
sample=examples/ci-diagnostics
out=$(mktemp -d)
python3 scripts/ci_diagnostics.py "$sample/cases.json" --drafts "$out/drafts" > "$out/report.json"
diff -u "$sample/report.json" "$out/report.json"
python3 -m unittest discover -s tests -p test_diagnostics_inventory.py
```

入力は失敗ジョブから時刻と機密情報を除き、判定に使う行だけを固定した。抽出した事例から
CI全体に対する検出率は推定できない。確信度は手順上の点数で、成功確率として校正していない。

| 失敗した公開実行 | 観測した条件 | 出力 |
|---|---|---|
| [LeanSonic 49480109157](https://github.com/tjm8874/LeanSonic/actions/runs/49480109157) | 再生成後に generated_spec.rs が変化 | 元の仕様と生成差分を確認 |
| [LeanRein 49349491426](https://github.com/tjm8874/LeanRein/actions/runs/49349491426) | Gate 2C の定理に対応するHTTP境界試験がない | 対応する振る舞いの検証を追加 |
| [LeanSonic 49480066668](https://github.com/tjm8874/LeanSonic/actions/runs/49480066668) | 同じコミットで文書網羅テストの失敗が再現 | 設定仕様と文書の照合を提案 |
| [Factory 48350530375](https://github.com/tjm8874/lean-verified-factory/actions/runs/48350530375) | 時間切れのみ | 原因不明として記録 |

再試験は固定SHAの crates、docs、README.md、README.ja.md を展開し、
generated_config_schema.rs をモジュールとする最小の leansonic_core を rustc でビルドして
crates/leansonic-core/tests/config_docs_coverage.rs を --test で実行した。
LEANSONIC_V3_CUBIN の文書不足を再確認した。元の全ワークフローの再実行はしていない。

出力経路は標準出力のJSONと、指定時に新規ディレクトリに作る独立したMarkdown下書きだけ。
閾値90に対して認識した生成差分、決定論チェック、同一SHAの同じテストの再失敗は95、
再現未確認は50、再試験で成功、複数原因の混在、未知のエラーは0。
下書きは同じリポジトリ、種別、対象単位で重複を除く。外部投稿、コード実行、パッチ適用、
署名やマージの経路はない。採用は別途人間の承認と対象の既存ゲートを要する。

実際に適用した事例がないため公開台帳の confirmed、recurred、pending はいずれも0。
後続観測では applications に対象の key、scope（ワークフロー・ジョブ）、適用直前の通番
applied_after、各回の checks（scope、sequence、outcome）を与える。記録元が同じ失敗キーでの
再発を recurrence、対象検査の合格を pass、未実行や別原因を inconclusive として照合する。
同じ通番を重複加算せず、適用後の同じ検査の合格が window 件に達すると確認済み、
1回でも再発すれば確認後も再発扱い。判定例は単体試験に分離した。
