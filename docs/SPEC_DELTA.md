# 許可条件の変更を確かめる

「一時的な失敗なら、初回の送信を除いて最大3回まで再試行する」を4回に変えたとき、何が変わるか。すでに3回再送した入力で、拒否が許可に変わります。元の版で許可した入力はすべて新版でも許可されます。両方を Lean で確認できたら、許可条件が弱くなったといえます。

## 前版からの変更を試す

Python 3.12 と Lean 4.36 を使います。両方の版で Lean を実行します。信頼できる入力を、非公開の資料や署名鍵を持たない環境で検査してください。架空の例だけで試せます。

```sh
work=$(mktemp -d)
python3 -B scripts/lean_design.py demo --out "$work/before"
python3 - "$work" <<'PY'
from pathlib import Path
import sys, json
p = Path(sys.argv[1])
old = p / "before"
source = (old / "Design.lean").read_text()
(p / "Changed.lean").write_text(source.replace("retried < 3", "retried < 4"))
glossary = json.loads((old / "glossary.json").read_bytes())
for ex in glossary["rules"][0]["examples"]:
    if ex["args"] == [3, True]:
        ex["expect"] = True
(p / "changed.json").write_text(json.dumps(glossary, ensure_ascii=False))
PY
python3 -B scripts/lean_design.py guide "$work/Changed.lean" \
  --glossary "$work/changed.json" --out "$work/after"
python3 -B scripts/lean_design.py diff "$work/before" "$work/after" \
  --allow-result true --out "$work/changes" || test "$?" = 1
cat "$work/changes/Delta.md"
```

`changes/guide.md` の全体図から R01 を開き、「前版との差」をたどってください。`retried=3`、`temporary=true` のときに `false` から `true` に変わったことが分かります。`Delta.lean` で反例と逆方向の包含を再検証できます。元の設計書には書き込みません。

## 人の確認した版を基準にする

1. [署名付き台帳](REQUIREMENT_TRACE.md)の管理側で、承認した版そのものに対する `check` に `--export-basis reference.json` を加えます。署名・最新の末尾・一覧を確認し、判定文から生成した `Design.lean` と記録したソースが一致し、各規則に対象の宣言と直接結び付く要求がある場合だけ出力します。
2. 返された `basis_sha256` を、候補の作者が変更できない場所に保管します。別途、許可を表す値と入力範囲を確定し、検証側で指定します。この値と範囲は版の署名だけでは承認されません。原文、回答、台帳、署名鍵は比較環境に渡しません。
3. 検証側は最新の確定済み識別値を取り出し、検証した基準、候補、必要に応じて前版を指定します。

```sh
python3 -B scripts/lean_design.py diff "$reference" "$candidate" \
  --basis reference.json --basis-sha256 "$trusted_digest" \
  --previous "$previous" --allow-result true --out "$result"
```

台帳の記録と基準のソース、辞書、要求 ID を照合します。古い基準ごと戻されないよう、実行ごとに管理側から最新の識別値を受け取ってください。`--basis` を省くと前版との差だけを調べます。候補から復元した判定文を独立した基準に使わないでください。出力には候補の定義、具体的な反例、用語や例が含まれます。公開前に内容を確認してください。

## 結果の読み方

両方の設計書を `check` と同じ手順で作り直し、元の Lean と判定文の全入力での一致を再検証します。その判定木から比較用の関数を作ります。A を基準、B を候補とし、`--allow-result` に指定した値を返すことを「許可」とします。同じ出力コードのうち一つを選ぶため、拒否コード同士の違いは調べません。

| 新たな許可（B だけで許可） | 新たな拒否（A だけで許可） | 結論 |
|---|---|---|
| 実例あり | 存在しないと証明 | 弱化 |
| 存在しないと証明 | 実例あり | 強化 |
| 実例あり | 実例あり | 混在 |
| 存在しないと証明 | 存在しないと証明 | 指定した範囲で一致 |

具体例は `by decide`、包含関係は通常の Lean の証明で確認し、各証明の公理を検査します。候補がビルドできるだけでは差の有無は分かりません。探索で見つかった入力も、証明が通るまでは観測値です。片側の差だけ確認できれば「差あり、強弱は未確定」、証明できない場合や時間切れは「未判定」とします。複数規則の証明はまとめて検査し、包含の証明が失敗したときは具体例だけを再検査するので、同時に調べた規則も未判定になることがあります。

- 対象は `FactoryRules` の同じ要求 ID、宣言名、質問、入力名と順序、型、意味、単位、結果の辞書を持つ規則です。入力は Bool と Nat、結果は Bool または自然数コードです。外部状態や任意の事前条件には対応していません。
- 自然数の全域を対象とする場合、境界値の前後や登録例で反例を探します。`--bounds` に `{"R01":{"retried":[0,4]}}` を渡すと、0〜4回と Bool の全10通りが対象です。離散値は `{"R01":{"retried":{"one_of":[0,2,4]}}}` で指定します。全規則の全自然数入力を指定してください。空の範囲は拒否します。
- `--max-cases` は規則ごとの探索上限で、既定値は4,096件です。対象が上限以内なら全列挙します。探索を打ち切っても、Lean が包含を証明すれば全対象について結論を出せます。指定範囲の外は未検査です。
- `Delta.json` は `trace`、台帳の基準との差 `formal_delta`、前版との差 `previous_delta`、原文の解釈 `semantic_review`、呼び出し側の確認 `caller_evidence` を分けて記録します。入力の作り方や意図の妥当性はこの検査では確認できません。
- 終了値は対象の全規則で一致なら `0`、差を一つでも証明できれば `1`、それ以外の未判定・比較不能・入力不備は `2` です。台帳の基準があるときは、その基準との比較だけで決めます。

## Factory と LeanRein での再現試験

```sh
python3 -B examples/spec-delta/replay.py /path/to/LeanRein
```

[固定した版と期待値](../examples/spec-delta/expectations.json)を使い、別の作業ディレクトリで `lake build`、公理検査、`leanexport` と `con-ron --verified`、入力の探索を実行します。LeanRein の作業ツリーには書き込みません。Factory の再試行6組と監査行数2組、LeanRein の予算2組と承認2組が対象です。監査行数については実際の Python の判定とも照合します。

[比較用に書いた17の定理](../examples/spec-delta/Study.lean)と延べ1,522通りの入力は開発用です。任意の LeanRein の定義を `diff` が自動変換できることや、原文の意味を独立に評価した成績を示すものではありません。
