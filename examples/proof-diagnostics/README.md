# Lean の証明が失敗した箇所を絞り込む

[Issue #34](https://github.com/tjm8874/lean-verified-factory/issues/34) · [比較条件](PROTOCOL.md) · [要求の変更を確認する手順](../../docs/SPEC_DELTA.md)

たとえば、予算内に収まることを示す途中で `used ≤ cap` が証明できず、手元に `h : used < cap` があるとします。診断は、仮定 `h` から目標を導く `exact Nat.le_of_lt h` と、該当する `have` の右辺の位置を示します。定理の前提を増やす必要はありません。ツールはソースを書き換えません。

## 公開例で診断する

リポジトリのルートで Python 3.12 以上と、elan で導入した Lean 4.36.0 を使います。以下は公開課題 T02 の正解からデモ用の命題ロックを作り、失敗する版と照らし合わせる例です。実務では承認済みの版で作ったロックと、別に保管した SHA-256 を使います。変更候補のファイルから承認の根拠を作らないでください。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
work=$(mktemp -d)
python3 - "$work" <<'PY'
from pathlib import Path
import json, sys
work = Path(sys.argv[1])
task = json.loads(Path("examples/proof-diagnostics/tasks.json").read_bytes())[1]
assert task["id"] == "T02"
for name, version in [("gold", "reference"), ("project", "source")]:
    folder = work / name
    folder.mkdir()
    (folder / "Trial.lean").write_text(task[version], encoding="utf-8")
(work / "project/lakefile.toml").write_text(
    'name="Trial"\ndefaultTargets=["Trial"]\n[[lean_lib]]\nname="Trial"\n'
)
PY
python3 scripts/check_theorem_locks.py "$work/gold" --generate --locks "$work/locks.json"
pin=$(shasum -a 256 "$work/locks.json" | cut -d' ' -f1)
build_rc=0
build_pin=$(python3 scripts/capture_build.py --root "$work/project" --out "$work/build") || build_rc=$?
test "$build_rc" = 1
python3 scripts/diagnose_proofs.py --root "$work/project" --log "$work/build/build.log" \
  --receipt "$work/build/receipt.json" --receipt-sha256 "$build_pin" \
  --exit-code "$build_rc" --locks "$work/locks.json" --locks-sha256 "$pin" \
  --out "$work/reports" || test "$?" = 1
cat "$work/reports/report.md"
```

`report.md` の `MISSING_GUARD_HYP` と `spent` を確認してください。`report.json` の `editable` は元のソースを UTF-8 で読んだときのバイト範囲 `[start, end)` と、その部分の SHA-256 を示します。ログの行は1から、列は0から数えます。入力ファイルとログの SHA-256 も残します。再利用する際は元のソースと範囲内の内容が一致することを確認してください。

## 実際のプロジェクトで使う

- `--root` はビルド時点のソースを保存したディレクトリです。Lean の構文解析には Factory に同梱した固定の文法を使います。診断時に候補のモジュールを実行したり、ログに現れたパスを開いたりしません。信頼できるビルド環境で `capture_build.py` を実行し、出力されたダイジェストをログとは別に保管してください。診断時にはソース、ビルド設定、ログ、終了値を照合します。記録がない場合や一致しない場合は、終了値2で診断を中止します。ビルド環境や外部依存の正当性までは確認しません。
- `--locks` と `--locks-sha256` は対で指定します。省略した場合、同名の宣言がある場合、命題やファイルが変わった場合は変更範囲を示しません。対応できるのは `:=` で始まる証明で、型付き `have` があれば該当する最も内側の右辺だけです。構文を解析できないときや改行に CR があるときも範囲を示しません。
- `--out` は毎回新しいディレクトリを指定します。ログの抜粋や比較時の入力を含むため、出力は非公開で保管してください。終了値は通常 `0`、ビルド失敗または人の確認が必要な場合は `1`、入力不備やビルド成功時にソースを解析できなかった場合は `2` です。終了値だけで仕様の妥当性は保証できません。

| 分類 | 判断の根拠と使い方 |
|---|---|
| `TYPE_COERCION_MISMATCH` | 実際の型と期待型が `Nat` と `Int` の組です。整数を自然数に変えるときは、負数をどう扱うか先に確認します。 |
| `MISSING_GUARD_HYP` | 自然数の目標が1つで、名前の付いた仮定をそのまま使えるか、狭義の不等式から導けます。`prev ≥ next` と `next ≤ prev` は同じ向きにそろえます。 |
| `UNCLASSIFIED` | 目標が複数ある場合など、判断の根拠が足りないときは理由を表示します。 |
| `MONOLITHIC_HAVE_SPLIT` | 80行を超える証明を中間結果ごとに分けるという助言です。これだけでビルド失敗とは判定しません。 |
| `BOUNDARY_OFF_BY_ONE` | 検証済みの反例があり、自然数の比較1か所で境界が1だけずれています。 |
| `VERIFIED_REQUIREMENT_CHANGE` | その他の検証済みの許可条件の差です。境界のずれと同様に人の確認に戻します。 |

最後の2分類には、[承認済みの基準との比較](../../docs/SPEC_DELTA.md)が必要です。候補は `--root` 直下の `Design.lean` に置きます。`--delta` に検証側が出力した `Delta.json`、`Delta.lean`、`Design.lean` のあるディレクトリを、`--delta-sha256` に検証側で固定した `Delta.json` の SHA-256 を、`--basis-sha256` に管理側で固定した基準の SHA-256 を指定します。診断はその検証結果と反例を照合します。前版との比較だけの記録や、証明が不足する記録は受け付けません。ビルドに成功していても、たとえば再試行の上限が3から4に変わり、再試行済み3回で新たに許可される場合は、変更候補を示さず人の確認を求めます。

## 公開課題による比較と再現

同じ親モデルを引き継いだ2名のエージェントが、互いの履歴を受け取らずに8課題ずつ解きました。課題ごとに担当を入れ替え、両者が通常ログと診断付きログの各4件を担当しました。許容公理、期待例、参照版、割り当て、最大3回の提出と主指標を[試験計画](plan.json)と[手順](PROTOCOL.md)で固定しました。

| 条件 | 成功 | 打ち切り | 平均提出回数 | ファイル全体の再生成 |
|---|---:|---:|---:|---:|
| 通常ログ | 8/8 | 0 | 1.0 | 0/8 |
| 診断付きログ | 8/8 | 0 | 1.0 | 0/8 |

両条件で全件が初回に成功しました。事前に定めた「成功率と平均提出回数が悪化しない」という条件を満たしました。全件が最小回数だったため、短縮効果は分かりません。比較対象は型変換と局所仮定の利用に絞った公開例です。初回のコマンド呼び出しでは、提出用 CLI の引数名が一致せず採点前に停止しました。記録が0件であることを確認し、引数名を修正して双方が同じ候補を再提出しました。会話の往復回数や所要時間は集計していません。

次の手順では[提出記録](events.jsonl)を集計し、[提出された右辺](candidates.json)から候補を再構成します。両者の最終候補は課題ごとに同一なので、右辺は1組だけ保存しています。16件すべてのハッシュを照合してから、8件の証明と期待例をビルドします。新しいエージェントに解き直させる手順は含みません。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
sample=examples/proof-diagnostics
study=3316d718d68c180a7b87c44d77fde8470cf95bcb6990d0174e446b4a5609612a
python3 scripts/eval_agent_efficiency.py "$sample/events.jsonl" \
  --repair-plan "$sample/plan.json" --repair-plan-sha256 "$study"
work=$(mktemp -d)
python3 "$sample/trial.py" replay "$work/replay" "$study"
(cd "$work/replay" && lake build)
python3 scripts/check_theorem_locks.py "$work/replay" --locks "$work/replay/locks.json"
python3 scripts/check_lean_axioms.py "$work/replay" --env-check
python3 scripts/check_lean_spec_faithfulness.py "$work/replay" --env-check
```

`--json` を集計コマンドに追加すると、課題ごとの試行、成否、全体再生成の有無が分かります。集計は記録の整合性を調べます。モデルの同一性や実行者の身元は実行環境で管理してください。`trial.py` の採点と再現では Lean を実行します。内容を確認した公開例を隔離した作業場所で実行してください。

T05 は `n < cap` のとき自然数の減算 `n - cap` が0になること自体を証明します。通常の減算に対する静的検査がこの行を検出するため、再現時はまず注記のない版で該当する指摘がこの1件だけであることを確認します。その後、追加検査に使う `Repairs.lean` の当該行だけに理由付きの `allow-unguarded` を付けます。試験の原文、提出した候補、採点条件、命題ロック、検査規則はそのままです。

## 失敗を含めた再採点 (#50)

collect は管理下の公開課題について、全ターンの提出物を submit と同じ採点器に通す。
各回の一時Lakeプロジェクトで編集範囲、命題、期待例、ツールチェーン、公理を検査し、
記録と成否が異なる場合、成功後の再提出、ツールの異常終了では集計ファイルを作らない。
一時ディレクトリはコードの隔離保証を提供しない。未確認の提出物は実行しないこと。
既存の集計専用 repair_metrics.py は引き続き候補を実行しない。
