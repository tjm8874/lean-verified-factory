# 定義の変更と候補仕様の意味を検査する (#51)

信頼済みの Lake プロジェクトだけを対象にする。標準の v1 検査はソースをデータとして読み、
クロージャを要求する場合はビルドとモジュールの読み込みを伴う。コンパイラと外部依存は別途固定する。
下の例では正例が成り立つことと、禁止した強すぎる帰結への反例があることを独立に証明する。
事前に候補の境界を2、4に変えた場合の棄却も確認する。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
python3 -m unittest discover -s tests -p test_closure.py
work=$(mktemp -d)
cp examples/spec-delta/Shadow.lean "$work/"
printf 'name = "Shadow"\ndefaultTargets = ["Shadow"]\n[[lean_lib]]\nname = "Shadow"\n' > "$work/lakefile.toml"
python3 scripts/check_theorem_locks.py "$work" --locks "$work/locks.json" --closure --generate
python3 scripts/check_theorem_locks.py "$work" --locks "$work/locks.json" --closure
LEAN_SPEC_DIR="$work" THEOREM_LOCKS_FILE="$work/locks.json" LEAN_ENV_SPEC_AUDIT=1 bash scripts/check_all_gates.sh
```

--closure 付きで生成すると、theorem_locks.v1 に closure_sha256 を追加する。
通常検査でもフィールドがあれば再計算する。全項目に必須とする運用では検査時にも --closure を指定し、
ロックの更新には独立レビューを行う。プロジェクト直下からのファイル名がモジュール名に対応する構成が対象。

定理の型からローカルの定義本体、略記、型、構築子、再帰規則をたどり、式から位置情報と
束縛変数名を除いて宣言名順にハッシュする。定理の証明本体は対象外。未知の依存形式、
解決できない名前、ビルド失敗は検査を停止する。意味的に等価な実装変更も検出し得る。
意味検査の有効範囲は人が選んだ補助命題と反例に依存する。
