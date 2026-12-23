# 精緻化後の定理レビューと証明予算

信頼済みの Lake プロジェクトを隔離環境で実行する。ビルド、import 時の初期化、コマンドの再実行がある。未検証の外部投稿はここに渡さない。既存の構文ロック・`--closure` は別形式のまま維持する。

## 基準の登録と照合

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
tmp=$(mktemp -d)
cp -R examples/theorem-review "$tmp/spec"
python3 scripts/check_theorem_locks.py "$tmp/spec" --review --generate \
  --locks "$tmp/locks.json" > "$tmp/receipt.json"
pin=$(python3 -c 'import json,sys; print(json.load(sys.stdin)["sha256"])' < "$tmp/receipt.json")
python3 scripts/check_theorem_locks.py "$tmp/spec" --review \
  --locks "$tmp/locks.json" --review-sha256 "$pin" --json
```

生成先は新規ファイル限定。上記は動作例で、本番では内容をレビューしてから SHA-256 を変更対象外の場所へ登録し、照合時はそこから取得する。提案パッチから毎回ピンを作り直さない。Gate 2 で照合する場合は、`LEAN_SPEC_DIR` とともに `THEOREM_REVIEW_FILE` と `THEOREM_REVIEW_SHA256` を設定して `scripts/check_all_gates.sh` を実行する。

`theorem_review.v1` の各指紋は、Lean バージョン、相対パス、宣言名、精緻化した型とローカル依存閉包のダイジェストを束ねる。`definition_closure.lean` は束縛変数名、メタデータ、証明本体を除き、定義本体と型クラスの解決先をたどる。同じ式になるローカル記法の変更は許容する。数学的に同値でも式の構造が変わる場合は再レビューする。変更・追加・削除で失効した定理は `stale` に並び、照合は非 0 終了する。例の `Ledger.literal` の値を変更すると `allowed` と `same` が失効し、`independent` は維持される。

対象はルートからモジュール名を解決できる Lean ファイルで直接宣言した、一意な名前の `theorem`。曖昧な名前や未対応のラッパーは拒否する。マクロ等で生成した定理の網羅性は保証しない。外部パッケージの内部まではたどらないため、ツールチェーンと依存バージョンを別途固定する。

## レビュー証跡

`questions` は同じ指紋に対する観察結果を記録する。`null` は対象外または判定不能を表す。

- `proof_binder_used` は証明のラムダ束縛ごとに、仮定が本体に出現するかを示す。論理的な必要性の判定には使えない。
- `premise_at_nat_0_to_4` は各仮定について、全 Nat 引数を同じ 0〜4 の値に置換して `decide` を簡約する。偽はその仮定が成立しない例を示す。探索範囲外や定理全体については結論できない。
- `conclusion_defeq` は等式の両辺を `Lean.Meta.isDefEq` で検査する。

[二者レビュー](REQUIREMENT_REVIEW.md) の `score` に `--theorem-review "$tmp/locks.json" --theorem-review-sha256 "$pin"` を追加すると、両署名を検証後に報告書へファイルの SHA-256 と定理別指紋を添付する。盲検用の配布物は変更しない。調査項目と定理の対応は登録時に確認し、現行コードとの一致は上記の照合で確認する。

## 証明コストと圧縮

`lake build` と全ローカルモジュールのビルドが必須。さらに `proof_cost.lean` が各宣言を同期的に再実行する。証明部分の構文木の atom・ident 数（`:=` を含む）と、パース後の宣言単位の `IO.getNumHeartbeats` 差分（生カウント）を測る。各値が基準の `max_cost_percent`（既定 150%）を超えると `exceeded_limits` に上限を示して失敗する。

照合に `--compress same` を足すと、一時コピーで `:= by rfl` を試す。指紋と全予算を再検証し、トークンが減って heartbeat が増えない場合に限り `proposal` を返す。元ファイルは編集せず、元の超過判定も残す。

## 回帰テストと計測

```bash
python3 -m unittest discover -s tests -p test_theorem_review.py
python3 scripts/check_theorem_locks.py "$tmp/spec" --closure --locks "$tmp/syntax.json" --generate
A="(cd '$tmp/spec' && lake build && lake env lean --run '$PWD/scripts/proof_cost.lean' Spec.lean Spec) && python3 scripts/check_theorem_locks.py '$tmp/spec' --closure --locks '$tmp/syntax.json'"
B="python3 scripts/check_theorem_locks.py '$tmp/spec' --review --locks '$tmp/locks.json' --review-sha256 '$pin'"
python3 scripts/abba_gate.py --cmd-a "$A" --cmd-b "$B" --pairs 3 --min-gain-pct=-15 --max-regression-pct=15 --json
```

この比較は同じビルドキャッシュで、ビルド・コスト再生・閉包検査を個別に実行した場合と統合した場合を測る。構文検査単独との速度比較ではない。

## 全仮定を同時に満たす自然数を探す

`questions.joint_nat` は引数ごとに異なる値を試す。既定では各引数を 0〜4 とし、最後の引数から順に変えて最大125組を調べる。たとえば `x < y` と `y < z` なら、8組目の `[0,1,2]` で止まる。`--review-nat-max 6 --review-budget 343` を付けると、`x < y` と `y + 5 ≤ z` に対しても `[0,1,6]` が見つかる。探索条件を変えても仕様の指紋は変わらない。

`found` は成立例あり、`not_found` は指定範囲内で未発見、`budget_exhausted` は探索途中での打ち切りを表す。判定できない仮定や未対応の引数があれば `undecidable`、自然数の引数か仮定がなければ `not_applicable` とする。`proved_contradiction` は対象定理が仮定から直接 `False` を証明した場合に限る。探索結果だけで検証を不合格にしない。

## 仕様の独立性と変更の影響を調べる

信頼済みのプロジェクトで次のコマンドを実行する。例では仕様と実装をそれぞれ `Spec`、`Impl` 名前空間に置き、両者を結ぶ定理は外に置く。

```sh
python3 scripts/check_lean_spec_faithfulness.py spec --isolate Spec Impl --json
python3 scripts/change_inventory.py spec --out first.json
python3 scripts/change_inventory.py spec --previous first.json --previous-sha256 "$PIN" --out second.json
```

一つ目の検査は、仕様から実装への直接・間接の参照、型と本体が一致する定義、ローカルの不透明な依存を拒否する。一括検証では `SPEC_NAMESPACE` と `IMPL_NAMESPACE` に両方の名前を指定する。任意の式の意味的な同値性や、数値定数の妥当性までは判定しない。

`PIN` にはレビュー済みの前版の SHA-256 を使う。台帳には定理の証明本体も含めて変更を記録する。`recheck` は変更の影響を受ける候補、`outside_closure` は依存関係をたどっても変更に行き着かない定理を示す。追跡できない入力ファイルの変更や Lean の版の変更があれば、全件を再検証候補に戻す。外部パッケージの内部やプロジェクト外の処理が未検証のため、この台帳を使って検証を省略しない。

## 診断をまとめて実行する

`python3 scripts/lean_worker_pool.py spec sources.json --jobs 2` は、Lean ソース文字列の JSON 配列を入力順に判定する。信頼済みの固定した環境でのみ使う。各ワーカーは直近4種類の import ヘッダーを保持し、候補の宣言と診断を毎回破棄する。実行中に依存先を変えない。失敗した候補があれば終了値は非ゼロになる。正式な検証では従来どおりビルドと公理監査を行う。

## 証明の失敗と対応を記録する

`diagnose_proofs.py` の `routing` は、反例があれば人による確認、矛盾する分岐なら部分証明の見直し、使える局所仮定があれば前提の確認を勧める。分類不能なら再試行は1回までとする。診断から自動で仕様や証明を書き換える処理はない。既存の `examples/ci-diagnostics/cases.json` の4件には、証明の原因を判定できる情報がなく、全件が分類不能だった。実運用の自動振り分けには使わない。

`python3 scripts/eval_agent_efficiency.py outcomes.jsonl --proof-outcomes` は次の形式を1タスク1行で読む。各組は成功数と試行数を表す。試行が0回ならスコアは未測定となる。

```json
{"type":"PROOF_OUTCOME","task":"a","tools":[2,3],"subgoals":[1,1],"passed":true,"assisted":false,"finding":null}
{"type":"PROOF_OUTCOME","task":"b","tools":[1,2],"subgoals":[0,1],"passed":false,"assisted":true,"blocked_by":"lemma1","finding":{"kind":"UNCLASSIFIED","goal":"3 < 2","evidence":"unsolved goals\n⊢ 3 < 2"},"response":"human_review","retries":0}
```

診断があるときは `finding` に診断結果、`response` に実際の対応、`retries` に再試行数を記録する。推奨経路から外れた場合は該当行に警告を残し、非ゼロで終了する。補助の有無は入力記録に依存する。

## 追加検査の実測

比較元は `3bb3234beb53e2985bd50555714f7b06838b2c13`、Lean は 4.36.0 を使った。次の試験は一時プロジェクトを作り、検査ごとに入力を変える。

```sh
python3 -m unittest discover -s tests -p test_theorem_review.py -v
python3 -m unittest discover -s tests -p test_change_inventory.py -v
```

- 仕様が実装を直接呼ぶ場合、別定義を経由する場合、本体をコピーした場合は、いずれもビルドが通り、独立性の検査で不合格になった。仕様の変更後は関連する2定理が再検証候補になり、独立した1定理は依存範囲の外に残った。生成スクリプトの変更を加えると全件が候補に戻った。検証を省略した場合の短縮時間は未測定。
- 偽の数値比較、同じ分岐内の矛盾、局所仮定の見落としの3例を分類した。反例に対して再試行を選んだ記録には警告が出た。これらは診断ログの例であり、任意の命題を反証する検査ではない。
- Apple M5 Max で `import Std` を共有する16本の自然数の等式を処理した。成立する8本と成立しない8本を交互に置き、個別の Lean 起動を A、単一ワーカーを B として A、B、B、A の順に3組を測定した。バッチあたりの中央値は A が10.04秒、B が2.06秒で、全件の合否が一致した。異なる import や大規模な証明での短縮幅は未確認。
