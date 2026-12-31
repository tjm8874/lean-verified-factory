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

`questions.joint_nat` は引数ごとに異なる値を試す。既定の値域は 0〜4、上限は125組。3引数までは最後の引数から順に変える。たとえば `x < y` と `y < z` なら、8組目の `[0,1,2]` で止まる。`--review-nat-max 6 --review-budget 343` を付けると、`x < y` と `y + 5 ≤ z` に対しても `[0,1,6]` が見つかる。探索条件を変えても仕様の指紋は変わらない。

値域が 0〜4 で4〜6引数を調べる場合は、上限にかかわらず先頭125組に同じ直交表を使う。各行は a、b、c を 0〜4 で動かし、p(t) = (a + bt + ct²) mod 5 として、p(0) から p(4) と c を順に並べ、必要な列まで取る。126組目以降は既出の組を除いて辞書順に調べる。ほかの値域や引数の数では最初から辞書順を使う。`enumeration` に列挙法、解が見つかった場合は `premises` に各前提の真偽を記録する。

6引数の125行で、3列の選び方20通りごとに異なる値の組を数えた。辞書順では合計396組、直交表では全2,500組を確認した。先頭3列が狭義単調増加する行は0件から10件に増えた。一方、先頭3列がすべて0で第6列が1になる行は25件から0件になった。4列以上にまたがる条件では、解があっても見落とす場合がある。

`found` は成立例あり、`not_found` は指定範囲内で未発見、`budget_exhausted` は探索途中での打ち切りを表す。判定できない仮定がある組でも、別の仮定が偽なら除外する。除外できず判定が残った組を `unknown` に数え、次の組を調べる。全探索で成立例がなく判定が残った場合や、未対応の引数がある場合は `undecidable`、自然数の引数か仮定がなければ `not_applicable` とする。`proved_contradiction` は対象定理が仮定から直接 `False` を証明した場合に限る。探索結果だけで検証を不合格にしない。

## 仕様の独立性と変更の影響を調べる

非公開の定義も、宣言時の名前から所属する名前空間を調べる。依存関係はファイルごとに異なる内部名でたどる。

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

## 層数の証明書と検証記録（#79）

層数を n、1層の費用を p、利用可能量を a とする。指定した最小層数と最大層数の範囲で n × p ≤ a を満たす最大の n、または解が存在しないという申告を検証する。Lean の `checkCert_sound` は次の1層が収まらないことと費用の単調性から最大性を証明する。解なしの場合は範囲が空か、最低層数でも予算を超えることを確かめる。対象は非負整数のこの制約に限る。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
d=examples/layer-certificate
python3 scripts/layer_certificate.py "$d/formulas.json" "$d/sample.pbcert.json" \
  --sha256 f7b93023eaeb075a4184165e9ac070d17d9a17eb5f12d449de2777b7b57864e3
python3 scripts/proof_receipt.py "$d" --locks "$d/theorem_locks.json" \
  --receipt "$(mktemp -d)/receipt.json" --candidate exactFit
python3 -m unittest discover -s tests -p test_proof_receipt.py -v
```

入力のハッシュは信頼できる場所で管理する。証明書は問題と同じ順番で1件ずつ、最大256件まで渡す。数値は符号なし64ビット整数に制限し、検証時の乗算には Lean の自然数を使う。`--propose` を付けると新しいファイルに候補を書いて検証する。既存の `check_vram_solver.py` では `--certify-layers` を付けると、補助関数の比較データから等間隔で最大64件を取り出して追加検証する。全行の Rust 比較は維持する。

LeanSonic の固定版 `f8ba0687614b4f6c2cf59c26b04255b7a3f41d9e` から `max_fit_layers` を取り出し、Mac 上の rustc 1.94.1 で実行した。20,241件で元の関数、条件分岐を加えた関数、計算した候補値が一致し、そのうち64件の証明書を Lean で再検証した。Linux 向けの MIR 取得と変換はこの試験に含まない。

信頼済みの単一モジュールで外部依存がない場合に、`LEAN_SPEC_DIR` と `THEOREM_LOCKS_FILE` に加えて未使用の出力先 `PROOF_RECEIPT` を指定すると、Gate 1 が検証記録を作る。構文ロックとソースを全件照合し、一時ディレクトリで再コンパイルして `leanchecker` と公理監査を実行する。各定理の実在もコンパイル結果と照合する。出力はその時点の証拠なので、検証時は終了値と今回生成したファイルを両方確認する。定義本体を固定する場合は別途クロージャーの検証が必要になる。

再コンパイル時の上限は `PROOF_HEARTBEATS`（既定200,000）、再コンパイルから検査終了までの制限時間は `PROOF_SECONDS`（既定60秒）。超過時は `non_terminating` と記録して失敗する。これは上限内に終わらなかったという意味で、数学的な非停止の証明ではない。通常の Lake ビルドや構文解析には別の制限が適用される。

`--candidate` で指定した補題については、その宣言より前の文脈だけを使い、`rfl` と `simp` を1回ずつ試す。どちらかで証明できれば候補から外す。元の定理は検証記録に残る。単独で使える Lean の標準機能に範囲を絞った。

ローカルの ABBA 試験では、上限128層、利用可能量2,000、1層の費用21〜30の10問について、同じ上界を `Fin 129` 上で検証した。直接 `decide` で解く場合と、候補の最大性を確認して上界を導く場合を3組比較した。コンパイルと独立検査を含む中央値は3.20秒と2.96秒、最大常駐メモリの中央値は約435 MiB と416 MiB だった。候補値の計算は両方に含めた。同時に別の試験も実行しており、大規模制約での優位性は未確認。

## 数値の反例、等式の証明、仕様の強さ（#81・#82）

`check_numeric_claim.py` には JSON で問題を渡す。次の3例では、最初と最後が問題を検出して終了値1を返し、中央の等式は終了値0を返す。入力ファイルの SHA-256 は事前に固定する。

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
d=examples/numeric-claims
python3 scripts/check_numeric_claim.py "$d/boundary.json" \
  --sha256 03b209519ece19041fe51986a0b57bf6e033d3fa387c0972e669598c01c1328b
python3 scripts/check_numeric_claim.py "$d/identity.json" --cofactors "$d/cofactors.json" \
  --sha256 432db93bbda9c41e1fa0fae943e58176332d65e9dfc6282119ba691ab939d204
python3 scripts/check_numeric_claim.py "$d/weak.json" --strength \
  --sha256 d5567d4e4d93a03904f8d002ac62b8611e8cf2ba7966cc566b656175eec234c0
```

整数区間の両端とその内側の隣接点、区間に含まれる −1、0、1 に加えて、両辺の差が増加から減少、または減少から増加に転じる候補も調べる。比較するのは正の分母を持つ一変数の多項式で、係数は定数項から8次までの整数を順に並べる。Python では有理数、Lean では分母を払った整数で `<`、`≤`、`=` を照合する。

最初の例では x = 8 が x/3 < 8/3 を満たさない。全称命題の否定を Lean で証明し、公理監査と `leanchecker` に通った場合に限り `REFUTED` を返す。`--witness` で渡した値が範囲外の場合や証明を確認できない場合は `WITNESS-UNCERTIFIED`、標本から反例が見つからなければ `INCONCLUSIVE` とする。後者も命題の正しさは保証しない。

2番目の例は x² − 1 = (x − 1)(x + 1) を全整数について検証する。右辺は指定した生成元と提出された係数多項式の積の和。両モードとも `--proof` に未使用のパスを指定すると、検証できた Lean ソースを保存する。

`--strength` は最大64個の整数入力を全件調べる。左辺を基準出力として、元の条件を満たすことを確認した後、0への置換、符号反転、1の加減を試す。基準と異なる出力を許す変更が1件でも残れば `UNDERCONSTRAINED` として報告する。複数の出力を意図的に許す仕様では、結果を人が判断する。検査結果から Lean の証明は生成しない。

## 構成を求める課題（#83）

`check_lean_spec_faithfulness.py` に `--constructive-pair make bound` を指定すると、定理 `bound` の結論が定義 `make` を直接参照するか調べる。複数の組を指定できる。通常のゲートでは `LEAN_SPEC_FAITHFULNESS=1` と `CONSTRUCTIVE_DEF`、`CONSTRUCTIVE_THEOREM` を設定する。定義の欠落、命題や証明だけを返す定義、存在だけを示す結論、仮定からの参照だけで済ませた定理、ローカル定義をたどって見つけた `noncomputable` や古典選択を報告する。定理の強さや外部ライブラリを含む計算可能性の保証は別途必要になる。

`--proof-outcomes` では、各行に `model`、`task_kind`（`constructive_def_thm`、`declarative_proof`、`repair`）、真偽値の `instruction_violation` を追加できる。モデルと課題別に成功率を出し、指示違反率は評価のある行だけで計算する。評価がなければ `null` となる。

### 区間内の反例を探す（#81・#82）

0 から 1,000 の整数で `0 < (x - 13)²` を調べると、端に近い 0、1、999、1,000 ではすべて成立する。次の例は x = 13 を見つけ、Lean で反証を検証して `REFUTED` と終了値1を返す。

```sh
python3 scripts/check_numeric_claim.py examples/numeric-claims/interior.json \
  --sha256 ecb2f2a5d54766f739b58508fba886a30a596a11c1830e658f9763562b858ed4
```

正の分母を払った両辺の差を P とし、隣り合う値の差 P(x+1) − P(x) を求める。差を取るたびに次数が下がるので、低い次数から順に単調な区間を求め、符号が切り替わる位置を整数の二分探索で絞り込める。この計算は候補を探すために使う。反例が見つからなければ従来どおり `INCONCLUSIVE` とする。

### 名前空間ごとに実装と定理の対応を調べる（#83）

```sh
d=examples/constructive-plan
python3 scripts/check_lean_spec_faithfulness.py "$d" --json \
  --constructive-plan "$d/plan.json" \
  --constructive-plan-sha256 87562d7cf2624b0705e57e404717edf8f77d4bae58de3907d6df1f7995dea483
```

`namespace` とその配下の公開定理をコンパイル結果から取り出す。`pairs` に定理名をキー、実装の定義名を値として登録する。実装を要求しない補題は `allow_declarative` に定理名と理由を書く。例では配分額を求める定義に2件の定理を対応させ、ゼロを配分できるという補題だけを除外した。未登録の公開定理、範囲外の指定、重複、空の理由、存在命題だけを返す別名を検出する。

Gate 1 では `LEAN_SPEC_DIR` とともに `CONSTRUCTIVE_PLAN`、`CONSTRUCTIVE_PLAN_SHA256` を設定する。ハッシュは確認済みの値を独立して管理する。検査対象のソースにコメントを追加しても除外は増えない。非公開定理、内部生成名、外部モジュールの定理は一覧の対象外となる。

## 名前空間と判定の根拠

同じ短い名前の定理が複数あるときは、Lean が確定した宣言名をファイル内の宣言位置と照合し、完全修飾名でコストを記録します。一意の短い名前は既存のロックと互換性を保ちます。比較結果の `pareto` には、証明トークン数と heartbeat の両方を使って、改善、据え置き、悪化、一方だけの改善を記録します。各指標の上限は引き続き適用します。

数値の型が表示されない目標は `unverified_numeric` とし、自動再試行を止めます。表示上は同じ `256 = 0` でも、型が Nat なら偽、UInt8 なら真です。反例の認定には別途、型付きの命題に対する証拠が必要です。

`python3 scripts/allocation_strength.py` は配分の例で、要求と残額をそれぞれ0から64まで変え、4種類の別実装を比較します。要求が残額を超えた場合に0を返す実装は、元の2条件を満たしても2,016組で基準と異なります。残額を使い切る条件を加えると、4種類の違いをすべて検出できます。この追加条件は配分方針を比較するための例です。

## ABBA の判定と試行ごとの検証

```sh
python3 scripts/abba_gate.py --pairs 4 --require-sigma 3 --metric-sentinel 'END ' \
  --cmd-a "echo 'END {\"metric\":10}'" --cmd-b "echo 'END {\"metric\":9}'" --json
python3 scripts/guard_mutation_test.py --catalog templates/guards.toml --json
```

`--metric-sentinel` を指定すると、標準出力の最終行に1回だけ現れる指定の接頭辞と、数値フィールド `metric` だけを含むJSONを受け付けます。十進数として読み取り、表示用の丸めの前に改善率を判定します。非有限値や基準値の中央値が0以下の場合は不合格です。`--require-sigma` は各ABBAブロックの改善量の平均が正で、標準誤差の指定倍以上であることを要求します。

`--reset-cmd` を各試行の直前に、`--verify-cmd` を直後に実行します。両方とも計測時間から除きます。試行番号は環境変数 `ABBA_TRIAL`、AとBの区別は `ABBA_ARM` で渡します。検証コマンドには試行の標準出力を渡し、終了値が0以外なら測定を中止します。検証用の参照値やリセット処理は実験ごとに用意してください。

Factory の標準カタログは改善率の境界を対象に、元の実装での成功と、比較演算子を変更した2通りの失敗を要求します。指定した失敗理由を確認できない場合も不合格です。JSONにはカタログと各実装のハッシュ、検出できなかった件数を記録します。対象は `required_pairs` に登録した項目に限ります。
