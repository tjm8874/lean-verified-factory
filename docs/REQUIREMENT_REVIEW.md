# Lean の説明を原文と照合する独立評価

Lean がビルドできても、「3回まで」の数え方が発言者の意図に合うかは決まりません。読み手が Lean だけから条件を説明し、別の人がその説明を原文と突き合わせます。両方の記録を署名で固定してから、[許可条件の比較](SPEC_DELTA.md)の結果を開きます。判定結果は報告に使います。自動マージやマージの停止には使いません。

## 架空の3件で試す

```sh
python3 -B examples/requirement-review/demo.py
```

[見本の入力](../examples/requirement-review/study.json)と使い捨ての鍵を使います。2件は設定した正解と一致し、1件は読み手の説明を保留にします。集計は2/3です。回答はスクリプトで用意したため、独立した評価の実績には含めません。Python 3.12 と、署名の作成・検証に対応した OpenSSH が必要です。

## 誰が何を見られるか

| 担当 | 受け取る資料 | 確定する記録 |
|---|---|---|
| 出題者 | 担当分の要求と Lean、根拠 | 正解、対象の版、同じ規則に由来する問題の識別子 |
| 管理者 | 非公開の全問題と採点条件、各担当の公開鍵 | 評価前に登録した資料の SHA-256、配布先、確定した二つの回答と集計 |
| 読み手 | 順序を入れ替えた匿名 ID と、必要な型・定義だけ | Lean から読み取った条件と例外。判断できない場合は保留 |
| 照合担当 | 匿名 ID、署名を確認した説明、単位ごとの原文 | 一致、弱い、強い、無関係、保留のいずれかと理由 |

管理者が資料を配布します。候補 PR のジョブには原文・回答・正解・鍵を渡しません。読み手には質問への回答、期待例、コメント、図、差分、反例、正解を見せません。照合担当にも機械の結果や正解は見せません。配布ファイルを編集し直すと SHA-256 が変わります。各担当が実際に受け取ったファイルを使ってください。

管理者は担当ごとに別の保護された [OpenSSH の署名者一覧](https://man.openbsd.org/ssh-keygen.1#ALLOWED_SIGNERS)を用意します。署名の識別子と鍵の両方が異なることを検査します。同一人物が複数の鍵を管理していないこと、担当者が事前に正解を見ていないことは運用側で確認します。

## 1. 管理者が採点条件と問題を固定する

[見本の JSON](../examples/requirement-review/study.json) と同じ形式で `study.json` を非公開の場所に作ります。公開例の `salt` は再利用せず、実施ごとに `python3 -c 'import secrets; print(secrets.token_hex(32))'` で生成します。

- `mode` は試験用の `development` か、独立した本試行用の `heldout` です。`reader` と `judge` は出題者以外の別々の署名者です。`development.authors` と `development.families` に開発に使った出題者と規則の系列をすべて記録します。
- `cases` には問題ごとに安定した `id`、`domain`、`author`、`family`、[台帳](REQUIREMENT_TRACE.md)の `unit` と `rule`、`requirement`、`lean`、`gold` を入れます。`requirement` は質疑で確定した条件を含む単位原文です。`gold` は `equal`、`weaker`、`stronger`、`unrelated` のいずれかです。
- `source_sha256` には候補 Lean 全体の識別値を入れます。`lean` は読み手用の抜粋です。コメント、例、文字列、指示コマンドなどは拒否します。原文が変数名に紛れていないか、必要な前提が抜粋時に失われていないか、抜粋と元の定義が対応するかは出題者と管理者が確認します。このプログラムは受け取った Lean を実行しません。
- 機械判定を使わない場合、`basis_sha256` と `comparison` には `null` を入れます。照合する場合は署名済み台帳から得た基準の識別値と、たとえば `{"allow_result":"true","glossary_sha256":"…","bounds":{"retried":[0,4]}}` を登録します。辞書の SHA-256 は候補版の値です。入力の型全体を使う場合は `bounds` に `null` を入れます。前版との比較だけなら `basis_sha256` は `null` です。
- 判定用の環境、ツールの版、採点条件と `study.json` の SHA-256 を読み手への配布前に別権限で保管します。以後の `STUDY_SHA256` はその保管先から取得します。手元の入力から都度計算して渡すと、差し替えに気付けません。

## 2. 管理者が読み手用のファイルを作る

```sh
umask 077
tool="$FACTORY/scripts/check_requirement_review.py"
python3 "$tool" prepare --study study.json --study-sha256 "$STUDY_SHA256" --out lean.json
```

読み手には `lean.json` だけを渡します。入力順と正解の並びを隠すため、非公開の乱数と問題一式から配布用の ID を作ります。出題内容や採点条件が変わると ID も変わり、以前の回答は使えなくなります。

読み手は次の形で `reading.json` を作り、本人の環境で署名します。`packet_sha256` は受け取った `lean.json` のファイル全体の SHA-256 です。全 ID に説明を書き、説明できなければ `null` とします。

```json
{
  "schema": "factory.reading.v1",
  "packet_sha256": "<配布された lean.json の SHA-256>",
  "answers": {"<配布 ID>": "一時的な失敗で、再送済みの回数が3未満なら許可する。"}
}
```

```sh
ssh-keygen -Y sign -n factory.reading -f "$READER_KEY" reading.json
```

## 3. 署名を検証してから照合を依頼する

管理者は `reading.json` と `reading.json.sig` を受け取り、署名を検証します。出力された `comparison.json` だけを照合担当に渡します。

```sh
python3 "$tool" compare --study study.json --study-sha256 "$STUDY_SHA256" \
  --reading reading.json --reading-signature reading.json.sig --readers "$READERS" \
  --out comparison.json
```

照合担当は、説明どおりの条件なら原文より許可が広がる場合を `weaker`、狭まる場合を `stronger` とします。無関係な内容は `unrelated`、説明がない場合、広がる例と狭まる例が混在する場合、判断できない場合は `pending` とし、理由を残します。混在は正式な80件とは別の開発試験で扱います。

```json
{
  "schema": "factory.judgment.v1",
  "packet_sha256": "<配布された comparison.json の SHA-256>",
  "answers": {"<配布 ID>": {"label": "equal", "reason": "回数の境界と失敗の種類が一致する。"}}
}
```

照合担当は `judgment.json` を作り、本人の環境で署名します。

```sh
ssh-keygen -Y sign -n factory.judgment -f "$JUDGE_KEY" judgment.json
```

## 4. 両方の記録が確定したら管理者が集計する

```sh
python3 "$tool" score --study study.json --study-sha256 "$STUDY_SHA256" \
  --reading reading.json --reading-signature reading.json.sig --readers "$READERS" \
  --judgment judgment.json --judgment-signature judgment.json.sig --judges "$JUDGES" \
  --out private-report.json
```

- 機械の結果を開示する場合は `--machine machine.json --machine-sha256 "$MACHINE_SHA256"` を加えます。入力は `{"schema":"factory.machine.v1","results":{"C001": …}}` の形です。`…` の位置に、独立した検証環境で生成した [Delta.json](SPEC_DELTA.md) の内容をそのまま入れます。認証した実行結果を管理者が束ね、候補の作者から独立した経路で固定した SHA-256 を使います。集計側では入力の版、範囲、許可の向き、判定と証明記録の整合を確認します。Lean の再実行は検証環境で行ってください。
- 前回の独立評価とは `--prior private-report-old.json --prior-sha256 "$PRIOR_SHA256"` で比べます。同じ問題 ID の役割が変わっていないことを確かめ、評価の変更・追加・削除を集計します。前の Lean との形式的な差 `previous_delta` と、前回の担当者の評価からの変化 `review_change` を別々に表示します。
- 正解と個別の評価を含む `private-report.json` は管理者のみが保管します。署名済みの原記録・判定理由も別途保管します。出力は新規ファイルに限定し、権限は所有者のみの読み書きとします。標準出力も共有前に確認してください。少数の集計から個別の答えを推測できる場合があります。
- 読み手が保留にした問題は照合担当も `pending` とします。回答 ID の欠落・追加や、同一鍵の使い回しは入力エラーです。機械の結果がない場合は `not_checked` とし、呼び出し側の責務は `caller_pending` とします。両者が「一致、弱い、強い」のいずれかを付けた場合だけ、機械との食い違いを数えます。機械判定の「混在」を「無関係」に読み替えません。
- 終了値 `0` は処理の完了を表します。入力や署名の検証に失敗した場合は `1` を返し、原文を含む例外の詳細は出しません。採点結果にかかわらず `report_only` は `true` です。

### 一つの規則に複数の発言が対応する場合

再試行の規則には回数と失敗の種類の二つの条件があります。回数だけが変わっても、規則全体で見れば許可範囲が変わります。その結果だけでは、個々の発言のどれに差があるかは決まりません。一つの規則に複数の判定条件が対応する場合や、一つの単位が複数の規則にまたがる場合は、`formal_delta` に規則の判定を残し、`machine_scope` を `rule_only` とします。担当者との一致・不一致の集計からは外し、正解に対する採点の分母には残します。

## 独立評価に進む条件

`heldout` は Factory・LeanRein の2領域で、それぞれ4分類を10件ずつ、合計80件に固定します。領域の出題者を分け、開発用の出題者と規則の系列を除きます。登録した ID 間の重複は機械で検査します。登録漏れ、名義の違い、内容が同じ別名の規則は管理者が確認します。

正解は全体64/80以上、弱化16/20以上、強化16/20以上のすべてが必要です。保留も分母に含めます。`threshold_met` はこの数値条件だけを示し、`development` では `null` です。拙速に必須検査へ移さないよう、次の項目を別に記録します。

| 確認項目 | 再現方法または条件 |
|---|---|
| 削除・改名の検出と正常例 | `python3 -B examples/requirement-trace/replay_scope.py /path/to/LeanRein` で、固定した3宣言を一時 Git リポジトリで変更し、削除と改名の全件検出、復元時と新基準での合格を確認する。実際の人の承認を含まない |
| 既知の条件変更の方向 | `python3 -B examples/spec-delta/replay.py /path/to/LeanRein` で開発用の12組を確認する。強化と弱化は全件正解を求める。混在と一致は別に数える |
| 実運用の負担 | 同じ入力と環境で変更前後の検査を交互に実行し、初回と再実行それぞれで、必要な全処理が終わるまでの所要時間の中央値が10%増以内か確認する。通常の変更を繰り返し止めないかも確認する |

試験に使った問題、結果を見て調整した問題、公開例は80件に数えません。判断が難しい例も集計開始後に分母から外しません。実運用への移行は [Issue #31](https://github.com/tjm8874/lean-verified-factory/issues/31) で別に判断します。

## GitHub Actions で5ゲートの所要時間を測る

[Factory review timing](../.github/workflows/review-timing.yml) は `main` で手動実行する計測専用のワークフローです。通常の PR 検査とマージ条件は変えません。公開済みの再試行規則と固定した LeanRein のソースだけを使います。運用の原文、鍵、個別の回答を入力する欄はありません。

```sh
gh workflow run review-timing.yml --ref main
```

同じ Ubuntu ランナーで、変更なし、コメント追加、自然数の「3未満」を「2以下」に書き換えた場合を測ります。最後の例では表記に依存する補助証明が止まるため、計測用コピーの `retryNoTemporary` で全条件に同じ補題 `Nat.lt_succ_iff` を使います。定理の主張とリリース時の検査コードは変えません。各回ともプロジェクトを新しく作って初回を測り、直後に同じプロジェクトで再実行します。ランナーの起動、依存先の取得、OS のファイルキャッシュの消去は計測に含みません。

| 条件 | 5ゲート | 追加の報告処理 |
| --- | --- | --- |
| A | v0.15.0、135テストを直列実行 | なし |
| C | v0.18.0、環境内の定理検査と169テストを4プロセスで実行 | なし |
| B | C と同じ | 別のチェックアウトで署名付き台帳の作成・照合、読み取りと判定の署名、Lean による差分検証、採点を並行実行 |

経過時間は、その回に必要なすべての処理が終わるまでです。A と B は並行化を含む版全体の比較、C と B は報告処理の追加分の比較です。順序は `ACBBCA`、`CABBAC`、`ACBBCA` です。対照を一つ選ぶと、どちらも ABBA が3巡し、各条件で初回6件、再実行6件を得ます。各区分の中央値を丸める前に比較し、増加が10%以内かを記録します。ゲート内の性能試験は、保護対象パスの照合結果が一致することを先に確かめ、従来の照合と正規表現を事前にコンパイルする照合を ABBA で3巡します。

報告処理の署名にはその場で作った試験鍵を、回答には固定文を使います。最初に上限を広げた例を「弱化」と判定できることも確認します。正常例に対する誤警報、ゲート停止、報告の失敗は別に数えます。同じ3例を繰り返すため、独立した12件の変更に対する誤停止率は推定できません。人やエージェントの回答待ち時間、外部保管先との通信、実際の PR を止めた実績も含みません。

結果は `factory-review-timing` の `plan.json`、`samples.jsonl`、`summary.json` と各回のログに残ります。欠測、実行の省略、検査失敗があれば合格扱いにしません。10%を超えた場合も測定結果を残します。結果にかかわらず独立判定は報告専用です。

## ローカルで全テストを並行実行する

`scripts/run_factory_tests.py` はリポジトリ直下から実行する任意の検査です。Lean 4.36、OpenSSH、[LoopGuards の固定版](../examples/lean-design/README.md)など、統合試験の依存先を用意した環境で使います。

```sh
work=$(mktemp -d)
git -C "$LEANREIN" show 8aeb0214366919c35316c56360e1371b1e602084:spec/LeanRein/LoopGuards.lean > "$work/LoopGuards.lean"
export FACTORY_LOOPGUARDS="$work/LoopGuards.lean"
python3 -B scripts/run_factory_tests.py --jobs 4
```

`check_all_gates.sh` の Gate 3 で使う場合は `DIFF_TEST_CMD='python3 -B scripts/run_factory_tests.py --jobs 4'` を設定します。テスト ID は標準の `unittest` で探索し、別プロセスで実行した全 ID と照合します。失敗・スキップ・重複・漏れがあれば終了値は1です。テンポラリディレクトリを個別に作る二つの Lean 統合試験クラスだけをメソッド単位に分けます。ほかはモジュールごとに実行します。ガードの変異試験は全テストが完了した後で実行してください。既定の CI コマンドは変更しません。
