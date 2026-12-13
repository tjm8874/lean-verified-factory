# 発言から Lean 宣言までの対応を検査する

`check_requirement_trace.py check` が合格を返すのは、承認した発言・対応表と検査対象の宣言がそろい、版と署名の照合が済んだ場合です。原文と仕様の意味が一致するかは `semantic_review`、呼び出し側で確認すべき条件は `caller_pending` に分けます。検査は個別に実行し、初期設定ではマージ条件に含めません。

## 架空の例で試す

Python 3.12、Git、Elan にインストール済みの Lean 4.36.0、SQLite 3.37 以降、`ssh-keygen -Y` を使います。v0.15.1 の Git オブジェクトを読めるチェックアウトで実行してください。

```sh
python3 -B examples/requirement-trace/demo.py
```

[架空の質疑](../skills/grill-human/assets/retry.json)から[4つの単位](../examples/requirement-trace/units.json)を取り出して `FactoryRules.canRetry` に結び付けます。回数の上限と一時的な失敗だけを許す条件は `linked`、初回を除外した回数を渡す処理と失敗の分類は `caller_pending` です。試験用の鍵は一時ディレクトリ内で作成・破棄し、人の承認は記録しません。

## 運用時は権限を分ける

1. **宣言一覧を作るジョブ**は非公開の発言、台帳、署名鍵にアクセスできないようにします。Lean はメタプログラムを実行できるため、信頼する検査器を使い、資格情報を渡さない隔離環境で実行してください。
2. **承認者**は発言と対象範囲、判定文、正例・負例、除外理由を確認して、合意した版に署名します。起草担当に承認鍵は渡しません。
3. **台帳の管理者**は署名済み記録を受け付け、追記後の末尾を別の鍵で署名します。起草側に提供するのは追記依頼の窓口だけです。SQLite ファイルと管理用コマンドは管理者の権限で保護します。
4. **検証担当**は信頼するコードで台帳を読み、別管理の最新の署名・ダイジェストと照合します。候補 PR のチェックアウトから検証器を起動しないでください。公開できる結果は件数、対象コミット、内容を推測できない単位 ID とその状態に限ります。

このリポジトリで提供するのは各工程のコマンドです。認証基盤、隔離環境、保護された署名者一覧、鍵の発行、最新記録の配布・バックアップは運用側で管理します。[SQLite のファイル](https://www.sqlite.org/serverless.html)に直接アクセスできる管理者に対し、トリガーだけで削除や改ざんを防ぐことはできません。

## 1. Git の指定版から対象を取り出す

`F` は信頼する Factory の絶対パスです。`REPO` は対象のローカルリポジトリ、`COMMIT` は検査したい完全なコミット ID です。リポジトリの識別子と実際の取得元との対応もジョブ側で確認します。

```sh
python3 "$F/scripts/export_requirement_inventory.py" --repo "$REPO" \
  --commit "$COMMIT" --scope "$SCOPE" --out inventory.json
```

[範囲の例](../examples/requirement-trace/scope.json)の `root` 以下の Lean ファイルを、依存順に並べた `modules` と除外理由のある `excluded` に分けます。未登録ファイルがあれば失敗します。初版は Lean 同梱のライブラリと、指定したソースだけでコンパイルできる範囲が対象です。プロジェクトの Lake フックは呼び出しません。

検査器は指定コミットの Git blob を直接読み、Lean が読み込んだモジュールごとに公開宣言を列挙します。完全修飾名、種別、行範囲、型と該当行の SHA-256、モジュールの全バイト、ツールチェーン、出力に使った検査器の識別値を記録します。内部名と非公開名は件数を残します。位置不明の公開宣言や未対応の種類は自動で除外しません。

出力したファイルの SHA-256 は、候補側で変更できない経路から検証担当に渡します。候補が提出したファイルをその場でハッシュするだけでは、独立した照合になりません。

## 2. 非公開の対応表を確認して署名する

`PLAN` は grill-human の確認用 JSON、`UNITS` は非公開の対応表です。原文、質疑、対応表、承認記録、短い原文のハッシュはすべて公開リポジトリの外で管理してください。

- `message` は `request` または `answer:1` から始まる回答 ID です。`start` 以上 `end` 未満の UTF-8 バイト範囲で区切ります。範囲の重複や隙間は許されません。要求に含めない範囲は `omissions` に同じ3項目と `reason` を記します。
- `role` は `predicate` または `caller` です。一つの単位に複数の `links` を付けられます。`rule` は判定規則 ID、`name` は宣言の完全修飾名です。`positive` と `negative` はその規則の例を0から数えた番号で、真と偽の例を1件ずつ指定します。初版は真偽で答える規則が対象です。
- 全規則と全単位を対応付けます。範囲外と合意した公開宣言だけを `excluded` に完全修飾名と理由の組で記録できます。除外内容の変更にも再承認が必要です。

```sh
umask 077
python3 "$F/scripts/check_requirement_trace.py" prepare \
  --plan "$PLAN" --units "$UNITS" --inventory inventory.json \
  --inventory-sha256 "$TRUSTED_INVENTORY_SHA256" --commit "$COMMIT" \
  --approver "$IDENTITY" --previous initial --out approval.json
```

この段階の `UNSIGNED` と `REVIEW_SHA256` は承認の証明にはなりません。確認済みの版について、承認者が自分の環境で次の操作を行います。

```sh
ssh-keygen -Y sign -f "$APPROVER_KEY" -n factory.approval approval.json
```

## 3. 台帳に追記し、外部に末尾を保管する

`APPROVERS` と `AUDITORS` は別々に保護した [OpenSSH の署名者一覧](https://man.openbsd.org/ssh-keygen.1#ALLOWED_SIGNERS) です。前者に承認者の ID と公開鍵、後者に `ledger` と別の公開鍵を登録します。初回だけ次のように台帳を作ります。

```sh
python3 "$F/scripts/check_requirement_trace.py" append \
  --db "$DB" --approval approval.json --signature approval.json.sig \
  --approvers "$APPROVERS" --initial > head.json
ssh-keygen -Y sign -f "$LEDGER_KEY" -n factory.checkpoint head.json
shasum -a 256 head.json
```

追記に成功したことを確認してから署名します。台帳には連番、前のハッシュ、記録時刻、リポジトリ識別子、承認記録と署名の SHA-256 を残します。元の資料と署名済みの承認記録も版ごとに非公開で保存します。信頼する別の保管先で `head.json`、署名、最新の SHA-256 を管理してください。古い署名と台帳を一緒に戻す操作は、独立した最新値と照合して検出します。

2回目以降は `prepare --previous` に直前の保護済み SHA-256 を渡します。`append` の `--initial` を以下の `check` と同じ3つのチェックポイント引数に置き換え、直前の署名と照合してから追記します。新しい末尾には別のファイル名を使い、旧版を残します。追記後に署名や配布が止まった場合、最新の照合が成立するまで結果を使用しないでください。

## 4. 候補の版を照合する

`CANDIDATE` の一覧も手順1で独立に取得します。検証ジョブでは承認時の原文、対応表、署名済み資料を使います。

```sh
python3 "$F/scripts/check_requirement_trace.py" check \
  --plan "$PLAN" --units "$UNITS" --inventory candidate.json \
  --inventory-sha256 "$TRUSTED_CANDIDATE_SHA256" --commit "$CANDIDATE" \
  --db "$DB" --approval approval.json --signature approval.json.sig \
  --approvers "$APPROVERS" --checkpoint-sha256 "$LATEST_SHA256" \
  --checkpoint-signature head.json.sig --auditors "$AUDITORS"
```

削除・改名・追加、同名での本体変更、入力ファイルや検査範囲の変更は終了コード1で報告します。意味を保った編集でも入力が変わると `recheck` になります。意図した変更は差を確認してから新しい版に署名します。原文や署名の不一致では、秘密を含み得る詳細を表示しません。

署名した基準を [許可条件の比較](SPEC_DELTA.md) に使う場合は、承認した版に対する `check` に `--export-basis reference.json` を指定します。原文の意図との照合は [独立評価](REQUIREMENT_REVIEW.md) で別に記録します。
