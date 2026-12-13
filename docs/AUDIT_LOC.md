# 巡回検証の結果を使って人が監査する行数を集計する

[監査の原則](IMPLEMENTATION_TO_LEAN_BRIDGE.md#verified-generated-code-and-human-audit-limits) に従い、再生成したコードと検証結果の両方を照合します。集計の単位は空行とコメントを含む物理行です。生成ファイルの一部にしか証明がない場合、証明の及ぶ範囲だけを人の監査対象から外します。

| JSON の項目 | 意味 |
| --- | --- |
| `total_loc` | 指定範囲の全行 |
| `human_audit_loc` | 人が監査する行。全体とファイルごとの上限をこの値に適用する |
| `proved_generated_loc` | 再生成した Go または Rust と元の Lean 仕様の同値性を全入力について証明した行 |
| `tested_sql_loc` | 再生成が一致し、Lean・実行コード・DB の照合と、制約違反を試すテストの両方を通った SQL の行 |
| `generated_in_human_loc` | 登録済みの生成範囲のうち、人の監査対象に残った行。`human_audit_loc` の内数 |

全行数は **人が監査する行数 ＋ 証明済みの行数 ＋ テスト済み SQL の行数** です。SQL のテストから全入力での同値性は主張できません。Lean の仕様、手書きの呼び出し側と副作用の境界、検証を支えるツールや CI は引き続き人がレビューします。

## LeanRein での集計例

[LeanRein のコミット `8aeb0214`](https://github.com/tjm8874/LeanRein/tree/8aeb0214366919c35316c56360e1371b1e602084) で、[集計対象の一覧](../scripts/export_go_audit.py) の `ROOTS` に含まれる223ファイルを調べた結果です。仕様やテスト、CI も含めているため、LeanRein 独自の15,000行の監査枠とは集計範囲が異なります。

| 対象 | 全行 | 人が監査 | 証明済み | テスト済み SQL | 人が監査する生成行（内数） |
| --- | ---: | ---: | ---: | ---: | ---: |
| `internal/policy/machines_gen.go` | 482 | 446 | 36 | 0 | 446 |
| `internal/policy/constants_gen.go` | 33 | 33 | 0 | 0 | 33 |
| `db/schema.sql` | 1,603 | 1,541 | 0 | 62 | 295 |
| **対象全体** | **43,119** | **43,021** | **36** | **62** | **774** |

- Go は30関数のうち、外部送信と承認に関わる6関数を元の Lean 仕様と照合しました。500行を上限とする場合、`machines_gen.go` の判定には446行を使います。
- SQL は生成領域357行のうち、挿入と更新を検査する4トリガーの本体62行が対象です。判定を1,130件照合し、SQLite で制約違反やデータの由来などを60項目検査しました。手書きの部分や範囲を示すマーカーは人が監査します。
- `--json` の `files` でファイル別の集計と、各関数・トリガーの開始行、終了行、対応する定理名やテスト名を確認できます。

## 1. 保護された環境で証拠を作る

[巡回検証の準備](GO_ROUNDTRIP.md) に従い、レビュー済みの Factory と LeanRein を使ってください。Factory は変更のない Git チェックアウトで実行します。対象コミットから取り出したコードとテストを実行するので、信頼できるコミットを選びます。作業中の LeanRein のファイルは書き換えません。

```sh
LR=../LeanRein
rev=8aeb0214366919c35316c56360e1371b1e602084
R="$(mktemp -d)/full"
python3 -B scripts/setup_go_roundtrip.py --repo "$LR" --revision "$rev"
python3 -B scripts/check_go_roundtrip.py --repo "$LR" --revision "$rev" --ssot --out "$R"
```

検証成功時の最終行に表示される `report.json` の SHA-256 を `REPORT_SHA` に渡します。次のコマンドは検証時のコミットから集計対象を取り出し、各証拠のハッシュ、定理、変異テストの結果を照合し、SQLite のテストを再実行します。成功すると `$R/ssot.audit.json` を新規作成し、その SHA-256 を `sha256` に出力します。既存の記録は上書きしません。

```sh
python3 -B scripts/export_go_audit.py --stage ssot --repo "$LR" \
  --report "$R/report.json" --report-sha256 "$REPORT_SHA"
```

**検証ジョブの出力したハッシュを、候補の変更から独立した経路で渡してください。** PR の作成者が証拠と期待値を両方書き換えられると、ハッシュの照合だけでは改ざんを防げません。生成器、検証ツール、対象範囲、上限、ジョブ定義とその出力を保護します。対象関数やテストが変わったら、範囲と対応関係を人が確認したうえで検証し直します。

## 2. 検査対象のファイルと照合する

上の `sha256` を `LOC_SHA` に渡します。再現例では検証時に取り出したファイルを使います。PR の判定では `CANDIDATE` に実際の変更を含むチェックアウトを指定します。証拠を保管したディレクトリはそのまま残します。

```sh
CANDIDATE="$R/ssot/downstream"
python3 -B scripts/measure_audit_loc.py --repo-root "$CANDIDATE" \
  --manifest "$R/ssot.audit.json" --trusted-sha256 "$LOC_SHA" --json
```

- `--max-human-loc` と `--max-file-loc` はそれぞれ全体と各ファイルの上限です。指定した値と同じ行数なら成功します。上限超過時は集計と超過箇所を返し、終了コードを1にします。
- ファイルの追加・削除、Lean 仕様の変更、手編集、未登録の生成マーカー、証拠の欠落や不一致はエラーです。集計値を返さずに終了します。再生成が一致しても、検証範囲を登録していない生成行は人が監査します。
- 基礎演算と予約処理は `--stage roundtrip` または `--stage reservation` で出力できます。`--repo` は不要です。検査には `$R/roundtrip` または `$R/reservation` の別コピーを使います。生成元と検査対象が同じファイルなら検査を拒否します。
- `measure_audit_loc.py` は証拠を読み取って検査します。マニフェストに書かれたコマンドの実行や、Lean の再コンパイルは行いません。

## 3. Gate 2 に組み込む

下流の既存のゲート設定に次の環境変数を加えます。`HYGIENE_ROOT` は検査対象のルートです。再生成の前に照合するため、手編集を上書きして見逃すことを防げます。

```sh
export HYGIENE_ROOT="$CANDIDATE"
export AUDIT_LOC_MANIFEST="$R/ssot.audit.json"
export AUDIT_LOC_SHA256="$LOC_SHA"
# 必要な場合だけ、承認済みの上限を設定する
# export AUDIT_MAX_HUMAN_LOC=...
# export AUDIT_MAX_FILE_LOC=...
./scripts/check_all_gates.sh
```

`AUDIT_` で始まる上記4項目のいずれかを設定すると、マニフェストとハッシュが両方必要になります。未設定の既存リポジトリではこの検査を実行しません。導入先の必須ジョブでは両変数を必ず渡し、未設定による検査漏れを防いでください。従来の生成差分検査や Lean 検証網羅率の集計は引き続き使えます。

## 別の検証ジョブから使うとき

`factory.audit-loc.v1` の例は上記の `ssot.audit.json` と [テスト用の入力](../tests/test_audit_loc.py) にあります。マニフェストの形式と失敗条件は [集計ツール](../scripts/measure_audit_loc.py) が定義します。

- `roots` は重複のない、リポジトリ相対のファイル名またはディレクトリ名です。配下の全ファイルを UTF-8 で読みます。絶対パス、`..`、シンボリックリンクは拒否します。`inventory_sha256` はファイル名と生バイトの SHA-256 の対応表を `tree_digest` で固定します。
- `report` は成功した検証結果の JSON です。`evidence` はその結果、再生成物、証明、テストログなどのマニフェスト相対パスと SHA-256 の対応表です。`targets` に対象 `file`、元の Lean ファイル `ir`、再生成物 `emitted`、範囲 `units`、検証結果 `proof` を指定します。検証の主張がない場合は `units: []` と `proof: null` を使います。
- `units` の `first` と `last` は再生成物の先頭を1とし、両端を含みます。SQL は開始マーカーが1行目です。各範囲に `name` と生バイトの `sha256` を付けます。SQL は `parity` と `adversarial` を成功したテスト名に結び付け、同じスキーマで実行した検査の結果も記録します。Go と Rust は `theorem` を Lean の公理検査、カーネルへのエクスポート、`con-ron --verified` の成功ログに結び付けます。
- Rust はさらに `proof.receipts` に関数名と Anneal の検証記録の対応を指定します。選択した関数、ソース、定理、独立検査が一致し、未解決の仮定や保留事項がないことが条件です。取得した MIR だけを検証した結果では、生成ソースから配布バイナリまでの対応は保証できません。付属の Go 用コマンドは Rust の証明を発行しないので、Rust の行は監査対象に残ります。
