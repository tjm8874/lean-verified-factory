# 調査資料の訂正から見直すべき判断を探す

[親 Issue #42](https://github.com/tjm8874/lean-verified-factory/issues/42) · [ロードマップ](../../ROADMAP.md) · [実現プラン](../../docs/CONTINUOUS_REQUIREMENTS.md)

v0.19.0 では、調査担当が整理した資料・提案と、架空の過去の判断を照合します。資料が訂正されたとき、どの提案の前提が変わり、どの判断を再審議する必要があるかを報告します。ネットワーク接続、定期実行、署名、Lean 正本の更新は行いません。

```mermaid
flowchart LR
  A["LeanRein の問い"] --> P["ページ分割"]
  B["架空の調査メモ 第1版"] --> P
  X["メモの訂正 第2版"] -->|第1版を訂正| B
  P --> R["再審議 1件"]
  C["LeanSonic の問い"] --> T["トークンの分割"]
  T --> H["保留を維持"]
```

## 公開例を再現する

リポジトリのルートで Python 3.12 と SQLite 3.37 以降を使います。出力先には毎回、新しいディレクトリ名を指定してください。

```sh
work=$(mktemp -d)
python3 examples/continuous-requirements/reproduce.py --out "$work/trial"
cat "$work/trial/corrected/report.md"
```

1. 調査結果や過去の判断を読む前に、固定した2例を実行し、`observations.json` に結果を書きます。
2. 固定した入力を取り込み、同じ入力の再送、メモの訂正、旧版の遅着を順に試します。`first`、`repeat`、`corrected`、`late` の各フォルダに、その時点の報告を残します。
3. `result.json` で重複して作った提案0件、再審議1件、正本への反映0件を確認します。訂正後も元の判断と当時の参照先は残ります。旧版が再送されても再審議の通知は増えません。

| 公開資料から整理した問い | 実際に試したこと | 確認できる範囲 |
|---|---|---|
| [LeanRein #175](https://github.com/tjm8874/LeanRein/issues/175) で、ページをつないでも行が欠けないか | SQLite で同じ時刻の `s1` と `s2` を1行ずつ取得。時刻だけで続きの行を探すと `s2` が消え、ID も使うと復元できる | 順序が決まった固定の行集合。訂正した架空のメモでは、ページ間で更新がなかったか不明になったため、前提を見直す |
| [LeanSonic #832](https://github.com/tjm8874/LeanSonic/issues/832) で、分割しても同じ ID 列になるか | バイト値と `ab`・`é` の結合2種からなる架空の語彙で、空入力や UTF-8 文字の途中を含む20通りを試す。状態を引き継ぐと全件一致。分割ごとに確定させると6件不一致 | 前処理なし、終端処理は末尾で1回。製品の語彙、任意の分割、実行速度は今回の試験範囲外 |

どちらも公開済みの事例を使った再現です。独立した新発見や製品の検証実績には数えません。履歴の照合を加える場合は、手元の各リポジトリから次のファイルを取り出します。`LEANREIN` と `LEANSONIC` には各リポジトリのパスを設定します。

```sh
git -C "$LEANREIN" show c87f974f6b283c9357cf1fbb13f0a4cd86ce9e87:spec/LeanRein/RelationalSqlSpec.lean > "$work/rein.lean"
git -C "$LEANSONIC" show b46230d7667f8f940b062d631982cc7daf725ddd:spec/LeanSonic/Proofs/StreamingLexerEquiv.lean > "$work/sonic.lean"
python3 examples/continuous-requirements/reproduce.py --out "$work/history" \
  --rein "$work/rein.lean" --sonic "$work/sonic.lean"
```

照合するのは[ページ分割の定理と反例](https://github.com/tjm8874/LeanRein/blob/c87f974f6b283c9357cf1fbb13f0a4cd86ce9e87/spec/LeanRein/RelationalSqlSpec.lean#L464-L481)と[分割処理の定理](https://github.com/tjm8874/LeanSonic/blob/b46230d7667f8f940b062d631982cc7daf725ddd/spec/LeanSonic/Proofs/StreamingLexerEquiv.lean#L76-L113)です。ファイル全体の SHA-256 と宣言名を確かめます。Lean の再ビルドや実装との同値証明は行いません。ファイルを渡さない場合は `not supplied` と記録します。

## 別の調査資料を照合する

```sh
sample=examples/continuous-requirements
python3 scripts/replay_requirements.py --input "$sample" --state "$work/local.sqlite" \
  --out "$work/base" --expect-sha256 d38995531d30b0b19618bbc16da6fc3c5e962b6e48d127aee39bd1a46c990d1f
python3 scripts/replay_requirements.py --input "$sample" --state "$work/local.sqlite" \
  --corrections "$sample/corrections.jsonl" --out "$work/revised" \
  --expect-sha256 03664d12b707da5669f649c314574182c248dadd1a4d2557d5ed766b0ebf09f7
```

`--input` には次の3ファイルを置きます。UTF-8 の JSON Lines で、1行に1レコード、1ファイルにつき最大8,000,000バイトです。ID は英字で始まる96文字以内の英数字、ハイフン、下線を使います。資料の本文に含まれる指示を実行したり、参照先を自動取得したりしません。

| ファイル | 入力時の注意 |
|---|---|
| [evidence.jsonl](evidence.jsonl) | `kind` で調査、観測、仕様、実装、ログ、データ、議事録、規則を区別します。`reference` と `section` で同じ資料の該当箇所を特定します。`version` を固定し、`content` の UTF-8 バイト列の SHA-256 を付けます。公開例の本文は問いの要約であり、ハッシュの対象も要約です。`visibility` は `public`、`synthetic`、`private` のいずれかです。 |
| [proposals.jsonl](proposals.jsonl) | `base` は対象のコミット、`evidence` は参照する版の ID です。仮説、前提、反証用の入力、期待結果、未解決点を記入します。資料を自動で要求に変換する段階には進んでいません。 |
| [decisions.jsonl](decisions.jsonl) | 過去の判断を模した `simulated: true` のデータに限ります。`accepted`、`rejected`、`held` のいずれかと、対象の提案、Lean 宣言、版、理由を指定します。実際の採用や権限の証拠には使えません。 |

同じ記録には同じ ID を使います。再取得時刻だけの違いは重複として数え、初回の時刻を残します。`--expect-sha256` は入力ファイル群をバイト単位で固定します。改行や時刻も変われば値は変わります。各ファイルの SHA-256 を `evidence`、`proposals`、`decisions`、任意の `corrections` に対応付け、キー順、空白なし、末尾 LF の JSON にしたものの SHA-256 です。固定値は管理用の `bundle_sha256` にも記録します。

訂正と撤回は [corrections.jsonl](corrections.jsonl) のように新しい ID と版で追記します。`action` を `correct` または `withdraw` とし、`supersedes` で直前の版を指定します。同じ版の内容変更、参照切れ、訂正の分岐や循環、同一提案の別 ID での登録はエラーになります。`distinct_references` は同じ参照先を一度だけ数えます。資料間の独立性は人が確認します。

## 報告を読む

- 管理用の `report.json` には版ごとの対応と `next` を記録します。`recheck_evidence` は前提と反例の再検証、`resolve_questions` は未回答事項の確認、`test_hypothesis` は仮説の検証を表します。`report.md` で影響する宣言をたどれます。
- `reconsider` は見直す判断の全件、`newly_affected` は今回新たに対象になった判断です。保存後、報告を出す前に停止した場合は別の出力先で再実行し、`reconsider` を確認してください。
- 共有用の `public/report.json` と `public/report.md`、通常の端末出力は件数と固定文だけです。公開可否は件数自体の機密性も考慮して判断してください。入力、SQLite、管理用の報告は非公開で保管します。状態ファイルには資料本文を保存しませんが、提案や判断の文面は残ります。
- データベースは試作用の状態保存に限ります。チェックサムで偶発的な破損を検出できます。署名済みの監査記録は[要求台帳](../../docs/REQUIREMENT_TRACE.md)で別に扱います。

## 署名と再生成の限定試行 (#42)

```sh
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 python3 examples/continuous-requirements/review_fixture.py --out "$(mktemp -d)/review"
```

固定行だけの判断を取り上げる。時刻だけのページ送りと分割ごとの確定は反例により棄却し、
本番の字句解析器との対応、並行更新の扱いは保留する。起草と検証の別々の使い捨て鍵で
判断と資料、Leanファイルのハッシュを結び、変更後の署名を拒否する。
Cursor.lean の固定範囲を9行の判定表へ再生成し、SQLiteと独立した順序比較で全行を照合する。
初版の判定表とMermaid付き設計メモは試験用。資料の訂正後は再審議とし、本体への適用は0件。
同じプロセスが作る架空の2者で、独立した人間の承認は0件。実際の委任、変更イベントと
毎時照合の長期運用、誤採用や見落としの評価は未実施。親Issueを継続する。
