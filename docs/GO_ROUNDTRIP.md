# Lean → Go → Lean の巡回検証

Lean で書いた規則から Go を生成し、Go2Lean で再び Lean に変換します。元の規則と変換後の関数がどの入力でも一致することを Lean で証明し、定理を `con-ron --verified` で再検査します。Go の実行結果も、同じ規則から作った期待値と比較します。

初回は「準備」と「実行」を順に進めてください。LeanRein が手元になくても、基礎演算と予約処理を試せます。

## 準備

Factory のルートで実行します。Python 3.12 以上、Git、Go 1.24 以上、elan が必要です。LeanRein の検証には64ビットの Go 1.27.5 を使います。`--ssot` には `/bin/sh` も必要です。Rust、Anneal、CUDA は不要です。

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 -B scripts/setup_go_roundtrip.py
```

セットアップは [go.sum](../repro/go-roundtrip/go.sum) で Go2Lean v0.5.0 を照合し、CLI と Lean ライブラリを同じモジュールからビルドします。保存先は `~/.cache/lean-verified-factory/go2lean-0.5.0-lean-4.36.0` です。既存の SDK はハッシュを確認して再利用します。新しく作り直す場合は、セットアップと検証の両方で `--sdk 新しいディレクトリ` を指定してください。

## 実行

```sh
work=$(mktemp -d)
python3 -B scripts/check_go_roundtrip.py --out "$work/core"
cat "$work/core/report.json"
```

出力先には毎回新しい名前を指定してください。すべての検査が通ると、終了コードが 0 になり、最後に `report.json` とその SHA-256 が表示されます。基礎演算と予約処理だけなら、定理16件、実行比較1,361件、変異5件です。再試行4ステップは実行比較の件数に含めません。

## LeanRein の実装と照合する

ローカルにある信頼できる [LeanRein](https://github.com/tjm8874/LeanRein) のパスを `LR` に設定します。以下の例では Factory と同じ親ディレクトリに置いています。初めて使うリビジョンは、依存モジュールを取得できる環境で準備してください。

```sh
LR=../LeanRein
work=$(mktemp -d)

# #19 の固定版。Go 側の成果物25点を照合する
python3 -B scripts/setup_go_roundtrip.py --repo "$LR"
python3 -B scripts/check_go_roundtrip.py --repo "$LR" --reference --out "$work/pinned"

# 手元の HEAD。各コマンドの開始時点でコミットを確定する
python3 -B scripts/setup_go_roundtrip.py --repo "$LR" --revision HEAD
python3 -B scripts/check_go_roundtrip.py --repo "$LR" --revision HEAD --out "$work/current"
```

既定の LeanRein は `a2acdd40e7bee72412fe85c5d8f766e9b88030f2` です。`--revision` には40桁のコミットも指定できます。検証は `git archive` で取り出した複製上で行います。元の作業ツリーを切り替えず、未コミットの変更は読み込みません。複製内で Go コードを実行するため、検証対象のコミットは事前に確認してください。

`--reference` を指定すると、[固定値](../repro/go-roundtrip/expected.json) と #17 の6点、#18 の8点、#19 の11点を照合します。固定値は [892056d の検証記録](https://github.com/tjm8874/lean-verified-factory/blob/892056dd3ef47b77b975715001283d3b92c64532/repro/codex-cloud/expected.json) から Go 側だけを抜き出しました。これ以外のリビジョンでは、抽出したモデルをそのコミットの `spec/LeanRein/Gen/Policy.lean` と名前空間を揃えて比較し、生成版と実装版を再度証明します。この照合は固定版でも行います。

## LeanRein の生成器から検証する

LeanRein のリポジトリにある `LeanRein.SSOTIr` は、Go の判定関数と SQLite のトリガーに共通する規則を定義しています。`--ssot` を使うと、この規則から Go と SQL を生成し直し、Go2Lean が抽出した6関数と元の規則との等価性を証明します。

LeanRein の [#162](https://github.com/tjm8874/LeanRein/issues/162) と [#167](https://github.com/tjm8874/LeanRein/issues/167) を含むコミットを指定します。次の例は動作を確認した版です。手元の最新版で試す場合は `rev=$(git -C "$LR" rev-parse HEAD)` でコミットを確定してください。#19 の固定版にはこの機能がないため、`--reference` は別に実行します。

```sh
LR=../LeanRein
rev=aad4ef8efa8fdefcbe10439f533e756b96ac30c1
work=$(mktemp -d)
python3 -B scripts/setup_go_roundtrip.py --repo "$LR" --revision "$rev"
python3 -B scripts/check_go_roundtrip.py --repo "$LR" --revision "$rev" --ssot --out "$work/full"
```

1. `lean --src-deps` で `SSOTIr`、`Emit`、`OracleCli` から読み込む LeanRein のソースをたどり、依存先から順にコンパイルします。必要なファイルがない場合や、読み込みが循環する場合は検証を中止します。
2. LeanRein の生成器を2回実行します。`machines_gen.go`、`constants_gen.go`、`db/schema.sql` 末尾の生成部分が、2回とも指定コミットとバイト単位で一致することを確認します。
3. 生成した Go を複製先に置き、抽出したモデルを LeanRein に保存されたモデルと照合します。[6つの定理](../examples/leanrein/ssot/Bridge.lean) は Go の任意のバイト列と各引数の型の全域を対象とします。対話承認ではリスクの値と証明データの長さを `Int64` のまま扱い、しきい値の比較も検証します。
4. LeanRein の Store テスト5件を実行します。外部送信の接続・準備・更新は336、108、52件、承認の権限・対話・委任は90、384、160件です。Lean の判定、Go の実行結果、SQLite の受理・拒否を比較します。承認の権限と委任は INSERT と UPDATE、対話承認は INSERT を照合します。
5. Go の6関数を一つずつ変更し、対象の証明と Go・SQLite の実行比較がともに失敗することを確認します。続いて承認の UPDATE トリガーだけを無効にし、実行比較で検出します。変更を戻した後、再抽出、証明、実行比較をやり直します。

`ssot/baseline/` と `ssot/restored/` に Lean が受け取った入力と回答が残ります。入力行を並べ替えた SHA-256 で、件数が同じまま入力が入れ替わる変更も検出します。LeanRein 側で対象範囲を広げる際は、差分と両方の判定の有無を確認してから [入力の固定値](../scripts/go_ssot.py) を更新してください。

## 合格条件と証明範囲

| 対象 | Lean で証明する内容 | 実行比較 | 意図した変更の検出 |
| --- | --- | --- | --- |
| [基礎演算](../examples/roundtrip/Bridge.lean) | UInt32 の加算、収容判定、残量の等価性と2つの契約 | 81組。上限付近と加算の折り返しを含む | 等号を除いた比較を証明と実行の両方で検出 |
| [予約処理](../examples/reservation/Bridge.lean) | 3関数とその合成の等価性、[7つの不変条件](../examples/reservation/Model.lean) | 1,280組と、直前の出力を使う再試行4ステップ | 等号、認可、引き落とし、終了状態の4件を証明と実行の両方で検出 |
| [LeanRein](../examples/leanrein/Bridge.lean) | 予算・認可の生成版と実装版の等価性、非負入力での予算条件 | 予算1,331件、認可128件、メモリ上の SQLite での [Store テスト](../examples/leanrein/store_test.go.in) | 等号の変更は証明で、台帳の判定を飛ばす変更は Store テストで検出。復元後も再検査 |
| [LeanRein の生成規則](../examples/leanrein/ssot/Bridge.lean) | 外部送信3関数、承認3関数の等価性 | Lean・Go・SQLite で1,130件 | Go の6件は証明と実行、SQL の1件は実行で検出。復元後も再検査 |

基礎演算と予約処理に `--repo` で LeanRein の検証を加えると、定理21件、実行比較2,820件、変異7件です。`--ssot` も指定すると定理27件、実行比較3,950件、変異14件になります。再試行4ステップと追加の Store テストは別に報告します。

証明の対象は、抽出した関数と指定した Lean モデルです。Go2Lean の変換、Lean のエクスポート、コンパイラと実行環境を信頼します。Go バイナリ全体、SQLite、並行処理、配送処理の正しさは保証しません。コンパイル失敗や時間切れを変異検出に数えません。

## 結果を読み、再実行する

- `report.json` の `totals` で全体の件数を、各段階の `axioms` と `con_ron_verified_declarations` で定理別の公理と再検査の結果を確認します。後者には定理の依存先も含まれ、段階間で重複します。
- `roundtrip/` と `reservation/` の `vectors.txt` は Lean の入力と期待値、`native.txt` は Go の出力です。変異ごとの `witness` は入力、期待値、実測値の順です。各段階の `proof.ndjson` は再検査した定理のエクスポートです。
- 共通の生成器は Rust ソースも出力します。[Rust 側](https://github.com/tjm8874/lean-verified-factory/issues/22) の `shared.sha256` を `--shared ファイル名` で指定すると、規則、生成器、生成コード、入力と期待値の計12点を照合できます。
- [CUDA 側](https://github.com/tjm8874/lean-verified-factory/issues/23) の `expected.sha256` は `--cuda-expected ファイル名` で指定します。基礎演算と予約処理の `vectors.txt`、再試行4ステップの `retry.txt` の3点を照合します。どちらの照合表も毎回出力されます。サーバーで使った入力と期待値を照合しても、Mac 側の `rust_mir` と `cuda` は `not_run` のままです。
- モジュール不足なら、同じ `--repo` と `--revision` で準備をやり直します。既にツールチェーンとモジュールがある場合は、準備時に `--offline` を追加できます。検証時は Go の自動取得を無効にします。OS の通信制限は別途設定してください。
- SDK を自前で管理する場合は、Go2Lean v0.5.0 の CLI を PATH に置き、`--go-lib` に `Go2Lean.olean` の親ディレクトリを指定します。この場合、SDK の `ready.json` は使いません。

照合表は検証を始める前に読み込みます。[リリース](https://github.com/tjm8874/lean-verified-factory/releases) から入手した `shared.sha256` と `expected.sha256` を使う場合は、出力先とは別のディレクトリに保存してください。

```sh
python3 -B scripts/check_go_roundtrip.py --repo "$LR" --revision "$rev" --ssot \
  --shared shared.sha256 --cuda-expected expected.sha256 --out "$(mktemp -d)/compared"
```

出力には LeanRein のソースやログが含まれます。[Issue](https://github.com/tjm8874/lean-verified-factory/issues) には対象コミット、ツールの版、失敗箇所、個人パスなどを除いた最小限の再現手順を添えてください。
