# Lean Native で証明した判定関数を実行する

[English](README.md) · [Factory](../../README.ja.md) · [設定例](lean-native.json)

Lean で実装するアプリでは、証明した判定関数をそのまま使えます。最初の適用先は、予算の予約や精算を扱う [LeanRein v2](https://github.com/tjm8874/LeanRein) です。ここではデータベースや外部サービスを使わず、利用量の上限を判定する小さな例で手順を確認します。

## 上限の前後で結果を比べる

Python 3.12 以降と elan を用意し、Factory のルートで実行します。ビルド、モジュールの読み込み、試験の各段階でコードが動きます。一時ディレクトリを使っても、実行権限は制限されません。**内容を確認済みのプロジェクトと依存コードだけを使い、試験用の入力と実行環境に認証情報を含めないでください。**

```sh
elan toolchain install leanprover/lean4:v4.36.0
out="$(mktemp -d)/checked"
python3 -B scripts/check_lean_native.py --project examples/lean-native --out "$out"
"$out/bin/quota" 7 3 10
"$out/bin/quota" 7 4 10
cat "$out/receipt.json"
```

引数は使用済みの量、今回の申請量、上限の順です。7に3を足すと上限の10に収まるので `allow`、7に4を足すと上限を超えるので `deny` が返ります。

[Policy.lean](Quota/Policy.lean) で判定関数 `fits` を定義し、許可条件と上限ちょうどでの動作を証明しています。[Main.lean](Main.lean) は引数を読み取り、`dispatch` を通じて `fits` を呼びます。

## 検証記録から証明と実行結果を読み取る

| `receipt.json` の項目 | 確認できること |
| --- | --- |
| `inputs`、`dependencies`、`checker` | ビルドに使ったソース、依存コード、検査ツールの SHA-256。作業中の Lake キャッシュは引き継ぎません。 |
| `audit.module_counts` | ビルドしたアプリのモジュールごとに、公理を調べた宣言の数。非公開の宣言や `partial def` の実装も含みます。許可する公理は `propext`、`Classical.choice`、`Quot.sound` の3つです。 |
| `audit.rules[].theorems` | 判定関数が現れる定理の命題と、証明が依存する公理。命題が要求を正しく表しているかを確認してください。 |
| `audit.rules[].ir_path` | 呼び出し元が判定関数を直接参照し、コンパイラが証明を取り除いた後も、中間表現（IR）に `main` からの呼び出し経路が残っていること。 |
| `probes`、`binary` | 実行ファイルに渡した入力、終了コード、標準出力、標準エラー。出力は改行を含めて UTF-8 のバイト単位で照合し、試験したファイルと出力先のファイルの SHA-256 が一致することを確認します。 |

中間表現には条件分岐やコールバックも含まれます。個々の試験で実際に通った分岐は、この記録からは分かりません。命題の前提が成立するか、入力変換やデータベース更新、通信が正しいかは別に確認してください。コンパイラ、実行環境、外部ライブラリの正しさも証明の対象外です。

検証記録には署名がありません。信頼できる場所に保管し、配布するファイルの SHA-256 と照合してください。ビルド後にファイルを加工するとハッシュ値が変わります。

## 自分のアプリに組み込む

1. [lakefile.toml](lakefile.toml)、[lean-toolchain](lean-toolchain)、[lean-native.json](lean-native.json) を参考に、標準のディレクトリ構成で Lake プロジェクトを用意します。`schema` は 1、`target` は `[[lean_exe]]` の名前、`module` は `main` を定義するルートモジュールです。Lean ソースを生成する場合は、先に生成を済ませます。
2. `rules` に、判定関数 `rule`、直接の呼び出し元 `caller`、定理名の配列 `theorems` を完全修飾名で指定します。関数と呼び出し元には `@[noinline]` を付け、コンパイル後も名前を残します。入出力と外部ライブラリの呼び出しは判定関数の外に置きます。判定関数がアプリ内の `opaque`、`partial`、`unsafe` な実装に依存すると検査は失敗します。
3. `probes` には結果の異なる入力例を2件以上用意し、少なくとも1件は正常終了させます。各例に固有の `id`、引数の配列 `args`、改行まで含めた `stdout` を指定します。`stdin` と `stderr` の既定値は空文字、`exit` は 0 です。記載順に1件30秒を上限として実行します。通常は毎回空の作業ディレクトリを使います。データベースを開き直す試験などでは、同じ `session` を指定した例で作業ディレクトリを共有できます。
4. 既存の Gate 3 の試験スクリプトに次のコマンドを追加します。`FACTORY` は Factory のルートです。出力先は毎回新しくし、終了コードが 0 以外なら失敗として扱います。既存の検査、定理の変更検知、網羅率の判定も引き続き実行します。

```sh
python3 -B "$FACTORY/scripts/check_lean_native.py" --project native --out "$(mktemp -d)/checked"
```

## 外部ライブラリの版を固定する

確認済みのソースを `native/vendor/<名前>` に置きます。`[[require]]` と `lean-native.json` の `dependencies` には、同じ順番で `name` と `path` を指定します。`dependencies` の各項目には、SQLite の C ライブラリなど検証範囲の外で信頼するものを `boundary` に、承認済みのハッシュ値を `sha256` に記入します。

```sh
python3 -B "$FACTORY/scripts/check_lean_native.py" --hash-dependency native/vendor/leansqlite
```

相対パスと各ファイルの SHA-256 の対応表をキー順に並べ、JSON にしたものをハッシュ化します。`.git`、`.lake`、`.DS_Store`、`__pycache__` は除外します。シンボリックリンクや未登録の依存先があれば検査を止めます。毎回ハッシュ値を自動更新すると変更を検出できないため、依存コードを確認した時点の値を保管してください。

ビルドが通っても経路を確認できないときは、`@[noinline]` の指定、関数の戻り値を使っているか、定理の命題に関数が現れるかを確認します。[回帰試験](../../tests/test_lean_native.py) には、判定結果を捨てて同じ条件式を手書きした例があります。出力が合っていても、コンパイルで呼び出しが消えるため検査は失敗します。
