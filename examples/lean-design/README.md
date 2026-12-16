# 発言から作る詳細設計書

「通信が失敗したら3回までやり直したい」。初回の送信に失敗し、すでに2回やり直した時点で、もう一度送ってよいでしょうか。

この[架空の会話](../../skills/grill-human/assets/retry.json)では、初回を回数に含めず、一時的な失敗なら3回まで再試行すると決めました。[詳細設計書](retry/guide.md)の「条件と結果」を見ると、一時的な失敗で再試行が2回なら続行、3回なら停止と分かります。一時的な失敗に該当しないときは、回数に関係なく停止します。

この例では判定が2つあり、結果に至る経路は3本です。停止する2通りの条件を別々の行に載せ、どちらが抜けても検査で検出します。早見表の各行だけで結論が分かり、判断の順序も知りたいときはその下の図をたどれます。

```mermaid
flowchart TD
  A["人の要望"] --> B["Grill Human が境界と例外を質問する"]
  B --> C["人が判定文と具体例を確認する"]
  C -->|訂正| B
  C -->|合意| D["Lean の定義"]
  D --> E["全体図と判定別の詳細設計書"]
  E --> F["判定文を読み戻した式"]
  D --> G["Lean がすべての入力で一致を証明する"]
  F --> G
  E -->|変更依頼| B
```

## 手元で試す

Factory のルートから実行します。必要なのは Python 3.12 以上と elan で使える Lean 4.36.0 です。既存のファイルを守るため、生成先には新しい名前を指定します。

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 -B scripts/lean_design.py demo --out retry-guide
python3 -B scripts/lean_design.py check retry-guide
```

| ファイル | 読みどころ |
| --- | --- |
| [guide.md](retry/guide.md) | 全体図、条件と結果の早見表、個別の判定図、直訳できる判定文、境界の例 |
| [Design.lean](retry/Design.lean) | 判定の正本。ここでは `FactoryRules.canRetry` |
| [glossary.json](retry/glossary.json) | 短い名前、単位、入力の意味、結果の読み方、照合する期待値 |
| [Equivalence.lean](retry/Equivalence.lean) | 判定文から復元した式と正本が一致することの証明 |
| [trace.json](retry/trace.json) | 要求 ID、宣言名、行番号、判定数、経路数、最大判定回数、検査件数、証明の依存公理と各ファイルの識別値 |

`check` は、信頼できる正本と用語辞書を使い、一式を再生成して照合します。配布物の出所や本人の合意は署名していません。第三者の Lean ファイルを渡すとコードが実行されるため、事前に内容を確認してください。

## 実際の発言を扱う

[`$grill-human`](../../skills/grill-human/SKILL.md) に、普段の言葉で依頼します。

> `$grill-human` 送料は5千円ぐらいから無料にしたい。離島は例外。条件を確認してから、Lean と図入りの設計書にしてください。

AI が、金額に送料や値引きを含めるか、5,000円ちょうどならどうするか、離島の例外が優先されるかを確認します。すでに伝えた条件を聞き直す必要はありません。判定文と、どちらの答えにもなる例を確認してから `build` に進みます。未回答、未登録の語彙、単位違い、期待値との矛盾がある草案は通りません。

聞き取りの原文、質問、回答は作業用の草案に残ります。`review` はこの内容を表示します。生成した設計書に載る用語と例は、人が共有範囲を判断します。[文法とコマンドの詳細](../../skills/grill-human/references/FORMAT.md)を参照してください。

### 人の依頼で修正する

`revise` で現行の Lean から判定文を取り出し、変更後の草案を `review --against` で比較します。たとえば「離島以外で5,000円以上なら無料」を「離島以外で5,000円を超えたら無料」に変えると、次の差が出ます。

| 商品合計 | 配送先 | 変更前 | 変更後 |
| ---: | --- | --- | --- |
| 4,999円 | 離島以外 | 有料 | 有料 |
| 5,000円 | 離島以外 | 無料 | 有料 |
| 5,001円 | 離島以外 | 無料 | 無料 |
| 5,000円 | 離島 | 有料 | 有料 |

比較の対象は新旧に登録した例です。例の結果が同じでも、両版がすべての入力で一致するとは限りません。変更後は新しく確認した版の識別値を使います。

### Lean の修正を設計書に反映する

```sh
python3 -B scripts/lean_design.py guide retry-guide/Design.lean \
  --glossary retry-guide/glossary.json --out rebuilt-guide
```

早見表のない旧版を使う場合も、上の手順で新しいディレクトリに再生成してから `check` や `revise` を実行します。旧版のファイルはそのまま残せます。

Lean が型を確定した式を読み取ります。用語辞書から判定条件を補うことはありません。変更した式が以前の期待例に合わなければ、確認が必要な入力を示して停止します。生成された図や文章に直接加えた修正は再生成すると失われます。

## 既存の LeanRein で試す

[LoopGuards.lean](https://github.com/tjm8874/LeanRein/blob/8aeb0214366919c35316c56360e1371b1e602084/spec/LeanRein/LoopGuards.lean) の専用読取機能があります。`LEANREIN` は信頼できる LeanRein リポジトリのパスです。

```sh
git -C "$LEANREIN" show 8aeb0214366919c35316c56360e1371b1e602084:spec/LeanRein/LoopGuards.lean > LoopGuards.lean
python3 -B scripts/lean_design.py guide LoopGuards.lean --loopguards --out loop-guide
python3 -B scripts/lean_design.py check loop-guide
```

この版は全23宣言のうち、判定4件、定数2件、残量の定義2件、定理9件を掲載します。対象外の実行モデル6件は末尾に列挙します。4関数について判定文との一致を証明し、合計2,500件を実行して照合します。表の17例は Lean が計算した結果です。Go や Rust の実装との対応は[巡回検証](../../docs/GO_ROUNDTRIP.md)で別に調べます。

## HTML で判定の経路をたどる

Markdown と Mermaid のまま読めます。動作例を選んで経路を強調する HTML 版を作る場合だけ、Node.js と Chromium を使います。以下は Node.js 22 での手順です。

```sh
TOOLS=$(mktemp -d)
npm install --prefix "$TOOLS" --no-save --ignore-scripts \
  marked@17.0.5 mermaid@11.15.0 playwright@1.62.1
"$TOOLS/node_modules/.bin/playwright" install chromium
NODE_PATH="$TOOLS/node_modules" MERMAID_JS="$TOOLS/node_modules/mermaid/dist/mermaid.min.js" \
  node skills/grill-human/scripts/preview.mjs retry-guide
```

`guide.html` には図と表示用コードが入っており、閲覧時にネット接続は不要です。生成時に幅390pxと1,280pxで、早見表の各欄が Markdown と一致すること、横にスクロールせずに読めること、動作例を選ぶと図と判定文の該当箇所が光ることを確認します。`check` が照合するのは元の5ファイルです。任意の表示用 HTML は含みません。

## 証明の範囲

標準の入力は、`FactoryRules` 直下に置く自然数と真偽値の判定関数です。結果は真偽値か、登録した自然数コードのいずれかです。定理は、対応する判定文を決められた文法で解析した式と Lean 関数の結果が、どの入力でも同じことを示します。

Python は生成した早見表を読み戻し、[判定文の全経路が1行ずつ載っているかを検査します](../../skills/grill-human/references/FORMAT.md#早見表の検査)。

人の意図を正しく聞き取ったか、失敗の分類や金額の計算が正しいか、運用中のソフトウェアがその判断に従ったかは、この定理の範囲外です。未対応の構文を推測で説明することもありません。
