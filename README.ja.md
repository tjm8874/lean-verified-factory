<p align="center">
  <img src="assets/logo.svg" width="96" height="96" alt="Lean-Verified Auto-Improvement Factory logo" />
</p>

# Lean-Verified Auto-Improvement Factory（Lean 4 形式検証付き自動ソフトウェア改善プラグイン）

**「エージェントの判断をできる限り決定論的コード（型・静的解析・テスト・Lean 4 形式証明・ABBA 統計ゲート）へ置き換え、人間がほとんど介入せずにコードベースが自律的にルールを守りながら改善し続ける仕組み」** を、任意のプロジェクトへ導入できる汎用 Antigravity プラグイン＋ツールキットとしてまとめたものです。

[English README](README.md) · [LeanSonic 実証ケーススタディ](examples/leansonic-case-study.md) · [LeanSonic vs LeanRein 手戻り・Regression 要因分析](examples/leansonic-vs-leanrein-rework-analysis.md) · [Go・Rust 往復検証の試作](examples/roundtrip/README.md)

**[ロードマップ](ROADMAP.md) · 継続的要件定義**　LeanSonic と LeanRein の論文・新知見リサーチを起点に、既存の仕様や運用記録と照合し、合意した要求を Lean 正本へ反映する計画です。[v0.19.0 の試作](examples/continuous-requirements/README.md)では、訂正した資料をたどり、どの判断を見直すべきかを報告します。正本の更新や定期実行は行いません。

[VRAM 配置の実機検証 #20](examples/vram/README.md) では、Anneal に `usize::checked_div` を追加した実験版で、LeanSonic の原版と生成版の `solve_vram_plan` を含む全10件の V2 証明が通りました。原版はソースを変更せず、有効な64ビット入力ごとに Lean 仕様どおりの正常復帰と呼び出し元メモリの保存を証明しました。拡張前の固定版では9件が通り、原版の MIR 取得が未対応です。

---

## Codex Cloud で #16〜#20 を再現する

作業ブランチ `codex/vram20-ops` の Factory ルートで、ネットワークを利用できるセットアップ時に `python3 scripts/setup_codex_cloud.py --leanrein-gitlab` を実行します。#19 が使う SQLite と libc を公式 GitLab から固定コミットで取得し、LeanRein の `go.sum` と照合します。通常の Go モジュールプロキシで両方を取得できる場合はオプションを省略できます。

キャッシュは既定のホームディレクトリ配下に置きます。タスクでは次のコマンドをオフラインで実行できます。

```sh
out=$(mktemp -d)/verification
python3 scripts/reproduce_codex_cloud.py --out "$out"
cat "$out/report.json"
```

`--suite 20` を追加すると VRAM の両版だけを検査します。固定版は原版の `solve_vram_plan` だけが `checked_div` で取得できず、厳格検査が終了コード 1 で 9/10 となることを確認します。拡張版は 10/10 と終了コード 0 が必要です。拡張版は MIR 取得と Lean の実行意味論を含む信頼基盤が変わります。[必要な環境、固定リビジョン、証跡の照合手順](repro/codex-cloud/README.md) も参照してください。

新規証明には過去のアーカイブも GitHub の認証も不要です。管理者が保存した原本を別途検査する場合は、[保全した2本のアーカイブ](repro/codex-cloud/evidence.sha256) を同じディレクトリに置き、セットアップ後に `python3 scripts/inspect_codex_archives.py ディレクトリ名` を実行します。原本のハッシュと、初回・復元後・補助実験も含む44件のレシートを検査します。

---

## 7 層アーキテクチャ（決定論的ツール優先・プロンプト最小化）

| 層 | 目的 | 本プラグインの実装 |
| :--- | :--- | :--- |
| **1. コードベースの形** | 不正状態を表現不能に・単一 Lean 4 IR からの多ターゲット SSOT 生成 | `scripts/check_ssot_codegen.py`（Lean IR → Lean/Go/Rust/SQL ゼロドリフト）・Prose-to-Code 規律 |
| **2. 静的解析** | 実行前の欠陥・秘密情報漏洩・不変コア改変ブロック・Lean 網羅率実測 | `scripts/check_hygiene.py` / `scripts/check_immutable_core.py` / `scripts/measure_lean_coverage.py`（Go/Rust/CUDA/SQL の定数・関数・判断文/ループ網羅率） |
| **3. テスト** | ディファレンシャル・ゴールデン・独立 Surprise QA | 参照実装との厳密一致・未知 3 軸コンボの定期レッドチーム監査 |
| **4. 形式手法** | 全入力に対する不変条件の機械証明（Lean 4） | `scripts/check_lean_axioms.py`（`sorry` / 未承認公理 / `native_decide` 全モジュール監査） |
| **5. ランタイム** | ノイズ排除 ABBA 統計判定 & Nsys×SASS 自動処方箋ループ | `scripts/abba_gate.py`、`scripts/cuda_next.py` (`cuda-perf-loop`) |
| **6. フィードバックループ** | 1 コマンド 5-Gate CI + Clean-Room 外部巡回 | `scripts/check_all_gates.sh` |
| **7. エージェントの判断** | 最小限のルール／スキルと、その定量的効果測定 | `rules/AGENTS.md`、`batched-code-io` (`scripts/batch_io.py`)、`scripts/eval_agent_efficiency.py` |

---

## 実証データ：LeanSonic における極めて少ない人間介入

**[LeanSonic](https://github.com/tjm8874/LeanSonic)**（`v0.1.0` → `v2.19.0`、2026-11-26 〜 2026-12-07 の **11 日間**）での実測結果：

- **11 日間で 91 リリース** を達成
- **人間介入率 `0.93%`**: エージェント推論 **`19,678 ターン`**（ツール実行 `28,617 回`）に対し、人間のチャット入力はわずか **`183 回`**（**約 107.5 ターンに 1 回**、1 リリースあたり平均 `2.0 回`）
- **不変コア保護の自律通過率 `96%`**: 直近 100 件のマージ PR のうち、公理・CI・ゴールデン改変のための `human-core-override` は **4 件（4%）** のみ
- **自律起票比率 `79%`**: 直近 100 件のクローズ済み Issue のうち **79 件** が Clean-Room 外部巡回（MIT / Apache-2.0 リポ + arXiv）と 5 Machine Gates 契約による自律改善

詳細は [examples/leansonic-case-study.md](examples/leansonic-case-study.md) を参照してください。

---

## クイックスタート

### Antigravity プラグインとして導入
本ディレクトリを `~/.gemini/config/plugins/lean-verified-factory/` に配置（またはシンボリックリンク）すると、スキル・ルールが一括で有効化されます。

### 発言から Lean と詳細設計書を作る

[`$grill-human`](skills/grill-human/SKILL.md) は「3回まで再試行したい」といった要望を受け、初回を数えるか、どの失敗なら再試行するかを具体例で尋ねます。確認した日本語の判定文を Lean に変換し、その定義から [Mermaid 付きの詳細設計書](examples/lean-design/retry/guide.md) を生成します。

```sh
python3 -B scripts/lean_design.py demo --out retry-guide
python3 -B scripts/lean_design.py check retry-guide
```

[使い方と検証範囲](examples/lean-design/README.md) には、現行の Lean から修正を始める手順と、設計書の例を選んで図の経路を確認できる HTML 版の作り方もあります。

### 原要求と Lean 宣言の対応を確かめる

[要求台帳の手順](docs/REQUIREMENT_TRACE.md)で、発言のどの部分がどの宣言や例に対応するかを記録できます。対象を削除・改名した場合や、未登録の公開宣言を追加した場合は検査が失敗します。`python3 -B examples/requirement-trace/demo.py` で架空の再試行例を試せます。

### 許可条件の変更を入力例で見る

[許可条件の比較](docs/SPEC_DELTA.md)では、`python3 scripts/lean_design.py diff v1 v2 --allow-result true --out changes` で、新たに許可・拒否される入力と Lean の証明を設計書からたどれます。前版との比較と、台帳で確認した基準との比較を分けて表示します。

### 人の意図とのずれを独立に調べる

[独立評価の手順](docs/REQUIREMENT_REVIEW.md)に沿って、Lean を読んだ担当の説明と、原文に照らした別担当の判断を別々に確定します。機械判定を開示するのは両方の署名を確認した後です。`python3 -B examples/requirement-review/demo.py` は架空の例を使います。判定結果は報告専用です。

### 証明した規則を Lean の実行ファイルから呼び出す

[Lean Native](examples/lean-native/README.ja.md) は、定理の命題に現れる判定関数を、実行ファイルの入口 `main` から呼び出せるか調べます。ビルドした実行ファイルで入力例を試し、結果とファイルの SHA-256 を記録します。最初の適用先は [LeanRein v2](https://github.com/tjm8874/LeanRein) です。

```sh
out="$(mktemp -d)/checked"
python3 -B scripts/check_lean_native.py --project examples/lean-native --out "$out"
"$out/bin/quota" 7 3 10
```

使用済みの7に申請分の3を足すと上限の10に収まり、`allow` が返ります。申請分を4にすると `deny` になります。証明の対象は判定規則です。コンパイラや入出力の正しさ、入力例にない場面での動作は別に確認します。

### Lean → Go → Lean の巡回検証

[セットアップと実行手順](docs/GO_ROUNDTRIP.md) に沿って、Lean から生成した Go を再び Lean に変換し、元の規則との等価性を証明できます。基礎演算、予約処理、LeanRein の予算・認可判定と台帳更新が対象です。`--ssot` を指定すると、LeanRein の外部送信と承認に関わる6関数も検証し、Lean、Go、SQLite の判定を1,130件照合します。Rust ツールチェーンや GPU は不要です。

### 人が監査する行数を集計する

[監査行数の集計手順](docs/AUDIT_LOC.md) では、再生成したコードと検証結果を照合し、人が監査する行、同値性を証明した行、テストで確認した SQL の行を分けます。生成コードのうち、検証が及んでいない行は人の監査対象に残ります。Gate 2 で全体とファイルごとの上限も指定できます。

### 任意のリポジトリで 5 Machine Gates を実行
```bash
LEAN_SPEC_DIR=spec \
STATIC_CMD="cargo clippy -- -D warnings" \
DIFF_TEST_CMD="cargo test --release" \
./scripts/check_all_gates.sh
```

Gate 1 でコンパイル済みの定理の型と証明項を調べるには `LEAN_ENV_SPEC_AUDIT=1` を追加します。証明項に現れない命題の仮定は失敗扱いです。例外は定理の直前の行に `-- allow-unused-hyp: 理由` と書きます。矛盾からの証明は監査記録に残ります。Lean の起動は1回で、走査時間は証明項の大きさに依存します。仮定を削っても証明が通るかは従来の変異検査で確認します。

信頼できる Lake プロジェクトで `python3 scripts/check_theorem_locks.py spec --locks theorem_locks.json --proof-deps --json` を実行すると、仕様依存、証明項からの直接参照、推移的に使う定理・公理・opaque、各依存先の影響を受けるロック定理、未参照の定理と述語を出力します。外部の定数は依存公理まで記録し、opaque の本体には入りません。証明の依存情報は既存のロックハッシュに含めません。

`lake build` が必要です。検査した宣言数・定理数と、定理がないモジュールは `python3 scripts/check_lean_spec_faithfulness.py spec --env-check --json` で確認できます。

定理ロックの生成と照合には Lean 4.36.0 が必要です。Lean の構文木から引数と命題の全体を読み取るので、命題中の `let` や既定値の `:=` も検査対象です。証明だけの変更は許容します。構文を解析できない場合は照合を中止します。旧版で途中までしか記録されなかったロックは、元の承認版で作り直し、差分を確認してください。対象は宣言に書かれた命題です。参照先の定義やセクション変数の変更は別途検査してください。

SQL の生成区間は独立した開始行と終了行で指定します。説明文、文字列、ブロックコメントにあるマーカーは集計に使いません。SQL 全体を生成する場合は `generated_globs` で対象ファイルを明示してください。

定理の前提を一つずつ取り除いて証明を試すには `LEAN_SPEC_MUTATION=1` を指定します。`THEOREM_LOCKS_FILE` に `scripts/check_theorem_locks.py spec --generate --locks theorem_locks.json` で作ったファイルを渡すと、記録済みの定理だけを調べます。ロックは承認した版で作り、候補の検査中に作り直さないでください。削除しても証明が通る前提は `SURVIVED`、対応する形式の前提がなければ `NOT_APPLICABLE` と表示します。削除後のビルド失敗だけでは、元の要求に合っているかは判断できません。

[証明の局所診断](examples/proof-diagnostics/README.md)では、`scripts/capture_build.py` の記録と `lake build` のログを照合し、失敗箇所、型、使える仮定、変更候補の範囲を JSON と Markdown にまとめます。ビルドに成功しても、#31 で確認済みの反例から境界のずれを検出できます。ソースは変更しません。

### スキル・モデル変更の効果を定量評価
```bash
python3 scripts/eval_agent_efficiency.py path/to/transcript.jsonl
```

### Lean 4 検証網羅率（定数・関数・判断文/ループ）を実測
```bash
python3 scripts/measure_lean_coverage.py . --markdown
# Gate 2 しきい値・ラチェット監視付き:
python3 scripts/measure_lean_coverage.py . --config templates/lean_coverage.toml --baseline coverage_baseline.json --ratchet
```

### ツール自身の自己テストを実行
```bash
python3 -m unittest discover -s tests -v
```

### 要件の解釈と実装を検査する

- Gate 1 の前に `SPEC_CLARIFICATION_DIR=examples/spec-clarification` を指定すると、[候補仕様の結果が分かれる入力](examples/spec-clarification/README.md)を確認できます。未回答の論点がある場合や、回答後に候補が変わった場合はビルドを止めます。
- Gate 2 では[関数の呼び出し先まで調べた結果](docs/TRUST_LEDGER.md)を確認できます。`LEAN_COVERAGE_CONFIG` と `LEAN_COVERAGE_BASELINE` を併用すると、前回からの後退を検出します。
- Gate 3 で `TRANSFER_AUDIT_RECEIPT=transfer.json` を指定すると、[Lean と Go の実行結果](docs/TRANSFER_AUDIT.md)を比較し、片方の実装に加えた変更を検出できるか両側で検査します。
