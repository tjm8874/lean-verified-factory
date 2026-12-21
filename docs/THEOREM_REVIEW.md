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
