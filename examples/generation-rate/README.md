# Lean正本との連携率を再計測する (#52)

指標は「対象領域に含まれる判定のうち、Leanからの生成または生成された規則との機械的な対応が確認されたものの割合」。
[初回集計](summary.md) と [固定コミット、入力ハッシュ、分子・分母](inventory.json) を同時に検証する。
この初回には達成目標もリポジトリ横断の総合点も設けない。

Python 3.12と、指定したコミットを含むローカルのGit履歴を使う。Factoryのルートから実行する。

```sh
python3 scripts/generation_rate.py --leanrein ../LeanRein --leansonic ../LeanSonic --factory .
```

通常は各コミットを git show で読み、JSONとMarkdownの両方が一致しない限り失敗する。
新規出力には --out と存在しないディレクトリを渡す。
各リポジトリを台帳のコミットで展開した別の作業ツリーで --check-worktree を加えると、
例えば LeanRein の internal/policy/machines_gen.go の末尾に1行追加しただけでも失敗する。
入力台帳および明示した代表生成物の検査で、すべての生成器の再実行は各製品のCIが担う。

- LeanRein と LeanSonic は既存の critical_domain.decisions の lean_guarded / total。
  分岐とループが単位。定理への言及だけでは加点しない。LeanSonic の設定項目を重ねて数えない。
  行数の参考値は同じ領域の関数単位の ssot_wired_loc_pct。
  関数内の一つのガードだけが連携していても関数全体の行が入るため、個別の判定より高くなり得る。
- Factory は guards.toml の一意な変異検査項目を実際の対象箇所と照合する。
  登録3項目のいずれにも Lean 生成の証跡がないため、加点は0。参考の行数は対象3ファイル全体で、
  この台帳から生成済みと認定した行も0。Factory全体の形式検証率を意味しない。
  新たに認定する際は生成物の検証器と対応づけて再集計する。

登録検査とプログラム上の分岐には粒度の差がある。Issueの縮小条件を適用し、定義だけを共通にして
リポジトリ別に併記する。時系列比較では母集団と計測器の変更も先に確認する。
