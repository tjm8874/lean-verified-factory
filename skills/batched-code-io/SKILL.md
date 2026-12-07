---
name: batched-code-io
description: >-
  Eliminates multi-turn serial read_file and edit_file loops by batching
  multi-file code reads and mechanical multi-file edits into single turns
  using parallel native tools or the deterministic atomic batch_io.py helper.
  Use whenever reading 2+ locations or editing 3+ hunks/files across a codebase.
---

# Batched Code I/O (One-Turn Read & Atomic Multi-File Edit)

Never chain serial `read_file` or `edit_file` calls across multiple turns. Collapse discovery, reading, and editing into minimal deterministic turns.

## 1. Decision Matrix

| Operation | Best Mechanism (Single Turn) | Why |
| :--- | :--- | :--- |
| **Read 2–6 whole files / images / PDFs** | Parallel `read_file` calls in **one turn** | Preserves full context without keyhole tunnel vision |
| **Read targeted ranges across large/many files** | `git grep -n` -> `batch_io.py slice` in **one `run_command`** | Extracts exact `L<num> \|` ranges across N files with minimal context bloat |
| **Edit 1–3 files with distinct logic or heavy escaping** | Parallel `edit_file` (`Edits` list for multi-hunk) in **one turn** | Avoids double-escaping shell/regex/template literals |
| **Mechanical edit across 4+ files (renames, API/import updates)** | `batch_io.py patch` in **one `run_command`** | All-or-nothing pre-validation (`count == 1`), preserves line endings, zero partial-write corruption |
| **Large refactor spanning 20+ files** | Delegate independent package/module slices to subagents | Prevents 500k+ parent context bloat and compaction loops |

## 2. Deterministic CLI Recipes (`batch_io.py`)

Helper location when installed as an Antigravity plugin:
`"$HOME/.gemini/config/plugins/lean-verified-factory/scripts/batch_io.py"` (or `./scripts/batch_io.py` inside the repo).

### One-Shot Line-Numbered Multi-Range Read (`slice`)
Locate symbols and dump all needed ranges with 1-based line numbers in a single command:
```bash
BATCH_IO="$HOME/.gemini/config/plugins/lean-verified-factory/scripts/batch_io.py"
python3 "$BATCH_IO" slice \
  src/engine.rs:40-75,210-245 \
  src/scheduler.rs:1-35
```

### All-or-Nothing Multi-File Exact Edit (`patch`)
Validates every hunk's match count across **all** target files in memory before touching disk. If any hunk fails, **0 files are modified** and every failing hunk is reported at once (add `--dry-run` to preview a unified diff):
```bash
BATCH_IO="$HOME/.gemini/config/plugins/lean-verified-factory/scripts/batch_io.py"
python3 "$BATCH_IO" patch <<'JSON'
[
  {
    "path": "src/a.rs",
    "replacements": [
      {"old": "use crate::OldName;\n", "new": "use crate::NewName;\n", "count": 1},
      {"old": "OldName::new(", "new": "NewName::new(", "allow_multiple": true}
    ]
  },
  {
    "path": "src/b.rs",
    "replacements": [
      {"old": "fn run(old: OldName)", "new": "fn run(new_val: NewName)", "count": 1}
    ]
  }
]
JSON
```
