#!/usr/bin/env python3
"""Repository entry point for the self-contained grill-human skill."""

import runpy
import sys
from pathlib import Path

if __name__ == "__main__":
    scripts = Path(__file__).resolve().parents[1] / "skills/grill-human/scripts"
    sys.path.insert(0, str(scripts))
    runpy.run_path(str(scripts / "grill.py"), run_name="__main__")
