"""Fetch the Mathlib cache for just the imports of this Lean project."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
pattern = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib(?:\.[\w']+)+)\b",
    re.MULTILINE,
)
modules = sorted({
    name for file in root.glob("*.lean")
    for name in pattern.findall(file.read_text(encoding="utf-8"))
})
if not modules:
    sys.exit("No Mathlib imports found.")
print(f"Preparing {len(modules)} direct Mathlib imports and their dependencies.", flush=True)
subprocess.run(["lake", "exe", "cache", "get", *modules], cwd=root, check=True)
