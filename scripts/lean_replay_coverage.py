#!/usr/bin/env python3
"""Lean replay coverage gate.

Fails (exit 1) unless every Lean source module in the repo was replayed by
lean4checker. Feed it the verbose checker log (`lean4checker -v ...`), whose
"replaying <Module>" lines list what was actually re-checked.

usage: lean_replay_coverage.py <repo_root> <checker_log> [--exclude-dir DIR ...]
"""
import pathlib, re, sys

def source_modules(root, excludes):
    root = pathlib.Path(root).resolve()
    mods = set()
    for p in root.rglob("*.lean"):
        rel = p.relative_to(root)
        parts = rel.parts
        if any(part.startswith(".") for part in parts):  # .lake, .git, ...
            continue
        if parts[0] in excludes or rel.name in ("lakefile.lean",):
            continue
        mods.add(".".join(rel.with_suffix("").parts))
    return mods

def replayed_modules(log):
    txt = pathlib.Path(log).read_text(errors="replace")
    return set(re.findall(r"^replaying (\S+)", txt, re.M))

def main(argv):
    if len(argv) < 3:
        print(__doc__); return 2
    root, log = argv[1], argv[2]
    excludes = {argv[i + 1] for i, a in enumerate(argv) if a == "--exclude-dir" and i + 1 < len(argv)}
    src, rep = source_modules(root, excludes), replayed_modules(log)
    missing = sorted(src - rep)
    print(f"source modules: {len(src)}  replayed: {len(src & rep)}")
    if missing:
        print("FAIL: modules NOT replayed by lean4checker:")
        for m in missing: print("  -", m)
        return 1
    print("PASS: every source module was replayed")
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv))
