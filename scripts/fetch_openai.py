#!/usr/bin/env python3
"""Fetch the part of OpenAI's Lean library that this proof imports.

Downloads the modules listed in scripts/openai_modules.txt (the OpenAI modules imported, directly or
indirectly, by this repository: 1,270 files) from github.com/openai/math at a pinned commit
into ./oai_lean/. Run from the repository root:  python3 scripts/fetch_openai.py
"""
import concurrent.futures as cf
import os
import sys
import urllib.request

COMMIT = "0a7d702ba75db81ba09de7600adeefcd637588c1"
BASE = f"https://raw.githubusercontent.com/openai/math/{COMMIT}/lean/"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "oai_lean")


def fetch(module: str) -> str:
    rel = module.replace(".", "/") + ".lean"
    dest = os.path.join(OUT, rel)
    if os.path.exists(dest) and os.path.getsize(dest) > 0:
        return module
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    last = None
    for _ in range(4):
        try:
            with urllib.request.urlopen(BASE + rel, timeout=90) as r:
                data = r.read()
            with open(dest, "wb") as f:
                f.write(data)
            return module
        except Exception as e:  # retry on network errors
            last = e
    raise RuntimeError(f"failed to fetch {module}: {last}")


def main() -> None:
    with open(os.path.join(ROOT, "scripts", "openai_modules.txt")) as f:
        modules = [line.strip() for line in f if line.strip()]
    with cf.ThreadPoolExecutor(16) as ex:
        done = sum(1 for _ in ex.map(fetch, modules))
    print(f"fetched {done} modules of openai/math@{COMMIT[:12]} into {OUT}")


if __name__ == "__main__":
    sys.exit(main())
