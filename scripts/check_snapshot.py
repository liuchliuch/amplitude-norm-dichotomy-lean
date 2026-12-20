#!/usr/bin/env python3
"""Check the downloaded release against its source inventory without Lean."""

from __future__ import annotations

import hashlib
import json
import sys

from verify import GENERATED_SUFFIXES, PAPER, ROOT, SUMMARY, release_paths, verify_vendor


def main() -> None:
    report = json.loads((ROOT / SUMMARY).read_text(encoding="utf-8"))
    recorded = report["release_source_sha256"]
    sources = {
        path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in release_paths()
        if path.relative_to(ROOT) != SUMMARY
        and not path.name.endswith(tuple(GENERATED_SUFFIXES))
    }
    changes = sorted(p for p in recorded.keys() | sources.keys()
                     if recorded.get(p) != sources.get(p))
    digest = hashlib.sha256(
        "".join(f"{path}\t{value}\n" for path, value in sources.items()).encode()
    ).hexdigest()
    if digest != report["source_inventory_sha256"] or changes:
        raise ValueError("Source inventory differs: " + ", ".join(changes[:12]))
    if hashlib.sha256((ROOT / PAPER).read_bytes()).hexdigest() != report["paper_pdf_sha256"]:
        raise ValueError("The PDF differs from the distributed PDF")
    verify_vendor()
    print(f"Snapshot matches {len(sources)} source files and the paper PDF.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, RuntimeError, ValueError) as error:
        sys.exit(f"Snapshot check failed: {error}")
