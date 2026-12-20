# Verification records

The records describe the included source snapshot. To compare a fresh
download with [summary.json](summary.json) using Python alone, run the
following from the repository root before editing or rebuilding the PDF.

```sh
python3 scripts/check_snapshot.py
```

This checks the source inventory, the distributed PDF and the 290 vendored
Lean source hashes. The inventory excludes the summary itself and generated
files. The check detects differences from the accompanying record. Keep
the archive checksum separately if you need to identify a specific download.

## Reproduce the checks

```sh
lake exe cache get
python3 scripts/verify.py --report .lake/release-audit/local.json
```

The audit rebuilds the public library and the comparison modules, walks
the production import closure, and checks transitive axioms for every
public named theorem and lemma in its inventory. It checks the proof
bindings separately. The standard Lean axioms are listed in the summary.
The only deliberate admissions occur in the independent statement file
[Challenge.lean](../comparator/Challenge.lean).

[comparator.json](comparator.json) records the separate statement and
kernel comparison, including the pinned tools and platform. Follow
[the Comparator instructions](../comparator/README.md) to rerun it.

For an additional Lean kernel replay from an empty environment, run
`lake env leanchecker --fresh AmplitudeNorm` after the build. This includes
the imported declarations and may take several minutes.

Existing external package caches may be used with the pinned revisions.
The audit covers this project's sources and the bundled dependency.
Building Lean and mathlib from source, reviewing the paper's mathematical
model and reproducing the results of Appendix A are separate tasks.
