# Licensing and attribution

## Original software

Chenghua Liu and Boning Meng license this project's original software
under the [Apache License, Version 2.0](LICENSE) (SPDX identifier
`Apache-2.0`). This covers the original Lean sources in `AmplitudeNorm/`
and `AmplitudeNorm.lean`, the original comparison and verification code,
and the project's build scripts and workflow.

## Paper

The manuscript, including [its LaTeX source](Paper/amplitude-norm-dichotomy.tex)
and [the compiled PDF](Paper/amplitude-norm-dichotomy.pdf), is **excluded
from the software license**. This repository grants no separate license
for the paper. Please cite the paper by its title and authors.

## Dependencies

The [CountingCore snapshot](Vendor/CountingCore/README.md) retains the
license and attribution record supplied with those files. Its
[provenance manifest](Vendor/CountingCore/PROVENANCE.json) records the
origin and SHA-256 digest of each Lean file. This project's software
license makes no new grant for third-party materials.

Lean, mathlib, other Lake dependencies, Comparator, lean4export and
nanoda are obtained separately. Their respective licenses apply.
