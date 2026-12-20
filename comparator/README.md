# Independent statement comparison

[Challenge.lean](Challenge.lean) states the results using the circuit model,
number-field encoding, complexity definitions and real powers. It imports
neither the public entry point nor the proof modules that establish the
results. Each statement has one deliberate `sorry`, following the
[Comparator convention](https://github.com/leanprover/comparator).
[Solution.lean](Solution.lean) proves the statements under the same names
in a separate Lean environment. The production entry point imports
neither file.

Review [the target list](config.json) and [the mathematical
definitions](../docs/formalization.md) before running the check. The
targets cover exact probabilities and marginals, the unary filter
criterion, fixed-factor magnitude and probability hardness, growing-factor
hardness and the existence of admissible oracles. The growing-factor target
expands the gate count, approximation interval, cost bound and positivity
of the transcript. Its power parameter covers magnitudes at 1 and
probabilities at 2.

## Run the check

Build the [main project](../README.md#build-and-check) first. The optional
bootstrap needs Python 3.12 or later, Git, elan, a C compiler, Rust with
Cargo and network access. It downloads the pinned source archives below,
checks their SHA-256 digests and builds them under `.lake/comparator-tools/`.

On Linux with [Landrun](https://github.com/Zouuup/landrun) installed
and on `PATH`, run

```sh
python3 comparator/check.py --bootstrap
```

On macOS, the explicit development mode runs the tools **without a
sandbox**. Use it only with trusted code.

```sh
python3 comparator/check.py --bootstrap --development
```

Omit `--bootstrap` on later runs. Use `--tools-dir DIR` for an existing
tool directory. The script also accepts `COMPARATOR_BIN`,
`COMPARATOR_LEAN4EXPORT`, `COMPARATOR_NANODA` and `COMPARATOR_LANDRUN`
when using a separate installation.

## Revisions and scope

| Tool | Pinned revision |
| --- | --- |
| Comparator | [d03acab154d269c06e60e4de7e4cc85deebff94b](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b) |
| lean4export | [076e8e57707e813375e8f9da8bf989799ace9680](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) |
| nanoda | [8de7e0c4ed3052745a7f8725164efd9e76d84c56](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) |

The two Lean tools select Lean 4.34.0 upstream. The bootstrap builds
their Lean sources with the project's patch version, 4.34.1, and links
Comparator to the pinned local exporter. The [local verification
record](../verification/comparator.json) describes the actual run, including
the macOS development adapter. The ordinary CI job compiles the comparison
modules and audits the solution axioms. Kernel replay is a separate check.

A successful comparison establishes agreement of elaborated statements
and validates the exported proofs using the configured kernels. Assessing
whether the shared definitions express the intended mathematics still
requires reading them. See [Lean's validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
