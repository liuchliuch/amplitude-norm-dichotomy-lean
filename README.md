# A Dichotomy for Approximating Quantum Circuit Output Probabilities

**Chenghua Liu and Boning Meng**

[Paper (PDF)](Paper/amplitude-norm-dichotomy.pdf) ·
[LaTeX source](Paper/amplitude-norm-dichotomy.tex) ·
[Main Lean theorems](AmplitudeNorm/Paper.lean) ·
[Paper-to-Lean guide](docs/formalization.md) ·
[Verification records](verification/README.md)

This repository contains the paper and a Lean 4 formalization of its main
results. We prove that the same dichotomy governs exact computation of
transition amplitudes and multiplicative approximation of quantum circuit
output probabilities.

Fix a finite library of unitary qubit gates with algebraic entries. Gates
may act on any ordered tuple of distinct wires of the appropriate size.
For a computational-basis input, a classical algorithm can compute every
transition amplitude and every output marginal exactly in polynomial time
if any of the following conditions holds.

1. Every gate is monomial.
2. Every gate preserves product states.
3. A common diagonal single-qubit change of basis makes every gate Clifford up to phase.

For every other library and every fixed $0<\varepsilon<1$, approximating
either a specified output probability or the magnitude of its amplitude
within a factor of $2^{m^{1-\varepsilon}}$ on circuits with $m\geq 1$ gates
is **#P-hard** under deterministic polynomial-time Turing reductions.
The reduction queries only positive probabilities, so the estimator may
return any answer at zero. Hardness also holds for every fixed factor $K>1$.

## Find the main statements

```lean
import AmplitudeNorm

#check AmplitudeNorm.Paper.outputProbabilityDichotomy
#check AmplitudeNorm.Paper.unaryFilterCriterion
#check AmplitudeNorm.Paper.amplitudeMagnitudeDichotomy
#check AmplitudeNorm.Paper.growingFactorOracles
```

The first three declarations correspond to Theorem 1.2, Theorem 1.3 and
Corollary 1.4, respectively. The fourth proves the existence of admissible
oracles for the growing-factor versions of both problems (Definition 2.1).
The [guide](docs/formalization.md) explains the encodings, the oracle
model and where the formal proof differs from the paper. The formalization
does not cover the sampling and application results in Appendix A.

## Build and check

To check a fresh download before rebuilding anything, run this command
from the repository root. It compares the sources, the paper PDF and
the vendored files with the recorded hashes. It requires only Python
3.10 or later and runs offline.

```sh
python3 scripts/check_snapshot.py
```

To build and audit the proofs, also install Git and
[elan](https://github.com/leanprover/elan). The project pins Lean 4.34.1
and the mathlib revision. The first build needs network access and several
gigabytes of disk space.

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The verifier checks the [CountingCore snapshot](Vendor/CountingCore/README.md),
builds the library and the two comparison modules, and checks the transitive
axiom dependencies of the public theorems and lemmas. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`. Build diagnostics
and detailed reports stay under `.lake/`. See the
[verification records](verification/README.md).

The eight [Comparator statements](comparator/Challenge.lean) each have one
deliberate `sorry`. The production library never imports that file.
Both the library and the [proof bindings](comparator/Solution.lean) are
free of admissions. The [independent check](comparator/README.md)
compares the statements with their proved counterparts and replays their
proofs with both Lean and nanoda.

## Rebuild the paper

Use a TeX distribution with pdfLaTeX, latexmk, Latin Modern, TikZ and
the LaTeX extra packages. No separate bibliography or graphics are required.

```sh
bash scripts/build_paper.sh
```

## Citation and licensing

Please cite **Chenghua Liu and Boning Meng, “A Dichotomy for Approximating
Quantum Circuit Output Probabilities” (2026)**. When using the Lean code,
also identify the revision. See [CITATION.cff](CITATION.cff).

The project's original software is licensed under
[Apache-2.0](LICENSE). **The paper, including its TeX source and PDF, is
excluded from the software license.** [LICENSING.md](LICENSING.md) records
the scope and the status of the included dependency.
