# A Lean proof of two distance bounds for exact qubit codes

**Javier Capello** · Preprint v1 · 27 December 2026

[Read the paper](papers/10-quantum-distance/paper.pdf) ·
[Inspect the Lean statements](lean/copositive/docs/PAPER10.md) ·
[Compare prior work](papers/10-quantum-distance/STATUS.md#comparison-with-prior-work) ·
[Download the release](https://github.com/MajesticMug/qubit-distance-lean/releases/tag/v1.0.0)

How large can the distance of a code on $N$ qubits be when it only has
to encode a single qubit? The results apply to every exact subspace
code of dimension at least two, including degenerate and nonadditive
codes. A distance of at least $d$ means that every Pauli operator of
weight below $d$ compresses to a scalar on the code space.

| Result | Where to look |
| --- | --- |
| For $N\ge409600000$, $d/N<0.3168$. This already excludes equality in Rains's asymptotic bound. | Finite-length theorem, §§2 and 7.1–7.3 · [`tail_distance`](lean/copositive/Copositive/Paper10/TailCode.lean) |
| Along any sequence of lengths tending to infinity, $\limsup d/N\le 0.30157254215770082444752$. | Theorem 1 · [`qubit_distance`](lean/copositive/Copositive/Paper10.lean) |

The second decimal is an exact rational upper bound. The theorem gives
no explicit length threshold for that sharper bound. The number lies
inside the [interval reported by Ruiyang Chen](https://github.com/Crykkkk/math/blob/7b34b56ed27e7d1f4df9b9f696eb9d47e3d701e8/preprints/qubit/paper.pdf).
We make no claim of priority or optimality. The contribution here is
an explicit finite argument and a formal proof of both bounds,
including the analytic estimates and the limit.

## Verify the proof

Use Git, [elan](https://github.com/leanprover/elan), the usual Lean
build tools and Python 3.12. Start from the root of a checkout or
extracted source release. Allow network access for the first command
to fetch the pinned dependencies. Lean 4.33.0 and the mathlib commit
are fixed in the project files. Leave the pins unchanged.

On Windows, extract or clone the project into a short path such as
`C:\work\qubit`. In a deeply nested directory, the mathlib cache
extractor can report “The system cannot find the path specified”
even when the downloaded files are present.

```sh
cd lean/copositive
lake exe cache get
lake build --wfail
lake env lean -j 1 -DwarningAsError=true VerifyPaper10.lean
python -I scripts/replay.py
```

- The [audit](lean/copositive/VerifyPaper10.lean) prints the types
  and transitive axioms of 72 theorems, including a formulation with
  Hermitian Pauli matrices. It accepts only `propext`,
  `Classical.choice` and `Quot.sound`.
- The [replay](lean/copositive/docs/REPLAY.md) derives the import
  graph from Lean, checks that it covers all 105 library sources and
  runs `leanchecker --fresh Copositive`. Look for `PASSED` in the
  resulting `evidence/replay/<run>/result.json`. The audit file is
  a separate check outside that library count.

The historical Lake package name is `copositive-lean`. Import
`Copositive.Paper10` for the results in the namespace of that name.
The [formal hypotheses](lean/copositive/Copositive/Paper10/CodePauli.lean)
start with an isometry and scalar compression. No Python result is
assumed by Lean.

## Check the arithmetic separately

Starting again at the repository root, run the following with Python's
standard library. The first two commands bound signs on an entire
curve. The last compares all 181 signed integers in the two tables
with their Lean definitions.

```sh
cd papers/10-quantum-distance/companion
python -I -B rational_upper.py
python -I -B fourier_check.py
python -I -B print_data.py --lean
```

See the [arithmetic guide](papers/10-quantum-distance/companion/README.md)
for the expected output and [paper build instructions](papers/10-quantum-distance/STATUS.md#reproduction)
for pdfLaTeX.

## Authorship and reuse

Javier Capello directed the research and selected the result for publication. AI agents in Codex, including GPT-6.3 Astra, developed the mathematics, wrote the manuscript and verification programs, formalized the proof in Lean and checked the literature. Separate AI agents reviewed the arguments, prior work and release. These checks do not constitute human peer review.

Cite the preprint by title, author and version, and use the
[versioned repository](https://github.com/MajesticMug/qubit-distance-lean/tree/v1.0.0)
for the proof. The code is MIT licensed and the paper is CC BY 4.0.
[License details](LICENSE.md).
