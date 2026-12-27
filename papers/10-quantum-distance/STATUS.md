# A Lean proof of two distance bounds for exact qubit codes

**Preprint · Version 1 · 27 December 2026**

[Paper](paper.pdf) · [Source](source/main.tex) ·
[Finite checks](companion/README.md) ·
[Lean statements and proof guide](../../lean/copositive/docs/PAPER10.md) ·
[Theorem checks](../../lean/copositive/VerifyPaper10.lean)

Javier Capello directed the research and serves as corresponding editor.
AI agents in Codex developed the mathematics, programs, formalization and text.
Independent AI reviewers examined the mathematics and prior work.
The preprint has not undergone human peer review.

## Two bounds with different quantifiers

Let $V$ be an isometry encoding a complex space of dimension $L\ge2$
in $N$ qubits. Assume that $V^*WV$ is scalar for every Pauli word $W$
of weight less than $d$. This allows degeneracy, nonadditive codes and
a single logical qubit. There is no lower bound on the rate.

1. **Finite-length theorem.** For $N\ge409600000$ the strict inequality
   $d/N<0.3168$ holds. Read §§2 and 7 through (7.1) for a proof using
   only the ordinary transform. The [formal proof](../../lean/copositive/Copositive/Paper10/TailCode.lean)
   uses the same construction with two positive multipliers.
2. **Theorem 1.** For every sequence of such codes with lengths tending
   to infinity,

$$
\limsup_{j\to\infty}\frac{d_j}{N_j}
\le \frac{30157254215770082444752}{10^{23}}=0.30157254215770082444752.
$$

For any fixed larger fraction, the [uniform theorem](../../lean/copositive/Copositive/Paper10.lean)
gives a threshold that works for all dimensions. No explicit threshold
is given for this sharper conclusion.

## Comparison with prior work

The finite theorem alone excludes equality in
[Rains, Theorem 5.6 and (5.45)](https://arxiv.org/pdf/math/0104145#page=22).
This is the [attainability question](https://qiqc-op.com/problem/op_edcb345719181830/).
A zero upper bound on the rate would still allow dimension two.
See [Zhang and Chen, supplement Eq. (62) and the paragraph following it](https://arxiv.org/pdf/2611.35732v2#page=19).

[Chen, Theorems 1.1–1.2 and Appendix A](https://github.com/Crykkkk/math/blob/7b34b56ed27e7d1f4df9b9f696eb9d47e3d701e8/preprints/qubit/paper.pdf)
reports an asymptotic bound and sharpness for the real shadow linear
program at subexponential dimension. Our rational number lies inside
his reported interval. We make no comparison of the two exact constants
beyond that inclusion. His [companion](https://github.com/Crykkkk/math/blob/7b34b56ed27e7d1f4df9b9f696eb9d47e3d701e8/lean/README.md)
describes its partial formalization. The formal argument here includes
the analytic estimates and the limit.

Other earlier strict bounds appear in
[Gu, 13 December](https://github.com/gjf-web/Jinfu-Gu-Research/blob/e26fad8c2bdf4f846a12127ce2a31dac55006625/papers/quantum-code-distance.pdf),
[Gu, 15 December](https://github.com/gjf-web/Jinfu-Gu-Research/blob/86f722eb23ebb35ae14be1323b5692f7dc53a397/papers/quantum-code-distance-extension-20261215-8.pdf) and
[Yu and Qian](https://github.com/hmyuuu/OP/blob/8bdff4f10e22a063d820ef467ec957f3a7aea78a/problems/PC-90464/proof.md).
We make no claim of priority, optimality or a matching code construction.

## Reproduction

Start with the [Lean instructions](../../lean/copositive/docs/PAPER10.md#reproduction).
The [Python checks](companion/README.md) independently enclose the finite signs
and compare the two lists of integers in the paper and the proof. The Lean
theorem takes no Python output as a hypothesis.

To typeset the paper with TeX Live, put only the two files from
[source](source/) in one directory and run the following command there
three times to resolve cross-references.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The result is `main.pdf`. Compare the text, references and coefficient
tables with [the release PDF](paper.pdf). TeX versions and build dates
can change the file bytes.
