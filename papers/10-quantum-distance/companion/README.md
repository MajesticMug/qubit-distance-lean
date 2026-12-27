# Two checks of the finite signs in Paper 10

Both programs use the Python 3.12 standard library. Run from this directory.
No network, optimizer or numerical data files are required.

```sh
python -I -B rational_upper.py
python -I -B fourier_check.py
python -I -B print_data.py --lean
python -I -B -O rational_upper.py
python -I -B -O fourier_check.py
python -I -B -O print_data.py --lean
```

Each command must finish with exit code zero. The second set runs with
Python assertions disabled. Both sets should give the same results.

## What the checks establish

* [rational_upper.py](rational_upper.py) encloses the inequalities of
  Lemma 7 on 64 closed cosine intervals with order-30 Taylor models. Look
  for `PASS 1884828388485630152797/6250000000000000000000 cells 64 order 30`.
  That fraction is the reduced form of the stated bound. The separate
  `PASS adverse sign` reports a **positive** endpoint slope when the target
  is decreased by $2\cdot 10^{-23}$ and the polynomial is renormalized.
  This invalidates that nearby choice of parameters. It gives no lower
  bound on distances or on other choices of deformation.
* [fourier_check.py](fourier_check.py) encloses the whole unit circle
  with one degree-150 Laurent model at scale $2^{180}$. Look for
  `PASS Fourier` and the same reduced fraction. The [error analysis](fourier.md)
  explains its reciprocal check and endpoint values. It reads the two
  integer lists from the first program, recomputes the normalization and
  uses its own arithmetic and sign tests.
* [print_data.py](print_data.py) checks that the tables in
  [data.tex](../source/data.tex) are exactly the 53 contour weights and
  128 derivative coefficients from the first program, in order. With
  `--lean` it also compares both arrays in
  [CertificateData.lean](../../../lean/copositive/Copositive/Paper10/CertificateData.lean).
  Omit `--lean` for a standalone copy of just the paper. To regenerate the
  typeset tables, use `python -I -B print_data.py --write`.

For mathematical use of the signs see [the paper](../paper.pdf), Sections
5 and 6 and Appendix A. Neither numerical program proves the distance
theorem on its own. The [Lean proof](../../../lean/copositive/docs/PAPER10.md)
uses its own verified arithmetic, with no call to Python or assumption
that a transcript is correct.
