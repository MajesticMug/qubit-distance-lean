# Checking the contour on the whole unit circle

Run the following from this directory with Python 3.12 and the standard library.

```sh
python -I -B fourier_check.py
python -I -B -O fourier_check.py
```

Both runs should exit with status zero and a final line beginning `PASS Fourier`.
[The checker](fourier_check.py) uses only the two lists of integers in
[rational_upper.py](rational_upper.py). It recomputes the normalizing factor
by solving $X_1(\ell^2)=\delta$ over the rationals. It encloses the contour
using all angles at once. Its scope is the finite inequalities. The
propagation of signs, coefficient estimates and distance bound require the
mathematical argument in the paper.

## Global enclosures

Let $z=e^{i\theta}$ and $B=2^{180}$. A centered array of integers $a_k$, with
$-m\le k\le m$ and $m\le150$, and a nonnegative integer $e$ certify
$$
\left|Bf(z)-\sum_{k=-m}^m a_k z^k\right|\le e \qquad (|z|=1).
$$
Write $A=\sum |a_k|$. The real range is bounded by
$(a_0\pm(A-|a_0|+e))/B$. Addition aligns the zero modes and adds the errors.
For two arrays $(a,e)$ and $(b,f)$ the product uses ordinary convolution,
with error $Af+e\sum|b_k|+ef$ in units of $1/B^2$. Add the absolute sum of
all coefficients discarded beyond modes $\pm150$, divide the error by $B$
rounding upward, and add one unit per rounded coefficient. This covers
negative coefficients as well.

For a reciprocal, ten rounded Newton updates produce a trial polynomial
$Q$. A separate multiplication bounds $|1-QF|\le r$ uniformly. If $r\ge1$
the check fails. Otherwise $F$ cannot vanish and
$|F^{-1}-Q|\le r\|Q\|_1/(1-r)$, where $\|Q\|_1$ is the sum of absolute
values of the actual polynomial coefficients. The trial needs no prior
accuracy guarantee.

## Endpoint identities and checked bounds

With $w=(1-\cos\theta)/2$, the contour terms $\cos(j\theta)-1$ and their
derivatives and divided differences have Laurent expansions
$$
\frac{z^j+z^{-j}}{2}-1,\qquad
-2j\sum_{r=0}^{j-1} z^{1-j+2r},\qquad
-2\sum_{|k|<j}(j-|k|)z^k.
$$
The second identity follows from $\sin(j\theta)/\sin\theta$ and the third
from $|\sum_{r=0}^{j-1}z^r|^2$. Both extend to $z=\pm1$.
The checker represents complex quantities by $a+i\sin\theta\,b$ with
separate real arrays for $a,b$. Multiplication uses $\sin^2\theta=1-\cos^2\theta$.
This determines the continuous value of $b$ even where $\sin\theta=0$.

For $\delta=30157254215770082444752/10^{23}$ the strict bounds are
$$
0<q'<1,\qquad 0<\frac{q-\delta}{w}<\frac3{40},\qquad
0.14<S=\frac{q}{3-3q}<0.22,\qquad
0<\frac{(1+0.54(S+\ell))(q-\delta)}{w q(1-\delta)}<\frac12.
$$
The bound on $S$ uses $\delta\le q\le\delta+3/40$. For
$X_1(S^2 z)=x+i\sin\theta\,y$ and
$G=2((q-x)q'/(q(1-q))+y)$ the same calculation gives
$$
0.291<x<0.376,\qquad -130<10^{25}y<-20,\qquad -174<10^{25}G<-51.
$$
All comparisons use exact integers or fractions.
