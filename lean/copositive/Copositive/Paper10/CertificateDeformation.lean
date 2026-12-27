import Copositive.Paper10.CertificatePair

/-!
# The normalized deformation and the last three tests

The coefficients are first scaled by 10^36, which cancels when the scalar
is fixed at R. This keeps the exact rational arithmetic well conditioned.
Balanced polynomial evaluation limits propagation of enclosure errors.
-/

noncomputable section

namespace Copositive.Paper10.Fourier

def scaleCoeff (a : ℤ) := Expr.number a (10^36)

def realHorner (t : Expr) : List ℤ → Expr
  | [] => 0
  | a :: cs => scaleCoeff a + t * realHorner t cs

def endpoint := ell * ell
def endpointU :=
  let a := 1 + 3 * endpoint
  let b := 1 - endpoint
  (a*a*a / (endpoint*b*b) - Expr.number 223 10) * Expr.number 1 38

def endpointBase := (1 - 3 * endpoint) / (1 - endpoint) * Expr.number 1 3

def endpointFactor :=
  let a := 1 + 3 * endpoint
  let b := 1 - endpoint
  (1 - 9 * endpoint)*a*a / (endpoint*b*b*b) * Expr.number 1 114

def normalization := -(endpointFactor * realHorner endpointU derivative)
def multiplier := (endpointBase - δ) / normalization

namespace Pair

def squareIter (t : Pair) : ℕ → Pair
  | 0 => t
  | n+1 => let u := squareIter t n; u * u

def balanced (t : Pair) : ℕ → List ℤ → Pair
  | 0, cs => scalar (scaleCoeff (cs.headD 0))
  | n+1, cs => balanced t n (cs.take (2^n)) + squareIter t n * balanced t n (cs.drop (2^n))

def coord (t : Pair) :=
  let a := 1 + 3*t
  let b := 1 - t
  (a*a*a / (t*b*b) - scalar (Expr.number 223 10)) * scalar (Expr.number 1 38)

def base (t : Pair) := (1 - 3*t) / (1-t) * scalar (Expr.number 1 3)

def factor (t : Pair) :=
  let a := 1 + 3*t
  let b := 1 - t
  (1 - 9*t)*a*a / (t*b*b*b) * scalar (Expr.number 1 114)

def point : Pair := ⟨radius * radius * Expr.cosine, radius * radius⟩

def saddle := base point + factor point *
  (scalar multiplier * balanced (coord point) 7 derivative)

def angular := 2 * ((q - saddle.re) * contour.slope / (q * (1 - q)) + saddle.im)

end Pair

end Copositive.Paper10.Fourier
