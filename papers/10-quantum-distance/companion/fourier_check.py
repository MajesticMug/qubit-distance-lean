"""Enclose the contour inequalities by a single Laurent expansion on the unit circle."""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

DELTA = F(30157254215770082444752, 10**23)
DEGREE = 150
SCALE = 1 << 180


def round_up(numerator, denominator):
    return -((-numerator) // denominator)


def convolution(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                coefficients[i + j] += a * b
    return coefficients


class Laurent:
    """The central entry multiplies the zero mode. All units are 1/SCALE."""

    def __init__(self, coefficients, error=0):
        self.coefficients = coefficients
        self.error = error
        self.norm = sum(abs(a) for a in coefficients)

    @staticmethod
    def from_rationals(values):
        scaled = [F(x) * SCALE for x in values]
        coefficients = [x.numerator // x.denominator for x in scaled]
        return Laurent(coefficients, sum(x.denominator > 1 for x in scaled))

    @staticmethod
    def lift(value):
        if isinstance(value, Laurent):
            return value
        return Laurent.from_rationals([value])

    def __neg__(self):
        return Laurent([-a for a in self.coefficients], self.error)

    def __add__(self, other):
        other = Laurent.lift(other)
        wider, narrower = self.coefficients, other.coefficients
        if len(wider) < len(narrower):
            wider, narrower = narrower, wider
        offset = (len(wider) - len(narrower)) // 2
        coefficients = wider.copy()
        for j, a in enumerate(narrower):
            coefficients[offset + j] += a
        return Laurent(coefficients, self.error + other.error)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Laurent([a * other for a in self.coefficients], self.error * abs(other))

        other = Laurent.lift(other)
        coefficients = convolution(self.coefficients, other.coefficients)
        error = self.error * (other.norm + other.error) + self.norm * other.error
        cut = len(coefficients) // 2 - DEGREE
        if cut > 0:
            error += sum(abs(a) for a in coefficients[:cut])
            error += sum(abs(a) for a in coefficients[-cut:])
            coefficients = coefficients[cut:-cut]

        rounded = [a // SCALE for a in coefficients]
        return Laurent(rounded, round_up(error, SCALE) + len(rounded))

    __rmul__ = __mul__

    def reciprocal(self):
        # Only the final multiplication defect certifies the trial polynomial.
        if not self.norm:
            raise ArithmeticError("No starting value for reciprocal")
        trial = Laurent([SCALE**2 // self.norm])
        for _ in range(10):
            update = trial * (2 - self * trial)
            trial = Laurent(update.coefficients)

        defect = 1 - self * trial
        bound = defect.norm + defect.error
        if bound >= SCALE:
            raise ArithmeticError("The reciprocal defect did not certify invertibility")
        error = round_up(bound * trial.norm, SCALE - bound)
        return Laurent(trial.coefficients, error)

    def __truediv__(self, other):
        if isinstance(other, int) and other > 0:
            rounded = [a // other for a in self.coefficients]
            return Laurent(rounded, round_up(self.error, other) + len(rounded))
        return self * Laurent.lift(other).reciprocal()

    def check(self, name, lower, upper):
        center = self.coefficients[len(self.coefficients) // 2]
        radius = self.norm - abs(center) + self.error
        lo, hi = F(center - radius, SCALE), F(center + radius, SCALE)
        if not lower < lo <= hi < upper:
            raise ArithmeticError(f"{name} enclosure [{lo}, {hi}] is outside ({lower}, {upper})")
        print(f"PASS {name} in ({lower}, {upper})")


COSINE = Laurent.from_rationals([F(1, 2), 0, F(1, 2)])
SINE_SQUARED = 1 - COSINE * COSINE


class SinPair:
    """Represent a + i sin(theta) b including the continuous endpoint values of b."""

    def __init__(self, a, b):
        self.a = a
        self.b = b

    def __add__(self, other):
        if isinstance(other, SinPair):
            return SinPair(self.a + other.a, self.b + other.b)
        return SinPair(self.a + other, self.b)

    __radd__ = __add__

    def __neg__(self):
        return SinPair(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, SinPair):
            real = self.a * other.a - (self.b * other.b) * SINE_SQUARED
            return SinPair(real, self.a * other.b + self.b * other.a)
        return SinPair(self.a * other, self.b * other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, SinPair):
            inverse_norm = (other.a * other.a + other.b * other.b * SINE_SQUARED).reciprocal()
            return self * SinPair(other.a * inverse_norm, -other.b * inverse_norm)
        return SinPair(self.a / other, self.b / other)


def contour(delta, weights):
    # Expand cos(j theta), sin(j theta)/sin(theta), and the squared geometric sum.
    width = len(weights)
    q = [F(0)] * (2 * width + 1)
    slope = q.copy()
    secant = q.copy()
    q[width] = delta
    for j, weight in enumerate(weights, 1):
        a = F(weight, 10**36)
        q[width] -= a
        q[width - j] += a / 2
        q[width + j] += a / 2
        for k in range(1 - j, j, 2):
            slope[width + k] -= 2 * j * a
        for k in range(1 - j, j):
            secant[width + k] -= 2 * (j - abs(k)) * a
    return tuple(Laurent.from_rationals(values) for values in (q, slope, secant))


def check_geometry(delta, ell, s, slope, secant, q):
    slope.check("q'", 0, 1)
    secant_bound = F(3, 40)
    secant.check("(q-delta)/w", 0, secant_bound)
    # The secant bound gives delta <= q <= delta + 3/40 for every w in [0, 1].
    upper_q = delta + secant_bound
    if not 0 < delta < upper_q < 1:
        raise ArithmeticError("The contour density must lie between zero and one")
    if not F(14, 100) < ell < upper_q / (3 - 3 * upper_q) < F(22, 100):
        raise ArithmeticError("Radius bounds failed")
    print("PASS S in (14/100, 22/100)")
    geometry = (1 + F(54, 100) * (s + ell)) * secant / (q * (1 - delta))
    geometry.check("translated contour", 0, F(1, 2))


def invariant_coordinate(t):
    numerator = (1 + 3 * t) * (1 + 3 * t) * (1 + 3 * t)
    return (numerator / (t * (1 - t) * (1 - t)) - F(223, 10)) / 38


def undeformed_x(t):
    return (1 - 3 * t) / (1 - t) / 3


def derivative_factor(t):
    numerator = (1 - 9 * t) * (1 + 3 * t) * (1 + 3 * t)
    return numerator / (t * (1 - t) * (1 - t) * (1 - t)) / 114


def evaluate(coefficients, u):
    # Group consecutive powers in pairs to limit error amplification.
    layer = coefficients
    while len(layer) > 1:
        layer = [u * layer[j + 1] + layer[j] for j in range(0, len(layer), 2)]
        if len(layer) > 1:
            u = u * u
    return layer[0]


def normalized_derivative(delta, radius, coefficients):
    value = evaluate(coefficients, invariant_coordinate(radius))
    factor = derivative_factor(radius)
    alpha = (delta - undeformed_x(radius)) / (factor * value)
    if undeformed_x(radius) + factor * alpha * value != delta:
        raise ArithmeticError("Incorrect deformation at the positive endpoint")
    return [alpha * a for a in coefficients]


def verify(delta):
    data = run_path(str(Path(__file__).with_name("rational_upper.py")))
    weights, coefficients = data["D_WEIGHTS"], data["P_DERIVATIVE"]
    if len(weights) != 53 or len(coefficients) != 128:
        raise ValueError("Expected 53 contour weights and 128 derivative coefficients")

    ell = delta / (3 - 3 * delta)
    derivative = normalized_derivative(delta, ell * ell, coefficients)
    q, slope, secant = contour(delta, weights)
    s = q / (3 - 3 * q)
    check_geometry(delta, ell, s, slope, secant, q)

    t = SinPair(s * s * COSINE, s * s)
    x_pair = undeformed_x(t) + derivative_factor(t) * evaluate(derivative, invariant_coordinate(t))
    x, y = x_pair.a, x_pair.b
    g = 2 * ((q - x) * slope / (q * (1 - q)) + y)
    x.check("x", F(291, 1000), F(376, 1000))
    y.check("y", F(-130, 10**25), F(-20, 10**25))
    g.check("G", F(-174, 10**25), F(-51, 10**25))
    print("PASS Fourier", delta, "degree", DEGREE, "scale", SCALE)


if __name__ == "__main__":
    verify(DELTA)
