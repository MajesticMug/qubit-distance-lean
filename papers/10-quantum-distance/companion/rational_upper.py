"""Finite real and angular inequalities for the qubit distance upper bound.

Python 3 standard library. All proof decisions are integer comparisons.
Each Taylor model represents sum a_j z^j plus an error bounded by e for
-1 <= z <= 1, with every a_j and e in units of 1/SCALE.
"""
from fractions import Fraction as F
from math import comb

DELTA = F(30157254215770082444752, 10**23)
ADVERSE = F(30157254215770082444750, 10**23)
CENTER = F(223, 10)
WIDTH = 38
DENOM = 10**36

D_WEIGHTS = [
    -35942167674241612906956005420210708, 4947857555231281432260339173775570, -931814252404854339750698912047974,
    204546163066003498249304373599150, -49103995031311117299525329273708, 12495511856390557987011629603906,
    -3312331574188153702417558924399, 904942255919532475673815175427, -253033718828157644240121303981,
    72062878868336581463903711199, -20831274551126827537650398792, 6096414852665933018626775074,
    -1802754102594805432967763539, 537821680460732244606961972, -161678704774849724647201126,
    48927648600536347904869039, -14893411451951574497886949, 4557043483650956451588448,
    -1400808702531881206097252, 432390224347988311701665, -133967339225724391761037,
    41648280573799951735853, -12987914644607126939644, 4061736754851716031520,
    -1273543740295604643240, 400273853769138212447, -126084982161340652414,
    39798100712130605275, -12586112043322130657, 3987446528977972565,
    -1265381487529105994, 402184679444449151, -128016325868494494,
    40804029862530621, -13022788429505837, 4161370985733752,
    -1331285805458009, 426365255199250, -136692049894672,
    43866484568974, -14090597258257, 4530158143188,
    -1457694428702, 469431068447, -151291157866,
    48795173500, -15748817932, 5086439461,
    -1643851061, 531596735, -172013549,
    55692076, -18041183,
]
P_DERIVATIVE = [
    -53538341038432835192844053702633356, 14942439320700838158410457120862551, -5891169347284399009466200879626400,
    2701580419866053876605333373827423, -1349054320527282093846288980677209, 711623650650366588762414941746531,
    -390037435907450549977406817143461, 219914689325695195041751518476354, -126725048978994474817115836169049,
    74298572179766618485974097007515, -44178074756242315155583201766010, 26576643721625188958652461681108,
    -16146017968680458496173759039448, 9891944691787085636669511886682, -6104561779034449638465752020528,
    3791262030495716932478598624750, -2367779439951860180852592789854, 1486120324322151526352767014302,
    -936899007601648104738764092630, 593011675083595538540553523094, -376702956624405295744649999216,
    240080400298489299510806517410, -153465843792121667260055512454, 98368321675012563681248222564,
    -63210848594238938754288278930, 40713295267864147765911571168, -26279316851511116429064924445,
    16996444297278114532163622910, -11013066094390193873975173517, 7148428832734088767636572382,
    -4647467916259027360823611325, 3026087722138413150042230523, -1973176025314588236624466619,
    1288346843536131450940524412, -842265498761892419307361376, 551294754777875910643230187,
    -361251140426034732156233542, 236973192818925886627842690, -155607293283381193704977480,
    102277315029943651578836014, -67286332644122389625326790, 44305083854830860605891587,
    -29197237131529687862022808, 19256394487558080195501416, -12709774602898157048129825,
    8394909512336957020996578, -5548761316231567175673182, 3669993728648075020701147,
    -2428913382217244115052560, 1608514738932516268526518, -1065844658345885021362349,
    706657181443608167179066, -468770571434024084498276, 311128519344414480664236,
    -206604094923055247314867, 137261833008880114741538, -91235738071227193803366,
    60670483658673474172822, -40362727062085317854879, 26863819577396392299892,
    -17886822320211531272731, 11914368829397004658901, -7939183222478006491116,
    5292274040667892848557, -3529112950569252530095, 2354185999096162477340,
    -1570953846777857125552, 1048646661502428270101, -700218980255149337419,
    467706658769574787794, -312495952372514605220, 208853983248893978479,
    -139625632876836795082, 93370184780010521692, -62455218655122854307,
    41787232188848573399, -27965968564889325681, 18720810702278409496,
    -12535025364383383829, 8395158782378221580, -5623843108019315213,
    3768214424149358985, -2525420970493701466, 1692877135459070856,
    -1135032710087161201, 761167914078217375, -510551639350200309,
    342518475966519149, -229832553838255482, 154248320712124358,
    -103540180841964635, 69514473199638263, -46678589027060256,
    31349798233391737, -21058370195373017, 14147712215163973,
    -9506434473948454, 6388775880250323, -4294225180605872,
    2886807321776900, -1940954259727142, 1305196971027229,
    -877806592669825, 590449080667099, -397215087136502,
    267256063113879, -179840229883101, 121032643404023,
    -81465464902883, 54840184521485, -36921355795797,
    24860438586615, -16741386259655, 11275209713027,
    -7594646101115, 5116103222979, -3446823650776,
    2322448141062, -1565018183286, 1054722907119,
    -710889734027, 479192756556, -323043990703,
    217798963240, -146856098205, 99030627498,
    -66786362945, 45044952785,
]

ORDER = 30
SCALE = 1 << 248
CELLS = 64


def need(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def polynomial_value(coefficients, x):
    y = 0
    for c in reversed(coefficients):
        y = y*x + c
    return y


def contour_coefficients(delta):
    # d(c) = DELTA + sum a_j (T_j(c) - 1) / DENOM.
    prev, cur = [1], [0, 1]
    coeff = [0]*(len(D_WEIGHTS)+1)
    for weight in D_WEIGHTS:
        coeff[0] -= weight
        for i, a in enumerate(cur):
            coeff[i] += weight*a
        nxt = [0] + [2*a for a in cur]
        for i, a in enumerate(prev):
            nxt[i] -= a
        prev, cur = cur, nxt
    need(sum(coeff) == 0, "wrong polar endpoint")
    d = [F(v, DENOM) for v in coeff]
    d[0] += delta
    # c = 1-2w. The slope and the divided difference use w.
    slope = [-2*j*d[j] for j in range(1, len(d))]
    secant = [-2*sum(d[j:]) for j in range(1, len(d))]
    return d, slope, secant


def deformation_coefficients(delta):
    # Multiply the entire polynomial by the rational factor fixing X(R).
    L = delta/(3-3*delta)
    R = L*L
    u = ((1+3*R)**3/(R*(1-R)**2) - CENTER)/WIDTH
    z0 = (1-3*R)/(3*(1-R))
    factor = (1-9*R)*(1+3*R)**2/(3*WIDTH*R*(1-R)**3)
    p = polynomial_value(P_DERIVATIVE, u)
    alpha = (delta-z0)/(p*factor)
    need(z0 + p*alpha*factor == delta, "wrong deformation endpoint")
    return [alpha*i for i in P_DERIVATIVE]


def ceil_div(a, b):
    return -((-a)//b)


class Taylor:
    def __init__(self, a, e):
        self.a = a
        self.e = e
        self.norm = sum(abs(v) for v in a)

    @staticmethod
    def constant(value):
        scaled = F(value)*SCALE
        return Taylor([scaled.numerator//scaled.denominator], int(scaled.denominator > 1))

    def __neg__(self):
        return Taylor([-x for x in self.a], self.e)

    def __add__(self, other):
        if not isinstance(other, Taylor):
            other = Taylor.constant(other)
        a, b = self.a, other.a
        if len(a) < len(b):
            a, b = b, a
        c = a.copy()
        for i, v in enumerate(b):
            c[i] += v
        return Taylor(c, self.e + other.e)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, int):
            return Taylor([i*other for i in self.a], self.e*abs(other))
        if not isinstance(other, Taylor):
            other = Taylor.constant(other)
        a, b = self.a, other.a
        c = [0]*(len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        lost = sum(abs(v) for v in c[ORDER:])
        err = self.e*(other.norm + other.e) + self.norm*other.e + lost
        short = [v//SCALE for v in c[:ORDER]]
        return Taylor(short, ceil_div(err, SCALE) + len(short))

    __rmul__ = __mul__

    def inv(self):
        # Any candidate is safe once the multiplication defect is enclosed.
        a = self.a
        gap = 2*abs(a[0]) - self.norm - self.e
        need(gap > 0, "reciprocal may cross zero")
        b = [SCALE**2//a[0]]
        for j in range(1, ORDER):
            b.append(-sum(a[i]*b[j-i] for i in range(1, min(len(a), j+1)))//a[0])
        defect = 1 - self*Taylor(b, 0)
        return Taylor(b, ceil_div((defect.norm + defect.e)*SCALE, gap))

    def __truediv__(self, other):
        if isinstance(other, int):
            need(other > 0, "only positive integer divisors")
            return Taylor([a//other for a in self.a], ceil_div(self.e, other) + len(self.a))
        return self*other.inv()

    def check(self, name, lower, upper, depth=0):
        radius = self.norm - abs(self.a[0]) + self.e
        lo, hi = self.a[0] - radius, self.a[0] + radius
        if lower*SCALE < lo and hi < upper*SCALE:
            return
        need(depth < 10, (name, F(lo, SCALE), F(hi, SCALE)))
        # Re-center at either half of [-1,1] with the binomial formula.
        n = len(self.a)
        for sign in (-1, 1):
            b = [0]*n
            for j, a in enumerate(self.a):
                for k in range(j+1):
                    b[k] += (a*comb(j,k)*sign**(j-k)) << (n-j)
            Taylor([a >> n for a in b], self.e+n).check(name, lower, upper, depth+1)


class Pair:
    # The represented complex number is a + i sin(theta) b.
    def __init__(self, a, b, sin2):
        self.a, self.b, self.sin2 = a, b, sin2

    def __add__(self, other):
        if isinstance(other, Pair):
            return Pair(self.a + other.a, self.b + other.b, self.sin2)
        return Pair(self.a + other, self.b, self.sin2)

    __radd__ = __add__

    def __neg__(self):
        return Pair(-self.a, -self.b, self.sin2)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Pair):
            return Pair(self.a*other, self.b*other, self.sin2)
        a = self.a*other.a - (self.b*other.b)*self.sin2
        b = self.a*other.b + self.b*other.a
        return Pair(a, b, self.sin2)

    __rmul__ = __mul__

    def inv(self):
        div = (self.a*self.a + self.b*self.b*self.sin2).inv()
        return Pair(self.a*div, -self.b*div, self.sin2)

    def __truediv__(self, other):
        if isinstance(other, int):
            return Pair(self.a/other, self.b/other, self.sin2)
        return self*other.inv()


def evaluate_deformation(p, u):
    # Balanced evaluation bounds accumulated errors in the real and imaginary parts.
    row = [u*p[j+1] + p[j] for j in range(0, len(p), 2)]
    while len(row) > 1:
        u = u*u
        row = [row[j] + u*row[j+1] for j in range(0, len(row), 2)]
    return row[0]


def verify_cell(index, contour, p, delta, adverse=False):
    need(SCALE % CELLS == 0, "invalid dyadic subdivision")
    cosine = Taylor([(CELLS - 2*index - 1)*(SCALE//CELLS), SCALE//CELLS], 0)
    if adverse:
        cosine = Taylor.constant(1)
    d, slope, secant = [polynomial_value(poly, cosine) for poly in contour]
    s = d/(3-3*d)
    L = delta/(3-3*delta)
    s.check("polar range", F(14, 100), F(22, 100))
    slope.check("polar monotonicity", 0, 1)
    secant.check("global slope", 0, F(1, 10))
    geometry = (1 + F(54, 100)*(s+L))*secant/(d*(1-delta))
    geometry.check("translated curve", 0, F(1, 2))

    sin2 = 1 - cosine*cosine
    t = Pair(s*s*cosine, s*s, sin2)
    a, b = 1+3*t, 1-t
    u = (a*a*a/(t*b*b)-CENTER)/WIDTH
    correction = (1-9*t)*a*a/(t*b*b*b)/(3*WIDTH)
    X = (1-3*t)/b/3 + correction*evaluate_deformation(p, u)
    x, y = X.a, X.b
    G = 2*((d-x)*slope/(d*(1-d)) + y)
    x.check("real", F(29, 100), F(41, 100))
    if adverse:
        y.check("adverse real-axis slope", F(1, 10**24), F(1, 10**22))
        return
    y.check("imaginary", F(-1, 1000), F(-1, 10**26))
    G.check("radial derivative", F(-1, 1000), F(-1, 10**26))


def main():
    contour = contour_coefficients(DELTA)
    p = deformation_coefficients(DELTA)
    need(len(p) == 128, "wrong polynomial size")
    for i in range(CELLS):
        verify_cell(i, contour, p, DELTA)
    verify_cell(0, contour_coefficients(ADVERSE), deformation_coefficients(ADVERSE), ADVERSE, adverse=True)
    print('PASS adverse sign', ADVERSE)
    print("PASS", DELTA, "cells", CELLS, "order", ORDER)


if __name__ == "__main__":
    main()
