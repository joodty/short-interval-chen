"""Directed integer bounds for the Pqr integrals in trial-analytic.md.
No numerical data or nonstandard packages required. Run without -O.
"""
from fractions import Fraction as F

K = 10**6
X0, X1, CUT = 40000, 65000, 72000
A0, A1 = 421400, 425400
D, H, LOW = 498000, 871250, 371240
STEP = 100
MASS, COST = 10**27, 10**15
LOG3_LO = F(10986, 10000)
GAP = D - A0
DELTA_MIN = D - A1


def ceildiv(n, d):
    return -((-n) // d)


def fixed(u, upper=False):
    n = u.numerator * 10**10
    t = ceildiv(n, u.denominator) if upper else n // u.denominator
    return f"{t // 10**10}.{t % 10**10:010d}"


def check_constants():
    # log 3 = 2 atanh(1/2). All remaining terms are positive.
    assert LOG3_LO < sum(F(2, (2*j + 1) * 2**(2*j + 1)) for j in range(12))
    joint = F(2*K, H - D)
    dirty = (1 - F(3, 4)*LOG3_LO*F(DELTA_MIN, GAP))*F(6*K, 3*(H-A1)-4*GAP)
    extra = F(2*K, H-A1-X1-GAP)
    assert joint - dirty - extra/20 > F(15, 4)
    assert F(A1-A0, X0) == F(1, 10)
    print("Joint, dirty, extra, net minimum", fixed(joint, True),
          fixed(dirty, True), fixed(extra, True), fixed(joint-dirty-extra/20))
    # tau=1/5 works on the whole set 0<t<2X, allowing the endpoint V=25.
    assert 4*(A0-2*X1) > K
    for u, v in enumerate([25, 17, 10, 3]):
        assert u*(A0-2*X1)+(v+1)*X0 > K
        negative = F(14, 1000)*(F(v*(v-1), 2) + F(1, 8)) + F(u*v, 10)
        assert 1-negative/5 > F(159, 1000)
        print("Marker hits, max small hits, min weight", u, v, fixed(1-negative/5))


def quarter_cells(x, y):
    # Area of x<y, 2*y-x<=CUT in this square in units STEP^2/4.
    assert (CUT-x) >= 2*STEP
    if x == y:
        return 2
    d = CUT - (2*y-x)
    if d < 0:
        return 0
    if d == 0:
        return 1
    if d == STEP:
        return 3
    return 4


def partner_lower(x, y, a, n, top):
    # Common subinterval of partners for all points in the x,y,a cell.
    # The endpoints have been doubled to avoid fractions at (x+CUT)/2.
    low = 2*max(X0, 2*(x+STEP)-CUT, y+STEP+A0-a)
    high = min(2*X1, x+CUT, 2*(y+top-a-n))
    if low >= high:
        return 0
    # log(high/low) >= 2*(high-low)/(high+low).
    return 2*(high-low)*COST // (high+low)


def prices(xy, a, n):
    gap_max = D-a
    p_max = a+n-xy
    assert p_max < LOW
    full = ceildiv(2*K*COST, H-D)
    if xy >= D-LOW:
        return full+COST, full+COST
    old = ceildiv(2*K*COST, H-D+xy)
    first = ceildiv(gap_max*COST, LOW-p_max)
    shadow = ceildiv(6*K*(4*10000-3*10986)*COST, 4*10000*(3*(H-D+xy)-gap_max))
    return full+old, full+min(old, first+shadow)


def integrate(width, target):
    top = A0+width
    assert 0 < width <= A1-A0
    mass_low = mass_high = old_high = split_high = saving_low = area4 = 0
    for a in range(A0, top, STEP):
        n = min(STEP, top-a)
        price = {u: prices(u, a, n) for u in range(2*X0, 2*X1, STEP)}
        for x in range(X0, X1, STEP):
            for y in range(x, X1, STEP):
                area = quarter_cells(x, y)
                if area == 0:
                    break
                area4 += area*STEP**2*n
                numerator = 2*K*area*STEP**2*n*MASS
                hi = ceildiv(numerator, 4*x*y*(a-x-y-2*STEP)*(D-a-n))
                lo = numerator // (4*(x+STEP)*(y+STEP)*(a+n-x-y)*(D-a))
                mass_low += lo
                mass_high += hi
                old, split = price[x+y]
                old_high += hi*old
                split_high += hi*split
                mu = partner_lower(x, y, a, n, top) + partner_lower(y, x, a, n, top)
                saving_low += lo*mu*15//4
    assert area4 == 4*231500000*width
    lower = F(mass_low, MASS)
    upper = F(mass_high, MASS)
    old, split, saving = (F(t, COST*MASS) for t in (old_high, split_high, saving_low))
    final = split-saving
    print("Width", width, "x 10^-6")
    print("  mass lower, upper", fixed(lower), fixed(upper, True))
    print("  old, split, saving, combined", fixed(old, True), fixed(split, True),
          fixed(saving), fixed(final, True))
    assert final < target
    if top == A1:
        low20 = lower * F(1, 5)*F(84, 100)
        low16 = lower * F(4, 25)
        print("  model loss lower at .20, .16", fixed(low20), fixed(low16))
        assert min(low20, low16) > F(47, 10000)
        print("  isolated common relative error allowed for .0047",
              fixed(F(47, 10000)/upper), fixed(F(47, 10000)/lower, True))
        print("  isolated common relative error allowed for .00092",
              fixed(F(92, 100000)/upper), fixed(F(92, 100000)/lower, True))


if __name__ == "__main__":
    check_constants()
    integrate(4000, F(23, 100))
    integrate(80, F(47, 10000))
    integrate(16, F(92, 100000))
