"""Finite arithmetic checks for cross.md. Python 3.9+, standard library.

This does not certify local Fourier theory, Deligne bounds or asymptotics.
All tests are exact. Cyclotomic identities are checked modulo 1+...+X^(p-1).
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd


def exponent_bounds():
    low, high = Q(".020433"), Q(".020437")
    c0, c1 = Q(".16346"), Q(".16350")
    y0, y1 = Q(".26562"), Q(".26569")
    q0, q1 = Q(".46994"), Q(".47007")
    x = Q(".817")
    v0, v1 = low+y0, high+y1
    z0, z1 = low+c0, high+c1
    lo, hi = Q(".020434"), Q(".020436")
    assert low < lo < hi < high and c0 < 8*lo < 8*hi < c1
    assert y0 < 13*lo < 13*hi < y1 and q0 < 23*lo < 23*hi < q1
    large, small = Q(".265655"), Q(".020435")
    assert Q(".09")+8*Q(".021956875") == large
    assert y0 < large < y1 and q0 < large+10*small < q1
    assert large+11*small == Q(".49044") < Q(".4945")
    near2 = 3*q1+v1-low-2*x
    assert near2 == Q(".041904")
    assert near2-2*Q(".0211") < 0
    assert 4*q1-2*x+high-v0 < Q("-.019")
    assert Q(".018")*3/2 == Q(".027") > near2/2
    assert c1+high < v0
    r0 = x-3*high-2*c1-v1
    r1 = x-3*low-2*c0-v0
    assert (r0, r1) == (Q(".142562"), Q(".142728"))
    assert (z0, z1) == (Q(".183893"), Q(".183937"))
    assert 2*high-r0 < Q("-.042")
    assert 2*high-Q(".084") < Q("-.042")
    assert Q(".084")+high < y0

    # (13): in the K0<B case, 2 log(E_* K0) <= .0425+log B.
    tail = Q(".0425")
    assert tail+high == Q(".062937")
    assert (tail+high)/2 <= tail
    amax = r1+high-low
    assert amax == Q(".142732")
    assert amax/2+z1-y0 == Q("-.010317")
    assert (high+z1-y0)/2 == Q("-.030623")
    assert Q("-.010317")/2 < Q("-.005")
    overhead = high-low
    assert overhead-r0/2+tail/2 == Q("-.050027")
    basic = overhead-z0/4+high/4
    assert basic == Q("-.040860")
    deductions = [Q(".018")/2, Q(".018")/4, Q(".005")/2,
                  2*Q(".001"), Q(".003"), Q(".005")]
    assert basic-min(deductions) < Q("-.042")

    # Fine range of (20). eta >= 0 in exponents with negative coefficients.
    dmax = (tail+high+Q(".005"))/2
    assert dmax <= Q(".033969")
    assert (high-Q(".018"))/2 <= Q(".001219")
    assert overhead-z0/4+Q(".001219")/2 < Q("-.04535")
    assert Q(".003")-low/2 < 0
    hmin = r0-high-Q(".001")-Q(".003")
    amin = hmin+low
    assert (hmin, amin) == (Q(".118125"), Q(".138558"))
    linear = amax+z1-y0
    quadratic = amax+Q(".003")+2*z1-2*y0
    assert (linear, quadratic) == (Q(".061049"), Q("-.017634"))
    assert max(linear-hmin, -amin/2,
               quadratic+Q(".0211")/2-amin/2) < Q("-.057")
    assert high/2+dmax-Q(".057") < 0
    assert (near2-Q(".042"))/2 == Q("-.000048")
    print("exponents: squared margin >=", Q(".000048"))


def inv(a, n):
    return pow(a, -1, n)


def inverted_exponents():
    cases = [
        (".020433", ".020437", ".16346", ".16350", ".26562", ".26569",
         ".47007", ".018", ".8155", ".045",
         (".044904", ".141062", ".141228", ".0327185", ".040860",
          ".011067", ".061246", "-.016336", "-.000048")),
        (".023349", ".023351", ".166592", ".166608", ".260199", ".260201",
         ".473511", ".02078", ".817", ".04675",
         (".046736", ".130179", ".130221", ".0350505", ".0416455",
          ".0051285", ".046889", "-.000153", "-.000007")),
    ]
    for row in cases:
        low, high, c0, c1, y0, y1, q1, p, x, gain = map(Q, row[:-1])
        v0, v1 = low+y0, high+y1
        z0, z1 = low+c0, high+c1
        off = 3*q1+v1-low-2*x
        diag = 4*q1-2*x+high-v0
        r0 = x-3*high-2*c1-v1
        r1 = x-3*low-2*c0-v0
        a1 = r1+high-low
        e1 = (gain+high)/2
        cost = high-low
        s = (z0-high)/4-cost
        gap = y0-z1-a1/2
        gap_b = y0-high-z1
        end = (off-gain)/2
        assert (off, r0, r1, e1, s, gap, gap_b, diag, end) == tuple(map(Q, row[-1]))
        assert diag < 0 and end < 0
        assert off < 2*Q(".0235") and 3*p > off
        assert 2*high-r0 < -gain
        assert 2*high-Q(".094") < -gain
        assert y0 > Q(".094")+high
        assert gap_b/2 >= gap
        assert r0/2-e1/2-cost > gain
        assert s+min(gap, p/4, Q(".0055"), Q(".006"), Q(".0052")) > gain
        assert Q(".0052") < low/2
        h0 = r0-high-Q(".003")-Q(".0052")
        a0 = h0+low
        assert h0 >= Q(".098628") and a0 >= Q(".121977")
        assert a1+2*z1-2*y0 <= Q("-.010257")
        for eta in (0, Q(".0235")):
            err = max(0, a1+eta+2*z1-2*y0)+max(-h0-eta, -(a0+eta)/2)
            assert max(err, -gap_b) <= Q("-.046889")
        assert high/2+e1 <= Q(".046726") < Q(".046889")
    assert Q(".09")+8*Q(".021275") == Q(".2602")
    assert 8*Q(".020825")+2*Q(".02335")+Q(".2602") == Q(".4735")
    assert Q(".4735")+Q(".020825") == Q(".494325") < Q(".4945")
    assert 7*Q(".473489")-4*Q(".817") == Q(".046423")
    print("inverse projection: minimum squared margin", Q(".000007"))


def remote_exponents():
    # x<=x0 and 3*lambda<=3*lambda0+2*(x-x0).
    # R is smallest at the stated endpoint; sqrt(R)*N^lambda is largest
    # there since its exponent has derivative 1/2 in x, 0 in lambda.
    lo, hi = Q(".020434"), Q(".020436")
    overhead = 2*(hi-lo)
    for nc, ny, x0, t0, target, expected in [
        (4, 15, "1", ".10425", ".02945",
         (".029378", "-.009394", ".157984", ".157980", ".117112",
          "0", ".038772")),
        (5, 14, ".9454", ".07415", ".028",
         (".027842", "-.000160", ".143148", ".143144", ".102276",
          ".002734", ".028002")),
    ]:
        x, t, gain = map(Q, (x0, t0, target))
        assert nc+ny+4 == 23
        z0, z1 = (nc+2)*lo, (nc+2)*hi
        y0, y1 = ny*lo, ny*hi
        q1 = 23*hi
        s0, s1 = y0-overhead, y1+overhead
        off = 3*(q1+t)+s1-2*x
        diag = 4*(q1+t)-2*x-s0
        r0 = x-(3*2+2*nc+2+ny)*hi-2*t
        r1 = x-(3*2+2*nc+2+ny)*lo-2*t
        a0, a1, h0 = r0-overhead, r1+overhead, r0-2*hi
        gap = max(Q(0), a1/2+z1+t-y0)
        b_gap = y0-2*hi-z1-t
        assert (off, diag, r0, a0, h0, gap, b_gap) == tuple(map(Q, expected))
        assert off < gain and diag < 0 and off < 3*lo
        assert (nc+2)*hi < (ny+2)*lo
        assert 4*hi-r0 < -gain and 4*hi-Q(".112") < -gain
        assert Q(".112")+2*hi < y0
        assert gain+2*hi < 4*lo
        # Thus g contains at most three primes, E_* contains at most one.
        assert max(3*hi-h0, (3*hi-a0)/2)+2*gap <= -b_gap
        assert min(h0, a0/2) >= b_gap+lo
        # Large f branch uses the coarser label count.
        assert (z0-2*hi)/4+lo/2-gap-overhead > gain
        # Area component, last point and either of the two boundary cases.
        assert z0/4-gap-overhead > gain
        assert r0/2-hi/2-gap-overhead > gain
        for f_low, f_high in ((Q(0), Q(0)), (lo, hi)):
            exponent = overhead-(z0-f_high)/4+(2*hi-b_gap-f_low)/2
            assert exponent < -gain
        print("moving endpoint", x0, "top lambda", t0,
              "squared margin", (gain-off)/2)
    tau = 23*lo+Q(".12875")
    assert tau == Q(".598732")
    assert 3-5*tau == Q(".00634") < lo
    assert 23*hi-(4*tau-2) == Q(".0751")
    assert 7*tau-4 == Q(".191124")
    assert 12*tau > 7


def ratio(a, b, n):
    return a*inv(b, n) % n


def divisors(n):
    return (d for d in range(1, n+1) if n % d == 0)


@lru_cache(None)
def mobius(n):
    if n == 1:
        return 1
    return -sum(mobius(d) for d in divisors(n) if d != n)


def exact_fourier():
    # Numerator of K_3 on the common denominator p*(p-1).
    count = 0
    for p in (5, 7, 11, 13, 17, 19):
        table = [[0]*p for _ in range(p)]
        for z in range(1, p):
            table[z][0] = 1
            for x, y in product(range(1, p), repeat=2):
                table[z][(x+y+ratio(z, x*y, p)) % p] += p-1
        for sign, a, j in product((1, -1), range(1, p), range(p)):
            lhs = [0]*p
            for n in range(1, p):
                for k, v in enumerate(table[a*n % p]):
                    lhs[(sign*k+j*n) % p] += v
            rhs = [0]*p
            if j:
                rhs[0] = -p
                for t in range(1, p):
                    rhs[(t-ratio(sign*a, j*t, p)) % p] += p*(p-1)
            assert len(set(x-y for x, y in zip(lhs, rhs))) == 1
            count += 1
    print("single local Fourier identities, both signs:", count)


def crt_scalings():
    count = 0
    for b, c, u, y, v in ((3, 5*13, 7, 11, 23),
                           (7, 3*17, 5, 11*13, 19*23)):
        w = u*y
        n = 2**13
        period = c*w*v
        for p in (3, 5, 7, 11, 13, 17, 19, 23):
            if period % p:
                continue
            for r in range(-31, 32):
                if gcd(r, period) != 1:
                    continue
                twist = ratio(r, period//p, p)
                if c % p == 0:
                    dp = ratio(n, b**3*(c//p)**2, p)
                    for t, other in ((w, v), (v, w)):
                        local = ratio(n, (b*c*t//p)**3*twist, p)
                        assert local == ratio(dp*other, t*t*r, p)
                elif w % p == 0:
                    local = ratio(-n, (b*c*w//p)**3*twist, p)
                    assert local == ratio(-n*v, b**3*c*c*r*(w//p)**2, p)
                else:
                    local = ratio(n, (b*c*v//p)**3*twist, p)
                    assert local == ratio(n*w, b**3*c*c*r*(v//p)**2, p)
                count += 1
    print("CRT signs and scalings in (5):", count)


def integral_cross():
    count = clean = common = large_h = inverse_only = 0
    b, c, u = 3, 7, 5
    # y=g*a, z=g*aa. Include v with arbitrary small prime factors.
    for g, a, aa in ((1, 11, 17), (13, 11, 17), (11, 13, 19),
                     (11*13, 1, 1), (1, 11*17, 19)):
        assert (a-aa) % b == 0
        for v in range(2, 111):
            if gcd(v, b*c*u*g) != 1 or (v-u*g*a) % b:
                continue
            for r, s in product(range(-30, 31), repeat=2):
                if gcd(r*s, c*u*g) != 1:
                    continue
                q = a*s-aa*r
                if not q or q % v:
                    continue
                h = q//v
                original = int(gcd(a*aa*r*s, v) == 1 and
                               gcd(r, a) == gcd(s, aa) == 1)
                if original:
                    assert ratio(a, r, v) == ratio(aa, s, v)
                    clean += 1
                enlarged = int(gcd(a*aa, v) == 1 and
                               gcd(r, a) == gcd(s, aa) == 1)
                if enlarged:
                    assert ratio(r, a, v) == ratio(s, aa, v)
                    inverse_only += 1-original
                if gcd(r, s, v) > 1:
                    common += 1
                if gcd(h, b*c*u*g) > 1:
                    large_h += 1
                after = after_inverse = 0
                for k in divisors(gcd(r, s, v)):
                    if gcd(k*h, a*aa) != 1:
                        continue
                    i, j, v0 = r//k, s//k, v//k
                    assert h*v0 == a*j-aa*i
                    modulus = b*abs(h)
                    theta = ratio(aa, a, modulus)
                    assert (theta-1) % b == 0
                    assert (j-theta*i-u*g*inv(k, b)*h) % modulus == 0
                    m1 = sum(mobius(d) for d in divisors(gcd(i, a)))
                    m2 = sum(mobius(d) for d in divisors(gcd(j, aa)))
                    after += mobius(k)*m1*m2
                    if k == 1:
                        after_inverse = m1*m2
                    if m1*m2:
                        assert ratio(v0, i, a) == ratio(-aa, h, a)
                        assert ratio(v0, j, aa) == ratio(a, h, aa)
                    for p in (u, c):
                        if h % p == 0 or v0 % p == 0:
                            continue
                        t = ratio(aa, a, p)
                        x = ratio(j-t*i, h, p)
                        assert (a*x-v0) % p == 0
                        if p == u:
                            assert ratio(v, r*a*a, p) == ratio(x, a*i, p)
                            assert ratio(v, s*aa*aa, p) == ratio(x, a*j*t*t, p)
                        else:
                            z = ratio(u*g, k, p)
                            for w, f, rr, col in ((a, 1, r, i), (aa, t, s, j)):
                                assert ratio(v, w*w*rr, p) == ratio(x, a*f*f*col, p)
                                left = ratio((u*g)**3*w, v*v*rr, p)
                                assert left == ratio(z**3*f, a*col*x*x, p)
                assert after == original
                assert after_inverse == enlarged
                count += 1
    assert min(common, large_h, clean, inverse_only) > 0
    print("integer cross, units, Mobius, (7)-(9):", count,
          "retained", clean, "common divisor", common, "bad h", large_h,
          "retained by inverse label only", inverse_only)


def branch_test():
    # Work at primes with the three cube roots in the base field.
    # Rescale i,j by E*h. Roots live in P^1, represented by residues and p.
    total = peak = 0
    for p in (7, 13, 19, 31, 37, 43, 61):
        roots = [x for x in range(1, p) if pow(x, 3, p) == 1]
        assert len(roots) == 3
        allowed = defaultdict(set)
        for i, j in product(range(1, p), repeat=2):
            for alpha, beta in product(roots, repeat=2):
                b1 = ratio(j-alpha, i, p)
                b2 = ratio(j, i+beta, p) if (i+beta) % p else p
                label = (min(b1, b2), max(b1, b2),
                         i**2 % p if b1 == b2 else None)
                allowed[label].add((i, j))
                if b1 == b2:
                    assert b1 != p and (alpha-beta*b1) % p == 0
                elif b2 == p:
                    assert i == -beta % p and j == (alpha+i*b1) % p
                else:
                    assert i == ratio(beta*b2-alpha, b1-b2, p)
                    assert j == (alpha+i*b1) % p
                total += 1
        union = defaultdict(set)
        for label, options in allowed.items():
            assert len(options) <= 18
            for pair in options:
                union[pair].update(options)
        peak = max(peak, max(map(len, union.values())))
        assert peak <= 162
    print("branch comparisons, normalized h*E=1:", total,
          "max candidate pairs", peak)


if __name__ == "__main__":
    exponent_bounds()
    inverted_exponents()
    remote_exponents()
    exact_fourier()
    crt_scalings()
    integral_cross()
    branch_test()
