"""Upper Darboux sums and a finite Rosser projection. Python 3.9+, integers only."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod

Q = 100000
H = 10000
ONE = 10**60


def ceil(a, b):
    return (a + b - 1) // b


def table(k=23):
    # t*rho(t) = integral of rho from t-1 to t. Use left endpoints.
    values = [ONE] * (H+1)
    window = H * ONE
    for n in range(H+1, k*H+1):
        upper = ceil(window, n)
        values.append(upper)
        window += upper - values[n-H]
    return values


RHO = table()


def density(d, b):
    # Scaled by ONE, d and b are in units of 1/Q.
    assert d >= 3*b
    return ceil(4 * Q * RHO[(d-b)*H//b], d)


def smooth(b, far, step=2):
    L, D, h, x = (37124,49800,87125,Q) if far else (40849,49450,81700,81700)
    g = D - L
    assert b <= g
    if 3*b <= g:
        return ceil((h-D+2*x)*g*density(L,b), (h-D)*b)

    def price(lo, hi):
        return ceil(2*x*density(D-hi,b), h-D+lo)

    # J_1 in [low, high], J_2 in [0, two].
    low = high = two = log_upper = 0
    cost = price(0, 0)
    points = sorted(set(range(b, g, step)) | {i for i in (2*b,9500,g) if b < i <= g})
    assert points[-1] == g and 9500+b > g and 2*g < D
    for t, v in zip(points, points[1:]):
        scale = 1 if t < 9500 else 2
        single = ceil(ONE*(v-t), t*scale)
        high += single
        low += ONE*(v-t)//(v*scale)
        pair = 0
        if t >= 2*b:
            log_upper += ceil(ONE*(v-t), t-b)
            pair = ceil(log_upper*(v-t), t)
            two += pair
        cost += ceil((single+pair)*price(t,v), ONE)
    m = max(abs(ONE-high), abs(ONE-low+two))
    return cost + ceil(m*density(L,b), ONE)


def recursive_bound(r, margin):
    # All nonempty prefixes. The cutoff is at least margin/r.
    # 1 + 2 log(.346/.095) < 4, 1 + 2x/(h-delta) < 6.4.
    mass = F(9500*r, margin)**2 * 4
    return mass*F(64,10)*F(12700*r, margin)*F(4*Q,margin)*F(RHO[(r-1)*H],ONE)


def display(value):
    assert value > 0
    k = 0
    while value < 1:
        value *= 10
        k += 1
    n = ceil(value.numerator*100000, value.denominator)
    return f"{n//100000}.{n%100000:05}e-{k}"


def parts(seq):
    return [part for k in range(len(seq)+1) for part in combinations(seq, k)]


def weight(seq, level, upper):
    d = 1
    for j, p in enumerate(sorted(seq, reverse=True), 1):
        d *= p
        if (j % 2 == int(upper)) and d*p*p >= level:
            return 0
    assert d < level
    return (-1)**len(seq)


def finite_check():
    # Y=18. Markers 37 and 41. n, d, etc. are represented by prime tuples.
    small = (3,5,7,11,13,17)
    large = (19,23,29,31,37,41)
    D, L = 12000000, 245000
    assert 18**3*max(large) < L

    def original(n):
        markers = sum(p >= 37 for p in n)
        if markers > 1:
            return 0
        return F(weight(n,D+1,False), 1+markers)

    count = high = skipped = 0
    for s in [()] + [(p,) for p in large]:
        coeff = {}
        full = {}
        for j in parts([p for p in large if p not in s]):
            prefix = s+j
            c = original(prefix)
            if not c:
                continue
            if prod(j)*L >= D:
                for d in parts(small):
                    if original(prefix+d):
                        assert prod(s+d) <= L
                skipped += 1
                continue
            upper = len(prefix) % 2 == 1
            E = D//prod(prefix)+1
            assert E > 18**3
            for d in parts(small):
                cn = original(prefix+d)
                assert cn == c*weight(d,E,upper)
                full[d] = full.get(d,0) + cn/prod(j)
                for k in parts(d):
                    coeff[k] = coeff.get(k,0) + cn*prod(s+k)/prod(prefix+d)
            for hits in parts(small):
                a = sum(weight(d,E,False) for d in parts(hits))
                b = sum(weight(d,E,True) for d in parts(hits))
                assert a <= int(not hits) <= b

        high += sum(prod(s+k)>L and c != 0 for k,c in coeff.items())
        for hits in parts(small+s):
            def kernel(sub):
                return prod(F(int(p in hits)*p-1,p) for p in sub)
            lhs = sum(c*kernel(s+k) for k,c in coeff.items() if prod(s+k)>L)
            rhs = kernel(s)*sum(c for d,c in full.items() if set(d)<=set(hits))
            rhs -= sum(c*kernel(s+k) for k,c in coeff.items() if prod(s+k)<=L)
            assert lhs == rhs
            count += 1
    assert high and skipped
    print("finite identity:", count, "patterns,", high, "high coefficients,", skipped, "deleted prefixes")


def main():
    finite_check()
    for b, near, far in [
        (2100, "7e-24", "3e-20"),
        (3500, "1.7e-11", "2.9e-8"),
        (5000, ".0000061", ".000042"),
        (5500, ".000072", ".000352"),
        (6000, ".000502", ".00199"),
    ]:
        values = [F(smooth(b,side), ONE) for side in (False,True)]
        assert all(v < F(limit) for v, limit in zip(values,(near,far)))
        print("cutoff", b, *(display(v) for v in values))
    assert sum(F(3,2)**i/factorial(i) for i in range(5)) > F(346,95)
    for r, margin in [(18,100),(20,100)]:
        a = recursive_bound(r,margin)
        print("all nonempty prefixes",r,margin,display(a))
        assert a < F("1.1e-8" if r == 18 else "2.2e-12")
    narrow = F(8*6*2**23,1)/F(".024") * F(2,20434)**23/factorial(23)
    print("23-prime box", display(narrow))
    assert narrow < F("1e-103")


if __name__ == "__main__":
    main()
