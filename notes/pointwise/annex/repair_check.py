"""Exact finite checks for repair.md. Python 3.9+, no file output."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod


def windows():
    # Exponents are in millionths, except for the squared-root comparisons.
    x0 = (498100 - 371100) // 4
    assert x0 == 31750
    assert 371300 - 2 * 95000 == 181300 > 95000
    assert 371100 + 30 == 371130 < 371240 < 371240 + 30 < 371300
    assert 498000 + 2 * 30 + 1 < 871250
    assert 2 * 371240 < 871250
    assert 2 * 437400 < 10**6
    assert 2 * (498000 + 30 + 437400) == 1871250 - 390
    assert (1871250 - 2 * (498000 + 30 + 437400)) // 2 == 195
    assert 2 * (195 - 50) > 200
    assert 371240 + 30 + 64355 == 871250 // 2
    assert 371300 + x0 - 371240 - 30 == 2 * 15890
    assert 371240 < 871250 - 500000
    assert F("13.4") * F("1.68") * F(".000432714") > F(".00974")
    assert F(".00974") > F(".00970") > F(".0096")
    print("rates (F, G, Markov exception saving) in millionths:", 195, 15890, 200)


def pointwise():
    # S in [i/Q,(i+1)/Q], T<=1-i/Q. All products put over 2 Q^3.
    Q = 100000
    width, mark, xmin = 6325, 6610, 3175
    positive = negative = 0
    for i in range(Q):
        s, t = i + 1, Q - i
        pos = t * s * max(0, s - xmin) + 2 * width * mark * s + width**2 * t
        neg = mark * s**2 + 2 * width * s * t + mark * width**2
        positive = max(positive, pos)
        negative = max(negative, neg)
    pos = F(134 * positive, 20 * Q**3)
    neg = F(134 * negative, 20 * Q**3)
    assert pos < F(".9921") and neg < F(".4447")
    assert 1 - neg > F(".55") and 1 + pos < F("1.993")
    print("pointwise interval bounds for G before o(1):", -neg, pos)


def subsets(primes):
    for k in range(len(primes)+1):
        yield from combinations(primes, k)


def kernel(primes, t):
    return F(prod((q if t % q == 0 else 0)-1 for q in primes), prod(primes))


def kernels():
    reductions = projection = folds = 0
    for ps in combinations((3, 5, 7, 11, 13), 3):
        s = prod(ps)
        divs = tuple((prod(sub), (-1)**(len(ps)-len(sub))) for sub in subsets(ps))
        for t in range(s):
            value = F(sum(mu*b for b, mu in divs if t % b == 0), s)
            assert value == kernel(ps, t)
            projection += 1
        for d in list(range(1, 81)) + [s, 3*s]:
            g = gcd(s, d)
            v = s // g
            mult = prod(q-1 for q in ps if g % q == 0)
            image = Counter((u * (d//g)) % v for u in range(s) if gcd(u, s) == 1)
            assert image == Counter({u: mult for u in range(v) if gcd(u, v) == 1})
            reductions += 1
            for t in (-9, -1, 0, 1, 14):
                free = tuple(q for q in ps if g % q)
                assert kernel(ps, d*t) == F(mult, g)*kernel(free, t)
                folds += 1
    print("kernel projections, reduced frequencies, moving-class folds:",
          projection, reductions, folds)


def unit_model():
    # N coprime to the three kernel primes here. The exact finite expectation
    # retains a small term when s does not divide d, not an exact zero.
    ps = (3, 5, 7, 11, 13)
    core = (7, 11, 13)
    s = prod(core)
    period = prod(ps)
    units = [p for p in range(period) if gcd(p, period) == 1]
    checked = 0
    for n in (2, 6, 10, 30):
        values = [(n-p, kernel(core, n-p)) for p in units if gcd(n-p, 15) == 1]
        vy = prod(F(q-2, q-1) for q in ps[:2] if n % q)
        for mod in subsets(core):
            d = prod(mod)
            actual = sum(v for t, v in values if t % d == 0) / len(units)
            expected = vy * prod(F(1, q) if d % q == 0 else F(1, q*(q-1))
                                 for q in core)
            assert actual == expected
            if d == s:
                assert actual == F(vy, s)
            checked += 1
    print("exact CRT tests on unit residues:", checked)


def rough_tails():
    count = 0
    for n in (2, 6, 30, 70):
        for level in (126, 1332, 4914, 50000, 2000000):
            ps = tuple(p for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
                       if n % p and p**3 < level)
            for Y in (3, 5, 7, 11, 18):
                left = prod(F(p-2, p-1) for p in ps if p < Y)
                total = F(0)
                for row in subsets(tuple(p for p in reversed(ps) if p >= Y)):
                    if all(prod(row[:j])*row[j-1]**2 < level
                           for j in range(1, len(row)+1, 2)):
                        total += F((-1)**len(row), prod(p-1 for p in row))
                assert left * total >= prod(F(p-2, p-1) for p in ps)
                count += 1
    print("upper tails with small primes removed:", count)


if __name__ == "__main__":
    assert __debug__
    windows()
    pointwise()
    kernels()
    unit_model()
    rough_tails()
