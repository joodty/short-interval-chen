"""Finite exact arithmetic in variance.md. No spectral or asymptotic test."""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm, prod


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)


@lru_cache(None)
def primes(n):
    return tuple(p for p in divisors(n) if len(divisors(p)) == 2)


def mu(n):
    return 0 if any(n % (p*p) == 0 for p in primes(n)) else (-1)**len(primes(n))


def multiplicity(q, left, right):
    """Number of multiples of q in (left,right]."""
    return right//q - left//q


def check_divisor_pairs():
    tests = nonsquare_g = nonsquare_d = overlap = 0
    windows = [(0, 1), (1, 101), (71, 71), (72, 144), (222, 1001)]
    for a in range(1, 65):
        for b in range(1, 65):
            h = gcd(a, b)
            terms = []
            for g in divisors(h):
                x, y = a//g, b//g
                for d in divisors(gcd(x, y)):
                    i, j = x//d, y//d
                    q = g*d*d*i*j
                    assert q == a*b//g
                    terms.append((mu(d), q))
                    nonsquare_g += mu(g) == 0
                    nonsquare_d += mu(d) == 0
                    overlap += gcd(g, d) > 1 and mu(d) != 0
            assert sum(F(m, q) for m, q in terms) == F(1, lcm(a, b))
            for left, right in windows:
                total = sum(m*multiplicity(q, left, right) for m, q in terms)
                assert total == multiplicity(lcm(a, b), left, right)
                tests += 1
    assert min(nonsquare_g, nonsquare_d, overlap) > 0
    print("lcm checks, repeated g, repeated d, non-coprime g and d:",
          tests, nonsquare_g, nonsquare_d, overlap)


def check_grouping():
    # Enumerate g,d,i,j directly in (2) with signed weights. In particular,
    # neither g nor i,j is required to be squarefree.
    bound = 60
    a = {i: (19*i*i+4) % 13 - 6 for i in range(1, bound+1)}
    b = {i: (7*i+11) % 17 - 8 for i in range(1, bound+1)}
    grouped = {}
    for g in range(1, bound+1):
        for d in range(1, bound//g+1):
            for i in range(1, bound//(g*d)+1):
                for j in range(1, bound//(g*d)+1):
                    q = g*d*d*i*j
                    grouped[q] = grouped.get(q, 0)+mu(d)*a[g*d*i]*b[g*d*j]
    direct = {}
    for i, ai in a.items():
        for j, bj in b.items():
            q = lcm(i, j)
            direct[q] = direct.get(q, 0)+ai*bj
    assert all(direct.get(q, 0) == grouped.get(q, 0) for q in direct.keys() | grouped.keys())
    density = sum(F(c, q) for q, c in grouped.items())
    for left, right in [(0, 120), (999, 1003), (2, 5000)]:
        actual = sum(sum(ai for i, ai in a.items() if n % i == 0)
                     * sum(bj for j, bj in b.items() if n % j == 0)
                     for n in range(left+1, right+1))
        diff = sum(c*(multiplicity(q, left, right)-F(right-left, q))
                   for q, c in grouped.items())
        assert diff == actual-(right-left)*density
    print("signed grouping, nonzero period coefficients:", sum(c != 0 for c in grouped.values()))


def check_kernels():
    base = 2*3*5*7*11
    labels = divisors(base)
    numerator = {v: [prod(p*(n % p == 0)-1 for p in primes(v)) for n in range(base)]
                 for v in labels}
    count = 0
    for v in labels:
        for w in labels:
            q = lcm(v, w)
            actual = sum(numerator[v][n]*numerator[w][n] for n in range(q))
            phi = prod(p-1 for p in primes(v))
            target = F(phi, v*v) if v == w else 0
            assert F(actual, q*v*w) == target
            expanded = sum(F(mu(v//a)*mu(w//b)*a*b, v*w*lcm(a, b))
                           for a in divisors(v) for b in divisors(w))
            assert expanded == target
            count += 1
    print("centered kernel complete periods:", count)


def check_exponents():
    z = F(".498")
    h = F(".817")
    eps = F(".0001")
    short = F(".19")
    cutoff = F(".184")
    length = F(".0039")
    low = F(".001")
    loss = F(".001")
    bound = 96
    assert z+short == F(".688") < h
    assert 1-2*z > length
    assert short > cutoff and cutoff+h-1-eps == F(".0009")
    assert length*(F(3, 2)+F(bound, 2)) > cutoff
    assert length-low > 0
    for m in range(bound+1):
        # m=0 uses the original frequency lower bound, with no differencing.
        min_exp = low if m == 0 else length*(1-m*loss)
        assert min_exp >= low
        assert min(length/4, min_exp/2) >= F(".0005")
    delta = min(length/4, low/2)
    for _ in range(bound):
        delta = min(delta, loss*length)/2
    chosen = F(1, 10**6*2**bound)
    assert min(eps, h-z-short, length-low, delta) > chosen
    print("Mellin and differencing margins checked through m =", bound)


if __name__ == "__main__":
    check_divisor_pairs()
    check_grouping()
    check_kernels()
    check_exponents()
