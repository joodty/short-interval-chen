"""Finite checks for divisor.md. Python 3.9+, standard library, no file I/O."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod


@lru_cache(None)
def factors(n):
    assert n > 0
    p, out = 2, []
    while p*p <= n:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    if n > 1:
        out.append(n)
    return tuple(out)


@lru_cache(None)
def divisors(n):
    result = {1}
    for p in factors(n):
        result.update([p*d for d in result])
    return tuple(sorted(result))


def mu(n):
    ps = factors(n)
    return (-1)**len(ps) if len(ps) == len(set(ps)) else 0


def constants():
    delta, ell = F(".498"), F(".37124")
    upper = (delta*ell - ell**2/2)/4
    assert upper == F(".0289919878")
    assert upper < F(".0291") and 4*upper < F(".116")
    assert 1024*upper < F("29.8")
    for c, rhs, numbers in (
        (".0291", (".0047", ".0046", ".0095"), (".1615", ".158", ".3264")),
        ("29.8", (".0047", ".0046", ".0095"), (".0001577", ".000154", ".0003187")),
    ):
        for val, bound in zip(numbers, rhs):
            assert F(c)*F(val) < F(bound)
    for k in (3, 11):
        for r in range(301):
            assert (2**k)**(r//k)*2**(k-1) >= 2**r
    assert F(1, 11) < F(".1") and F(1, 3) < ell
    # e < 2.72 from the series through 6! with the remaining geometric tail.
    from math import factorial
    assert sum(F(1, factorial(k)) for k in range(7))+F(8, 7*factorial(7)) < F("2.72")
    assert (ell*F(5, 2))**2 * F("2.72")**5 < F("3.4")**4
    assert F("3.4")*1024 < 3482
    print("harmonic coefficient", upper, "budget comparisons passed")


# A small arithmetic model. Only the finite identities are tested here.
N, D, L = 8000, 1201, 491
Y, anchors = 13, (7, 11)
M = L//max(anchors)


def coeff(n):
    if not mu(n) or gcd(n, N) != 1:
        return F(0)
    ps = sorted(factors(n), reverse=True)
    if ps and ps[0] >= Y:
        mark = ps.pop(0)
        if mark > 73 or (ps and ps[0] >= Y):
            return F(0)
        pref, checked = mark, 1
        sign = F(mu(n), 2)
    else:
        pref, checked = 1, 0
        sign = F(mu(n))
    for j, p in enumerate(ps, 1):
        pref *= p
        if j % 2 == checked and pref*p*p > D:
            return F(0)
    return sign


def moebius_check():
    full = {n: coeff(n) for n in range(1, D+1) if coeff(n)}
    spectral = defaultdict(F)
    for n, c in full.items():
        for v in divisors(n):
            spectral[v] += c*F(v, n)
    low = defaultdict(F)
    for v, av in spectral.items():
        if v <= L:
            for d in divisors(v):
                low[d] += av*F(mu(v//d), v//d)
    for d in range(1, L+1):
        nested = sum(full.get(d*j, 0)*F(1, j) *
                     sum(mu(b) for b in divisors(j) if b*d <= L)
                     for j in range(1, D//d+1))
        assert low[d] == nested
    def kernel(v, t):
        return prod(F(int(t % p == 0))-F(1, p) for p in factors(v))
    for t in range(1, N):
        g = sum(full.get(d, 0) for d in divisors(t))
        assert g <= 1
        if t < 201:
            f = sum(av*kernel(v, t) for v, av in spectral.items() if v > L)
            assert f + sum(low.get(d, 0) for d in divisors(t)) == g
    print("toy support", len(full), "G <= 1 through", N-1,
          "Möbius coefficients", L)


def compare():
    primes = [p for p in range(1980, 3600) if factors(p) == (p,)]
    rough = [p for p in primes if min(factors(N-p)) >= Y]
    weights = {p: F(1+p % 17, 18) for p in primes}
    deleted = {p: weights[p]*F(1+p % 5, 5) if p in rough else 0 for p in primes}
    reduced = {p: weights[p]-deleted[p] for p in primes}
    parents = [d for d in range(2, M+1)
               if mu(d) and gcd(d, N) == 1 and min(factors(d)) >= Y]
    assert len({q*d for q in anchors for d in parents}) == len(anchors)*len(parents)
    h = sum(F(1, q-1) for q in anchors)

    def local(b, a, row):
        assert gcd(a, b) == 1
        parent = [p for p in primes if (p-a) % b == 0]
        val = sum(row[p] for p in parent)
        return val - sum(row[p] for p in parent for q in anchors if (p-N) % q == 0)/h

    for b, a in [(3, 1), (3, 2)] + [(d, N) for d in parents]:
        assert local(b, a, weights)-local(b, a, reduced) == sum(
            deleted[p] for p in primes if (p-a) % b == 0)
    signatures = defaultdict(set)
    for c in (1, 7, 2047):
        def test(row, a):
            return 2*local(3, a, row) + sum(
                c**len(factors(d))*local(d, N, row) for d in parents)
        expected = F(0)
        for p in rough:
            t = prod(a for a in set(factors(N-p)) if N % a)
            ds = [d for d in divisors(t) if d <= M]
            tail = [d for d in divisors(t) if M < d <= L]
            assert all(d//max(factors(d)) in ds for d in tail)
            assert len(tail) <= len(factors(t))*len(ds)
            score = sum(c**len(factors(d)) for d in ds)
            expected += deleted[p]*score
            if c == 1:
                signatures[p % 3].add(score)
        values = [test(weights, a)-test(reduced, a) for a in (1, 2)]
        assert expected == sum(values)/2
        assert expected <= max(map(abs, values))
    assert any(len(s) > 1 for s in signatures.values())
    print("nested comparisons", len(primes), "primes,", len(rough),
          "rough points, same-class deletion scores", sorted(map(sorted, signatures.values())))


def truncated_moment():
    # Exact least-common-multiple and common-divisor forms at s = 2.
    for k in (1, 2, 7, 30, 60):
        left = sum(F(mu(a)*mu(b)*gcd(a, b)**2, (a*b)**2)
                   for a in range(1, k+1) for b in range(1, k+1))
        right = F(0)
        for g in range(1, k+1):
            jordan = sum(mu(g//a)*a*a for a in divisors(g))
            inner = sum(F(mu(a), a*a) for a in range(1, k//g+1) if gcd(a, g) == 1)
            right += F(mu(g)**2*jordan, g**4)*inner**2
        assert left == right
    print("truncated second moment: 5 exact lcm checks")


if __name__ == "__main__":
    assert __debug__
    constants()
    moebius_check()
    compare()
    truncated_moment()
