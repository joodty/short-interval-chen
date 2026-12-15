"""Finite checks for rough.md. Run with Python 3.9+ and assertions on."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod


def subsets(seq):
    for k in range(len(seq)+1):
        yield from combinations(seq, k)


def first_fail(seq, level, parity):
    prefix = 1
    for i, p in enumerate(seq, 1):
        prefix *= p
        if prefix >= level or (i % 2 == parity and prefix*p*p >= level):
            assert level <= prefix*p*p and prefix < level*p
            return seq[:i]
    return ()


def weight(seq, level, parity):
    # Independently use the total size and original parity tests.
    if prod(seq) >= level:
        return 0
    valid = all(prod(seq[:i])*p*p < level for i, p in enumerate(seq, 1)
                if i % 2 == parity)
    return (-1)**len(seq) if valid else 0


def polynomial(seq):
    # Monomials indexed by squarefree k correspond to k^(i xi).
    size = prod(seq)
    for part in subsets(seq):
        yield prod(part), F((-1)**(len(seq)-len(part)), size)


def check_prefixes(primes, level, parity):
    full = defaultdict(F)
    passed = defaultdict(F)
    fails = set()
    for seq in subsets(primes):
        fail = first_fail(seq, level, parity)
        lam = weight(seq, level, parity)
        assert bool(lam) == (not fail)
        if fail:
            fails.add(fail)
        for k, c in polynomial(seq):
            full[k] += c
        if lam:
            for part in subsets(seq):
                passed[prod(part)] += F(lam*(-1)**len(part), prod(seq))
    mixed = 0
    for front in fails:
        tail = tuple(q for q in primes if q < front[-1])
        for chosen in subsets(front):
            colors = tuple(int(p in chosen) for p in front)
            if 0 in colors and 1 in colors:
                j = next(i for i in range(1, len(front))
                         if colors[i] != colors[i-1])
                assert all(c == colors[0] for c in colors[:j])
                assert colors[j] + colors[j-1] == 1
                mixed += 1
        for u, x in polynomial(front):
            for subset in subsets(tail):
                for v, y in polynomial(subset):
                    full[u*v] -= x*y
    assert all(full[k] == passed[k] for k in set(full) | set(passed))
    return len(fails), mixed


def C(small, level, parity, A):
    return sum(F(weight(b, level, parity), prod(b)) *
               sum((-1)**len(k) for k in subsets(b) if prod(k) <= A)
               for b in subsets(small))


def K(seq, t):
    return prod(F(int(t % q == 0)) - F(1, q) for q in seq)


def check_projection(primes, D, L, t, parity):
    # A finite Rosser row. Small and large sets meet at the cutoff 11.
    small = tuple(q for q in primes if q < 11)
    large = tuple(q for q in primes if q >= 11)
    assert all(t % q for q in small)
    total = low = F(0)
    for seq in subsets(primes):
        c = weight(seq, D+1, parity)
        if not c:
            continue
        if t % prod(seq) == 0:
            total += c
        low += c * sum(F(prod(v), prod(seq))*K(v, t)
                       for v in subsets(seq) if prod(v) <= L)
    projected = high = F(0)
    for r in subsets(large):
        c = weight(r, D+1, parity)
        if not c:
            continue
        E = D//prod(r)+1
        next_parity = (parity+len(r)) % 2
        for u in subsets(r):
            if prod(u) > L:
                continue
            projected += (c * F(prod(u), prod(r)) * K(u, t) *
                          C(small, E, next_parity, L//prod(u)))
    assert low == projected
    for seq in subsets(primes):
        c = weight(seq, D+1, parity)
        if c:
            high += c * sum(F(prod(v), prod(seq))*K(v, t)
                            for v in subsets(seq) if prod(v) > L)
    assert total-high == projected


def run():
    assert __debug__
    prefixes = mixed = projections = 0
    for primes in ((19, 17, 13, 11, 7, 5, 3), (19, 13, 7, 3)):
        levels = {2, 3, 5, 8, 17, 31, 1400, 30000, 2500000, 10**10}
        for seq in subsets(primes):
            if not seq:
                continue
            threshold = prod(seq)*seq[-1]**2
            levels.update((threshold, threshold+1))
        for parity in (0, 1):
            for E in sorted(levels):
                f, m = check_prefixes(primes, E, parity)
                prefixes += f
                mixed += m
            for D in (130, 1377, 30000):
                for L in (1, 13, 33, D//4):
                    for t in (1, 11, 13*17, 19*13*13):
                        check_projection(primes, D, L, t, parity)
                        projections += 1
    assert 995*9720 > 9660*1000 > 9630*1000 > 9600*1000
    assert 2*498000-871250 == 124750
    assert 200000+30 < 750000+30 < 817000
    assert max(10+3-5, 10+1)+1 == 12
    assert 2*(12+4)+4+6 == 42
    print("first failures", prefixes, "mixed colorings", mixed,
          "projection tests", projections)
    print("mean margin (millionths)", F(995*9720, 1000)-9660)


if __name__ == "__main__":
    run()
