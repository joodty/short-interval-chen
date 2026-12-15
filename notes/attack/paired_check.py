"""Exact finite checks for paired.md. No spectral or asymptotic verification."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from math import gcd, lcm, prod


def sets(seq):
    return [s for j in range(len(seq) + 1) for s in combinations(seq, j)]


@lru_cache(None)
def subsets(v):
    return [(prod(s), (-1)**(len(v)-len(s))) for s in sets(v)]


def kernel(v, n):
    return prod(F(int(n % p == 0)) - F(1, p) for p in v)


def both():
    vv = sets((2, 3, 5, 7, 11))
    z = cases = 0
    for u, v in product(vv, repeat=2):
        ans = sum(a*b for x, a in subsets(u) for y, b in subsets(v) if gcd(x, y) == 1)
        assert ans == (-1)**len(v) * (u == v)
        z += 1
    for v in vv:
        for d in sets(v):
            w = tuple(p for p in v if p not in d)
            for n in (0, 1, 3, 17, 77, 110, 2310):
                t = prod(d)*n
                rhs = sum(F(a*x, prod(d)) for x, a in subsets(d) if t % x == 0)
                assert kernel(v, t) == rhs * kernel(w, n)
                cases += 1
    print("complete zero frequencies:", z, "shared-factor expansions:", cases)


def projection():
    # Artificial but exact two-target data. r0 is already removed.
    vv = sets((2, 3, 5, 7))
    count = 0
    for u, v in product(vv, repeat=2):
        for M in (1, 2, 6, 10, 105, 210):
            w1, w2 = gcd(prod(u), M), gcd(prod(v), M)
            c0 = prod(u[::2])
            b0 = prod(v[1::2])
            e1, e2 = gcd(w1, c0), gcd(w2, b0)
            e = lcm(e1, e2)
            for s1, _ in subsets(tuple(p for p in u if M % p)):
                for s2, _ in subsets(tuple(p for p in v if M % p)):
                    c, b = gcd(c0, s1), gcd(b0, s2)
                    d, a = s1//c, e*(s2//b)
                    assert a*b == e*s2 and c*d == s1
                    assert M % e == 0 and gcd(M, b*c) == 1
                    assert gcd(a*b, c*d) == gcd(s1, s2)
                    assert gcd(a*b, c*d) == 1 or M % gcd(a*b, c*d) != 0
                    assert a <= e * prod(v)//b0 and d <= prod(u)//c0
                    count += 1
    print("two-sided projections:", count)


def endpoints():
    # Units of 10^-5, common dyadic o(1) omitted.
    maxima = [-10**8]*6
    for h, k, r in product((81700, 87125, 100000), (40849, 47500, 49450),
                           (0, 4000, 8010, 10400)):
        for R in (0, r//2, r):
            lam = 100000 - R
            G = F(11265) - F(r, 4)
            sigma = k-r
            values = (81700-10-r+2-h+R, 2*sigma-lam,
                      3*(k-r)+4-2*(h-R), 200-lam+F(3, 2)*sigma+2*G,
                      2*G-F(lam, 2)+F(3, 2)*(100000-h),
                      G-F(lam, 4)+F(100000-h, 2))
            maxima = list(map(max, maxima, values))
            assert h-R-F(3, 4)*lam >= 4100
    assert maxima == [-8, -1100, -15046, -3095, -20, -4585]
    print("six affine upper bounds (1e-5 units):", *(str(x) for x in maxima))


def rosser(D, ordinary, tags):
    # tags maps a marked prime to its strict ordinary cutoff.
    entries = {}
    for p, limit in [(1, max(ordinary)+1)] + list(tags.items()):
        for s in sets(tuple(q for q in ordinary if q < limit)):
            seq = ([p] if p > 1 else []) + sorted(s, reverse=True)
            d = prod(seq)
            if d > D or any(prod(seq[:i])*seq[i-1]**2 > D
                            for i in range(2, len(seq)+1, 2)):
                continue
            assert d not in entries
            entries[d] = (tuple(seq), F((-1)**len(seq), 1+(p > 1)), p)
    total = F()
    A = {}
    for d, (s, weight, p) in entries.items():
        for v in sets(s):
            vv = prod(v)
            A[vv] = A.get(vv, F()) + weight*F(vv, d)
    for hit in sets(ordinary + tuple(tags)):
        t = prod(hit)
        q = min((a for a in ordinary if t % a == 0), default=None)
        before = after = F()
        for d, (s, weight, p) in entries.items():
            if t % d:
                continue
            before += weight
            if q is None or (p > 1 and q >= tags[p]):
                assert d == p
            elif d % q == 0:
                assert entries[d//q][1] == -weight
                continue
            elif d*q in entries:
                assert entries[d*q][1] == -weight
                continue
            else:
                assert d*q**3 > D and all(a > q for a in s)
            after += weight
        assert before == after
        prob = prod(F(1 if a in hit else a-1, a) for a in ordinary + tuple(tags))
        total += prob * before**2
    rhs = sum(coeff**2 * prod(F(a-1, a*a) for a in ordinary+tuple(tags) if v % a == 0)
              for v, coeff in A.items())
    assert rhs == total
    return len(entries), 2**(len(ordinary)+len(tags))


def diagonal():
    runs = [rosser(D, (3, 5, 7, 11, 13), {17: 12, 19: 8, 23: 5})
            for D in (23, 125, 999, 3500, 10001, 98765, 3217654, 10**10)]
    print("Rosser toy levels:", len(runs), "supported denominators:", sum(x for x, _ in runs),
          "hit sets:", sum(y for _, y in runs))


if __name__ == "__main__":
    both()
    projection()
    endpoints()
    diagonal()
