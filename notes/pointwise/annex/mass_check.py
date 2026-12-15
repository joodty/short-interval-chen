"""Exact local and finite-dimensional checks for mass.md."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def subsets(s):
    return [x for j in range(len(s)+1) for x in combinations(s, j)]


def variance():
    pp = (3, 5, 7, 11, 13, 17)
    sets = subsets(pp)
    experiments = 0
    for D in (40, 500, 10000, 10000000):
        c = {}
        for v in sets:
            if sum(p >= 13 for p in v) > 1:
                continue
            seq = sorted(v, reverse=True)
            if prod(v) > D or any(prod(seq[:i])*seq[i-1]**2 > D
                                   for i in range(2, len(v)+1, 2)):
                continue
            c[prod(v)] = F((-1)**len(v), 2 if v and max(v) >= 13 else 1)
        A = {prod(v): sum(w*F(prod(v), d) for d, w in c.items() if d % prod(v) == 0)
             for v in sets}
        total = F()
        for v in sets:
            h = prod(v)
            rest = tuple(q for q in pp if q not in v)
            e2 = F()
            for hit in subsets(rest):
                t = prod(hit)
                val = sum(w for d, w in c.items() if d % h == 0 and h*t % d == 0)
                diff = F()
                for part in subsets(v):
                    val_g = sum(w for d, w in c.items() if t*prod(part) % d == 0)
                    assert val_g <= 1
                    diff += (-1)**(len(v)-len(part))*val_g
                assert val == diff
                e2 += val**2*prod(F(1 if p in hit else p-1, p) for p in rest)
                experiments += 1
            assert e2 == sum(A[h*prod(s)]**2 * prod(F(q-1, q*q) for q in s)
                             for s in subsets(rest))
            total += e2/h**2
        assert total == sum(F(x*x,v) for v, x in A.items())
    print("conditioned Rosser differences:", experiments, "weighted identities:", len(sets)*4)


def independent():
    # Check the conditional laws q|N and q not dividing N, and the two Gram bounds.
    tests = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for N in range(p):
            if N:
                for hit in (0, 1):
                    data = [m for m in range(p) if int(m == N) == hit]
                    assert F(data.count(0), len(data)) == (0 if hit else F(1, p-1))
            else:
                assert F(sum(int(m == 0) for m in range(p)), p) == F(1, p)
            tests += 1
        for rate in (F(1, p), F(1, p-1)):
            a = rate-F(1, p)
            b = rate*F((p-1)**2, p*p)+(1-rate)*F(1, p*p)
            assert 0 <= a <= F(1, p*(p-1))
            assert p*b <= 1
    print("prime conditional laws:", tests)


def signal():
    assert 2*40849+F(4, 10) < 81700
    assert 2*37124+F(4, 10) < 87125
    assert 2*49800-87125 == 12475
    # Compare a finite collection of signed signals with both versions of Cauchy.
    fields = (-9, -4, -1, 0, 3, 6)
    weight = (2, 3, 4, 5, 6, 7)
    count = 0
    for cut in product((F(0), F(1, 2), F(1)), repeat=len(fields)):
        mass = sum(z*(1-u) for z, u in zip(weight, cut))
        loss = sum(z*(1-u)*x for z, u, x in zip(weight, cut, fields))
        assert max(loss, 0)**2 <= mass*sum(z*max(0,x)**2 for z,x in zip(weight, fields))
        count += 1
    print("one-sided losses:", count)


if __name__ == "__main__":
    variance()
    independent()
    signal()
