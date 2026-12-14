"""Small finite tests for Chen-20261214-PulseConductors.md. Standard library only."""
from itertools import product, combinations
from math import gcd, prod, lcm
from random import Random


def local_check():
    total = 0
    for p in (2, 3, 5, 7, 11):
        for n in range(1, p):
            for i, j, g, h in product(range(p), repeat=4):
                slopes = (j, j+h, j, j+h)
                factors = (i, i, i+g, i+g)
                hits = [(n-u*v) % p == 0 for u, v in zip(factors, slopes)]
                w = sum(hits) >= 2
                k = j+h
                if w:
                    assert g*h*(n*h+g*j*k)*(n*h-g*j*k) % p == 0
                if sum(hits) >= 3:
                    assert g % p == h % p == 0
                for subset in SUBSETS:
                    r = len(subset)
                    t = sum(hits[a] for a in subset)
                    unique_slope = r == 1 and slopes[subset[0]] % p == 0
                    bad_power = r if r >= 2 or unique_slope else 0
                    assert bad_power+4*(t-r) <= 4*int(w)
                    assert bad_power+2*(t-r) <= 2*(int(w)+int(g == h == 0))
                    if not w and not any(hits) and j*k % p:
                        assert bad_power+2*(t-r) <= -2
                    total += 1
    print("local exponent and determinant tests", total)


def conductor_check():
    rng = Random(817)
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    squarefree = [prod(s) for n in range(1, 4) for s in combinations(primes, n)]
    units = {q: tuple(x for x in range(1, q) if gcd(q, x) == 1) for q in squarefree}
    tests = 25000
    for _ in range(tests):
        j = rng.randrange(1, 1000)
        h = rng.randrange(1, 100)
        v = (j, j+h, j, j+h)
        r = rng.choices(squarefree, k=4)
        a = [rng.choice(units[q]) for q in r]
        modulus = lcm(*r)
        row = sum(t*s*(modulus//q) for t,s,q in zip(v,a,r))
        bilinear = sum(s*(modulus//q) for s,q in zip(a,r))
        row_d = modulus//gcd(modulus, row)
        bilinear_d = modulus//gcd(modulus, bilinear)
        exceptional = 1
        repeated = 1
        for p in primes:
            ids = [i for i in range(4) if r[i] % p == 0]
            if len(ids) >= 2:
                exceptional *= p**len(ids)
                repeated *= p**len(ids)
            elif ids and v[ids[0]] % p == 0:
                exceptional *= p
        assert exceptional % repeated == 0
        assert j*(j+h) % (exceptional//repeated) == 0
        assert row_d % (prod(r)//exceptional) == 0
        assert bilinear_d % (prod(r)//repeated) == 0
    print("four rational frequencies", tests)


def corner_check():
    rng = Random(49)
    trials = 0
    for length in (6, 9, 13, 17):
        I = range(1, length+1)
        x = {(i,j): rng.randint(-3, 4) if 9 < i*j <= 4*length else 0
             for i in I for j in I}
        def a(i,j):
            return x.get((i,j), 0)
        for h in range(1, length+1):
            f = lambda i,j: a(i,j)*a(i,j+h)
            diag = sum(f(i,j)**2 for i in I for j in I)
            assert diag <= sum(a(i,j)**4 for i in I for j in I)
            C = {g: sum(f(i,j)*f(i+g,j) for i in I for j in I)
                 for g in range(1, length+1)}
            for _ in range(11):
                S = rng.sample(range(length+1), rng.randint(2, length+1))
                moving = sum(sum(f(i-t,j) for t in S)**2
                             for i in range(1,2*length+1) for j in I)
                apart = sum(C[abs(k-l)] for k in S for l in S if k != l)
                assert moving == apart+len(S)*diag
                trials += 1
    print("signed corner and diagonal identities", trials)


SUBSETS = tuple(s for r in range(1, 5) for s in combinations(range(4), r))
if __name__ == "__main__":
    local_check()
    conductor_check()
    corner_check()
