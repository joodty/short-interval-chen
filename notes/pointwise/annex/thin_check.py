"""Exact identities behind the sparse-deletion stress test."""
from itertools import combinations
from fractions import Fraction as F
from math import prod


def parts(a):
    return [u for i in range(len(a)+1) for u in combinations(a, i)]


def K(v, t):
    return prod(F(int(t % p == 0)) - F(1, p) for p in v)


def main():
    assert F(".37110") + F(".00003") < F(".37124")
    assert F(".498") + F(".43740") + F(".00003") < 1
    assert F(".995") * F(".00972") > F(".0096")
    primes = (3, 5, 7, 11)
    big = (13,)
    count = 0
    # Independent hit sets encode the complete CRT period, including overlaps.
    for j in parts(primes):
        for small in parts((3, 5, 7)):
            mean = F()
            for hit in parts(primes+big):
                t = prod(hit)
                J = int(all(t % p for p in small))
                inc = sum((-1)**len(a) for a in parts(small) if t % prod(a) == 0)
                assert J == inc
                val = sum(F(prod(b), prod(j))*K(b, t) for b in parts(j))
                assert val == int(t % prod(j) == 0)
                prob = prod(F(1 if p in hit else p-1, p) for p in primes+big)
                mean += prob * J * val * int(t % 13 == 0) * K(big, t)
                count += 1
            rhs = F(12, 13**2 * prod(j))*prod(F(p-1, p) for p in small)
            assert mean == (0 if set(j) & set(small) else rhs)
    print("sparse deletion, exact CRT and divisor collapses:", count)


if __name__ == "__main__":
    main()
