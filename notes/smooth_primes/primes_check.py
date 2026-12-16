# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Finite checks for primes.md. Rational arithmetic, no primality heuristics."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod


def subsets(values):
    for length in range(len(values)+1):
        yield from combinations(values, length)


def check():
    factors = (2, 3, 5, 7, 11)
    moduli = {prod(s): s for s in subsets(factors)}
    tested = 0
    for a in (0, 1, -1, 17, 10**90+23, -(10**105+111)):
        allowed = [d for d in moduli if gcd(a, d) == 1]
        phi = {d: prod(p-1 for p in moduli[d]) for d in moduli}
        mu = {d: (-1)**len(moduli[d]) for d in moduli}
        for n in (*range(1, 80), a, a+2310):
            C, D = {}, {}
            for d in allowed:
                g = F(1)
                for p in moduli[d]:
                    g *= int(n % p == a % p) - F(1, p)
                C[d] = g - F(1, d*phi[d])
                D[d] = int(n % d == a % d) - F(1, phi[d])
                divisors = [prod(s) for s in subsets(moduli[d])]
                if d*D[d] != sum(b*C[b] for b in divisors):
                    raise ArithmeticError("forward", a, n, d)
                if d*C[d] != sum(mu[d//b]*b*D[b] for b in divisors):
                    raise ArithmeticError("inverse", a, n, d)
                if not d % 2 and n % 2 and D[d] != D[d//2]:
                    raise ArithmeticError("odd reduction", a, n, d)
                tested += 1
    print("primitive kernel and inverse checks", tested)


if __name__ == "__main__":
    check()
