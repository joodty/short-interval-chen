"""Exhaustive small integer tests. Python 3.9+, no file I/O."""

from itertools import product
from math import gcd, isqrt, prod


def check(ok, *data):
    if not ok:
        raise ArithmeticError(data)


LIMIT = 1200
DIV = [[] for _ in range(LIMIT + 1)]
for d in range(1, LIMIT + 1):
    for n in range(d, LIMIT + 1, d):
        DIV[n].append(d)


def primes_descending(n):
    factors = []
    while n > 1:
        p = DIV[n][1]
        factors.append(p)
        n //= p
    return factors[::-1]


def balance():
    total = possible = filled = exact = repeated = equal_prime = 0
    upper_edge = lower_edge = cross = 0
    for m in range(2, LIMIT + 1):
        primes = primes_descending(m)
        for z in range(2, 14):
            small = [p for p in primes if p <= z]
            large = [p for p in primes if p > z]
            s = prod(small)
            for d in range(1, isqrt(m // z) + 1):
                total += 1
                direct = [b for b in DIV[m] if b >= d and m // b >= d]
                candidates = [b for b in DIV[prod(large)] if b * d <= m and b * s >= d]
                check(bool(direct) == bool(candidates), m, z, d, direct, candidates)
                if not candidates:
                    continue
                possible += 1
                exact += int(m == d * d * z and d > 1)
                repeated += int(len(primes) != len(set(primes)) and d > 1)
                equal_prime += int(z in small and d > 1)
                upper_edge += int(candidates[-1] * d == m and d > 1)
                b = min(candidates)
                lower_edge += int(b * s == d and d > 1)
                if b < d:
                    filled += 1
                    for p in small:
                        b *= p
                        if b >= d:
                            break
                    check(b < d * z, "overshoot", m, z, d, b)
                    cross += int(b > d)
                check(b in direct, "selected divisor", m, z, d, b)
    check(0 < possible < total and min(filled, exact, repeated, equal_prime,
                                     upper_edge, lower_edge, cross) > 0)
    print("balance: total, feasible, filled, m=D^2 Z, repeated, p=Z, upper, lower, overshoot",
          total, possible, filled, exact, repeated, equal_prime, upper_edge, lower_edge, cross)


def ordered(m, k):
    if k == 1:
        yield (m,)
    else:
        for d in DIV[m]:
            for rest in ordered(m // d, k - 1):
                yield (d,) + rest


def split(k):
    tuples = checks = units = sharing = 0
    for m in range(1, 101):
        for z in ordered(m, k):
            tuples += 1
            # Enumerate every coordinate split first, independently of a.
            solutions = {}
            for x in product(*(DIV[t] for t in z)):
                y = tuple(t // f for t, f in zip(z, x))
                if all(gcd(y[i], x[j]) == 1 for i in range(k) for j in range(i + 1, k)):
                    solutions.setdefault(prod(x), []).append((x, y))
            for a in DIV[m]:
                remaining = a
                xs, ys = [], []
                for t in z:
                    f = gcd(t, remaining)
                    xs.append(f)
                    ys.append(t // f)
                    remaining //= f
                check(remaining == 1 and prod(ys) == m // a, m, a, z)
                check(solutions.get(a) == [(tuple(xs), tuple(ys))], m, a, z)
                checks += 1
                units += int(1 in z)
                sharing += int(gcd(a, m // a) > 1)
    check(units and sharing)
    print("split: k, tuples, checks, with 1, gcd(a,b)>1", k, tuples, checks, units, sharing)


if __name__ == "__main__":
    balance()
    split(3)
    split(4)
