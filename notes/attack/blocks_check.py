"""Finite checks for the two- and three-block correction.

Run with Python 3.9+ using -I -B -X utf8. No dependencies or file I/O.
All convolution calculations use positive integers. Counts are for the
finite grid below, not estimates of asymptotic density.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, isqrt, prod


def check(condition, *values):
    if not condition:
        raise ArithmeticError(values)


X_GRID = tuple(range(4, 26)) + (28, 30, 32)
LIMIT = max(4 * max(X_GRID) ** 2, 2 * 13 * 17 * 19)
DIV = [[] for _ in range(LIMIT + 1)]
for divisor in range(1, LIMIT + 1):
    for multiple in range(divisor, LIMIT + 1, divisor):
        DIV[multiple].append(divisor)


def prime_list(n):
    result = []
    while n > 1:
        p = DIV[n][1]
        result.append(p)
        n //= p
    return tuple(reversed(result))


FACTORS = [()] + [prime_list(n) for n in range(1, LIMIT + 1)]


@lru_cache(None)
def log_direct(x, m):
    # Direct defining series of log_* U. The coefficient counts all ordered
    # factorizations of m into j integers in [2,x), with no threshold Z.
    counts = ordered(x, m)
    return sum((Fraction((-1) ** (j - 1) * counts[j], j)
                for j in range(1, len(counts))), Fraction(0))


@lru_cache(None)
def ordered(x, n):
    if n == 1:
        return (1,)
    counts = [0] * (len(FACTORS[n]) + 1)
    for a in DIV[n][1:]:
        if a >= x:
            break
        for j, ways in enumerate(ordered(x, n // a)):
            counts[j + 1] += ways
    return tuple(counts)


@lru_cache(None)
def inverse(a, power, n):
    # Polynomial coefficients in u for W_a^(-*power)(n), obtained from
    # W_a * W_a^(-*power) = W_a^(-*(power-1)). Includes the atom at n=a.
    if power == 0 or n == 1:
        return (int(n == 1),)
    out = list(inverse(a, power - 1, n))
    for d in DIV[n][1:]:
        if d > a:
            break
        coeff = inverse(a, power, n // d)
        shift = int(d == a)
        while len(out) < len(coeff) + shift:
            out.append(0)
        for i, v in enumerate(coeff):
            out[i + shift] -= v
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return tuple(out)


@lru_cache(None)
def integral(a, e, ties):
    # Expand (1-u)^ties before integrating monomials on [0,1].
    return sum((Fraction(v * (-1) ** j * comb(ties, j), i + j + 1)
                for i, v in enumerate(inverse(a, 3, e))
                for j in range(ties + 1)), Fraction(0))


@lru_cache(None)
def mobius_cube(e):
    # Independent Euler factors of (1-X)^3 for the old correction.
    value = 1
    for k in Counter(FACTORS[e]).values():
        value *= (-1) ** k * comb(3, k)
    return value


@lru_cache(None)
def old_triples(x, m):
    # Unlike Q3, all three ordered slots range over [1,x), without ties
    # or a distinguished smallest slot.
    return sum(1 for a in DIV[m] if a < x
               for b in DIV[m // a] if b < x and m // (a * b) < x)


@lru_cache(None)
def old_correction(x, m, y):
    return Fraction(sum(mobius_cube(e) * old_triples(x, m // e)
                        for e in DIV[m] if e <= y), 3)


def block_terms(x, m):
    # The two columns a,b are ordered. In the three-column term both
    # b and c range independently over [a,x). No permutation factors.
    pairs, triples = [], []
    for a in DIV[m][1:]:
        if a >= x:
            break
        for b in DIV[m // a][1:]:
            if b >= x:
                break
            rest = m // (a * b)
            pairs.append((min(a, b), rest))
            if b < a:
                continue
            for c in DIV[rest]:
                if c >= x:
                    break
                if c < a:
                    continue
                e = rest // c
                value = integral(a, e, int(a == b) + int(a == c))
                if value:
                    triples.append((a, b, c, e, value))
    return pairs, triples


def finite_checks():
    hits, witness = Counter(), {}
    for x in X_GRID:
        for m in range(x * x + 1, 4 * x * x + 1):
            factors = FACTORS[m]
            if len(factors) < 3:
                continue
            p1, p2, p3 = factors[:3]
            if p1 * p2 < x:
                continue
            t = m // (p1 * p2 * p3)
            truth = log_direct(x, m)
            pairs, triples = block_terms(x, m)
            ys = sorted({t, t + 1, 2 * t, max(t, (m + x * x - 1) // (x * x))})
            for z in range(2, min(x - 1, p2) + 1):
                two = [(e, inverse(z, 2, e)[0]) for low, e in pairs if low >= z]
                three = [row for row in triples if row[0] >= z]
                check(all(e < z * t for e, v in two if v), "pair support", x, z, m)
                check(all(e <= t for a, b, c, e, v in three), "triple support", x, z, m)
                for a, b, c, e, v in three:
                    hits["a=b=c"] += int(a == b == c)
                    hits["a=b<c"] += int(a == b < c)
                    hits["a=c<b"] += int(a == c < b)
                    hits["a<b=c"] += int(a < b == c)
                    hits["u-dependent"] += int(len(inverse(a, 3, e)) > 1)
                for y in ys:
                    q2 = Fraction(-sum(v for e, v in two if e <= z * y), 2)
                    q3 = sum((v for a, b, c, e, v in three if e <= y), Fraction(0))
                    old = old_correction(x, m, y)
                    row = (x, z, y, m, factors[:3], t, truth, q2, q3, old)
                    check(q2 + q3 == truth, "new correction", row)
                    if x * x * y * y < m and y < x:
                        check(old == truth, "old correction in its range", row)
                        hits["old-safe"] += 1
                    hits["identities"] += 1
                    hits["p1=p2"] += int(p1 == p2)
                    hits["p2=p3"] += int(p2 == p3)
                    hits["p1*p2=X"] += int(p1 * p2 == x)
                    hits["p2=Z"] += int(p2 == z)
                    hits["p1=X"] += int(p1 == x)
                    hits["X^2*Y=m"] += int(x * x * y == m)
                    hits["X^2*Y>=m"] += int(x * x * y >= m)
                    hits["Q2-e=ZY-1"] += int(any(e == z * y - 1 and v for e, v in two))
                    hits["Q3-e=Y"] += int(any(e == y for a, b, c, e, v in three))
                    hits["Q3-e=Y-1"] += int(any(e == y - 1 for a, b, c, e, v in three))
                    for key, condition in (
                            ("Q2 only", q2 and not q3),
                            ("Q3 only", q3 and not q2),
                            ("both", q2 and q3 and truth),
                            ("cancellation", q2 and q3 and not truth),
                            ("both interior", q2 and q3 and truth and old != truth
                             and x > p1 > p2 > p3 and p1 * p2 > x
                             and p2 > z and z < y < x and t == y and x * x * y >= m),
                            ("old misses", old != truth and t == y and y < x
                             and p1 < x and x * x * y >= m and truth)):
                        if condition:
                            hits[key] += 1
                            witness.setdefault(key, row)
    check(all(hits.values()) and len(witness) == 6, hits)
    print("Finite grid", dict(sorted(hits.items())))
    print("Witness columns: X Z Y m (p1,p2,p3) t log_*U Q2 Q3 old")
    for key, row in witness.items():
        print(key, *row)


def four_prime_checks():
    # The earlier grid ends at 4 X^2, strictly below the range of (11).
    # Include Y on both sides of p4. Count all five multiplicity patterns.
    hits = Counter()
    sample = None
    for m in range(1, LIMIT + 1):
        factors = FACTORS[m]
        if len(factors) != 4:
            continue
        p1, _, _, p4 = factors
        pattern = tuple(sorted(Counter(factors).values(), reverse=True))
        multiplicity = prod(factorial(k) for k in pattern)
        for x in range(p1 + 1, isqrt((m - 1) // 4) + 1):
            pairs, triples = block_terms(x, m)
            truth = log_direct(x, m)
            for z in range(2, isqrt((m - 1) // (x * x)) + 1):
                check(p1 < x and x * x * z * z < m, "range (11)", m, x, z)
                for y in sorted({1, p4 - 1, p4, p4 + 1}):
                    q2 = Fraction(-sum(inverse(z, 2, e)[0] for low, e in pairs
                                       if low >= z and e <= z * y), 2)
                    q3 = sum((v for a, b, c, e, v in triples if a >= z and e <= y),
                             Fraction(0))
                    expected = Fraction(-6 if p4 > y else 0, multiplicity)
                    check(truth - q2 - q3 == expected, "(11)", x, z, y, m,
                          factors, truth, q2, q3, expected)
                    hits["total"] += 1
                    if p4 > y:
                        hits[pattern] += 1
                        if not truth and expected == -6 and sample is None:
                            sample = (x, z, y, m, factors, truth, q2, q3, expected)
                    else:
                        hits["equal" if p4 == y else "less"] += 1
    check(sample and hits["equal"] and hits["less"] and
          all(hits[key] for key in ((4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1))),
          "coverage (11)", hits, sample)
    print("Four primes (11), patterns count p4>Y", dict(hits))
    print("Zero to -6 witness: X Z Y m primes log_*U Q2 Q3 residual", *sample)


def special_far_checks():
    # Section 5.2, in millionths. The r>0 branch starts at the pivot.
    d, theta, pivot = 422500, 47000, 412100
    b0 = 1613750 - 2 * theta
    check(b0 == 1519750 and b0 + 128750 - 100 == 4 * pivot, "pivot")
    rmax = 4 * (d - pivot)
    check(rmax == 41600 and 2 * rmax < 95000, "greedy cap")
    check(pivot - 346000 > rmax, "ordinary mass")
    check(pivot - 95000 > b0 - 3 * pivot - 100, "release")
    check(b0 - 3 * d - 100 - 95000 == 157150, "Y*/c")
    k0 = 742500 - theta + b0 - 100
    check(k0 == 2215150 and k0 - 5 * d - 95000 == 7650, "K0/c")
    print("Special far row (ppm)", d, theta, "rmax", rmax, "gaps", 157150, 7650)


SCALE = 10**7
NEAR = ((8170000, 8170000), (SCALE, SCALE))
FAR = ((8712500, 8712500), (8712500, SCALE), (SCALE, SCALE))
# This input table uses millionths. The three prime boxes below need
# tenths of a millionth, so all window calculations use 10^-7 units.
ROWS = (
    ("near", 408900, 62000), ("near", 430000, 40000),
    ("near", 450750, 20000), ("near", 462000, 0),
    ("unmarked", 408900, 106000), ("unmarked", 420000, 84000),
    ("far-full", 371500, 128000), ("far-full", 385000, 101000),
    ("far-full", 396500, 78000), ("far", 422500, 47000),
    ("far", 432500, 23500), ("far", 434000, 20000), ("far", 442600, 0),
)


def window_margin(far, d, theta):
    # Test the closed limiting domain of each window. The four gaps are
    # minima of affine functions, so their minima occur at vertices,
    # including when the X scale switches.
    margins = []
    for h, x in (FAR if far else NEAR):
        tau = x - h
        x100 = max(34 * x, 100 * (tau + 3475000))
        gaps = (2 * x - 3 * d - 4 * tau - 2 * theta - 10000,
                100 * (h - theta) - x100,
                200 * (x - theta) - 3 * x100,
                100 * (x - theta - 5000 - tau) - x100)
        check(min(gaps) > 0, "window", far, d, theta, h, x, gaps)
        margins.append(min(150 * gaps[0], 3 * gaps[1], gaps[2], 3 * gaps[3]))
    return Fraction(min(margins), 3000)


def prime_box(far, weights, radius, d0, theta, chosen, y0):
    # Each prime exponent varies independently. Higher d increases A
    # and decreases B, so the common upper endpoint suffices for both.
    delta, lower = (4980000, 3712400) if far else (4945000, 4084900)
    k = len(weights)
    check(sum(weights) == d0 and sum(weights[:chosen]) == y0, weights)
    check(tuple(sorted(weights, reverse=True)) == weights and k % 2, weights)
    check(weights[0] + radius < 950000, "unmarked", weights)
    lo, hi = d0 - k * radius, d0 + k * radius
    yl, yh = y0 - radius * chosen, y0 + radius * chosen
    check(lo > lower and hi < delta, "support", lo, hi)
    for j in range(2, k + 1, 2):
        check(sum(weights[:j]) + j * radius + 2 * (weights[j - 1] + radius)
              < delta, "prefix", weights, j)
    check(lo + 3 * (weights[-1] - radius) > delta, "odd tail", weights)
    a = 4 * hi - (14850000 if far else 16340000) + theta
    b = (16137500 if far else 16340000) - 2 * theta - 3 * hi
    check(a < yl <= yh < b, "factor interval", a, yl, yh, b)
    print("far" if far else "near", k, "primes (10^-7 units)",
          "d", lo, hi, "A y_min y_max B", a, yl, yh, b, "least gaps (ppm)",
          window_margin(far, hi, theta), Fraction(min(yl - a, b - yh), 10))


def exponent_checks():
    for kind, d, theta in ROWS:
        far = kind.startswith("far")
        margin = window_margin(far, d * 10, theta * 10)
        a = 4 * d - (1485000 if far else 1634000) + theta
        b = (1613750 if far else 1634000) - 2 * theta - 3 * d
        gaps = [b - a]
        if kind in ("near", "unmarked"):
            gaps.extend((2773500 - 6 * d - 3 * theta, d - a))
            if kind == "near":
                gaps.append(471000 - d - theta)
        elif kind == "far-full":
            gaps.extend((d - a, b + 128750 - d))
        check(min(gaps) > 0, "arithmetic", kind, d, theta, a, b, gaps)
        print(kind, d, theta, "A B", a, b,
              "least gaps (ppm)", margin, min(gaps))
    prime_box(False, (675000,) * 2 + (548000,) * 5, 100, 4090000, 1300000, 2, 1350000)
    prime_box(False, (453890,) * 9, 1, 4085010, 1361500, 3, 1361670)
    prime_box(True, (555570,) * 3 + (511440,) * 4, 1, 3712470, 1666600, 3, 1666710)


if __name__ == "__main__":
    exponent_checks()
    special_far_checks()
    finite_checks()
    four_prime_checks()
