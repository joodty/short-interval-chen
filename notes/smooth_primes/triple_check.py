"""Exact checks for triple.md (Python 3, standard library only).

The affine corner checks certify all displayed costs on the stated boxes.
The integer tests exercise identities and the combinatorial classification.
They cannot prove the FKM bound or the separate bilinear estimate (B).
"""

from fractions import Fraction as F
from itertools import product
from math import comb


def ensure(test, *context):
    if not test:
        raise AssertionError(context)


FLOOR = F(".49")
ETA = F("1e-12")
ALPHA = F(".0001")
XI = F("1e-6")


def decimal(x, n=14):
    numerator, remainder = divmod(x * 10**n, 1)
    ensure(remainder == 0, "inexact decimal", x)
    return f"{numerator // 10**n}.{numerator % 10**n:0{n}d}".rstrip("0")


def bounds(theta, s0, beta=F(".1"), eta=ETA, alpha=ALPHA, xi=XI):
    """Corner certificate for (D), (I), (J). Theta and s0 are Fractions."""
    ensure(0 < eta and 0 < alpha and 0 < xi)
    ensure(FLOOR <= theta < F(".59"), theta)
    ensure(theta + F(".41") < 1 and F(".41") < FLOOR)
    ensure(F(1, 3) + theta < 1)
    ensure(beta + 3 * alpha < FLOOR - alpha)
    ensure(0 < s0 < s0 + eta < FLOOR - alpha)
    left = 4 * theta - 2 + beta + 12 * xi
    right = 2 - 2 * beta - 3 * theta - 3 * alpha - 24 * xi
    ensure(left < s0 and s0 + eta < right, left, s0, eta, right)
    ensure(right - left - eta == 4 - 7 * theta - 3 * beta - 3 * alpha - 36 * xi - eta)
    savings = []
    for t, u, s in product((FLOOR, theta), (F(0), alpha), (s0, s0 + eta)):
        d = t - u
        for sigma in (F(0), beta + 3 * u):
            ensure(0 <= sigma < d)
            ensure(4 * d - 2 + sigma + 12 * xi <= left)
            ensure(2 - 2 * sigma - 3 * d - 24 * xi >= right)
            rho = 2 * d - 1 + sigma + 6 * xi
            log_b = 3 * d - 1 + sigma
            exponents = (
                rho - (s + sigma) / 2,
                rho - (s + d) / 2,
                rho + (d + s) / 4 - log_b / 2,
            )
            ensure(exponents == (
                (4 * d - 2 + sigma - s) / 2 + 6 * xi,
                (3 * d - 2 + 2 * sigma - s) / 2 + 6 * xi,
                (3 * d + 2 * sigma + s - 2) / 4 + 6 * xi,
            ))
            ensure(max(exponents) < 0, t, u, s, sigma, exponents)
            savings.append(-max(exponents))
    minimum = min(savings)
    ensure(minimum == min((s0 - left) / 2, (right - s0 - eta) / 4))
    return left, right, minimum


def parameters():
    for theta, s0, expected in (
        (".52514", ".210", (".200572", ".224256", ".00356399999975")),
        (".5254", ".210", (".201612", ".223476", ".00336899999975")),
        (".5255", ".210", (".202012", ".223176", ".00329399999975")),
        (".5258", ".210", (".203212", ".222276", ".00306899999975")),
        (".526", ".210", (".204012", ".221676", ".00291899999975")),
        (".528", ".214", (".212012", ".215676", ".00041899999975")),
    ):
        result = bounds(F(theta), F(s0))
        ensure(result == tuple(map(F, expected)))
        print("Theta", theta, "s0", s0, "left/right/saving", *(decimal(x) for x in result))
    ensure((4 - 3 * F(".1")) / 7 == F(37, 70))
    theta = F(".52514")
    for sigma, gap in ((".4", "-.87598"), (".2", "-.27598")):
        ensure(4 - 7 * theta - 3 * F(sigma) == F(gap) < 0)
    ensure(6 * theta - 2 > 5 * theta - 2 == F(".6257") > theta)
    # Affine comparisons in the extended partition lemma, closed at .09 and .1.
    for w in (F(".09"), F(".1")):
        d = F(".1") - w
        ensure(2 * w > F(1, 6))
        ensure(8 * w > F(".5") + w and 6 * w > F(".5") - w)
        ensure(F(".25") + w / 2 < 4 * w)
        ensure((F(".5") - 5 * w) / 3 <= F(".25") - F("2.5") * w == F("2.5") * d)
        ensure(F(".5") - w - (F(".5") - 5 * w) / 3 >= 4 * w)
        ensure(F(".25") - F("1.5") * w == F(".1") + F("1.5") * d)


def partitions(total, ceiling, slots=12):
    if total == 0:
        yield ()
    elif slots:
        for first in range(min(ceiling, total), (total - 1) // slots, -1):
            for tail in partitions(total - first, first, slots - 1):
                yield (first,) + tail


def best_light(parts, total):
    sums = 1
    for m in parts:
        sums |= sums << m
    return (sums & ((1 << (1 + total // 2)) - 1)).bit_length() - 1


def classification():
    cases = [0] * 5
    for total in (20, 30, 40, 50):
        for parts in partitions(total, total):
            # Pad only after computing the subset sums.
            w = total // 2 - best_light(parts, total)
            if 100 * w <= 9 * total:
                cases[0] += 1
                continue
            if 2 * parts[0] >= total + 2 * w:
                cases[1] += 1
                continue
            if len(parts) >= 3 and parts[2] >= 2 * w and 4 * (total - sum(parts[:3])) <= total - 6 * w:
                cases[2] += 1
                continue
            ensure(10 * w <= total, parts)
            def medium(v):
                return 2 * w <= v <= total // 2 - 3 * w
            if len(parts) >= 5 and all(map(medium, parts[:5])):
                count = 5
            else:
                ensure(len(parts) >= 4 and 4 * w <= parts[0] <= total // 2 - w, parts)
                ensure(all(map(medium, parts[1:4])), parts)
                count = 4
            ensure(4 * (total - sum(parts[:count])) <= total - 10 * w, parts)
            cases[count - 1] += 1
    ensure(all(cases))
    for parts in ((2, 2, 2, 2, 2), (4, 2, 2, 2)):
        ensure(best_light(parts, 10) == 4)
    print("Partitions through 12 slots (grids 20, 30, 40, 50)", sum(cases), cases)


def hb_identity(limit=4096):
    # Test the coefficient of each formal log prime in the Lambda identity.
    def convolve(f, g):
        out = [0] * (limit + 1)
        for m in range(1, limit + 1):
            if f[m]:
                for n in range(1, limit // m + 1):
                    out[m * n] += f[m] * g[n]
        return out
    ensure(4**6 == limit)
    mobius = [0, 1, -1, -1, 0] + [0] * (limit - 4)
    ones = [0] + [1] * limit
    base = convolve(mobius, ones)
    for prime in (2, 3, 5, 17):
        valuation = [0] * (limit + 1)
        expected = [0] * (limit + 1)
        power = prime
        while power <= limit:
            expected[power] = 1
            for n in range(power, limit + 1, power):
                valuation[n] += 1
            power *= prime
        step = convolve(mobius, valuation)
        observed = [0] * (limit + 1)
        for j in range(1, 7):
            factor = (-1) ** (j - 1) * comb(6, j)
            observed = [x + factor * y for x, y in zip(observed, step)]
            step = convolve(base, step)
        ensure(expected == observed, prime)
    print("Heath-Brown formal log coefficients", 4 * limit)


def kernel(p):
    # Coefficients of p(p-1)K_p(x) in Z[T]/(T^p-1).
    table = [[0] * p for _ in range(p)]
    units = range(1, p)
    for x in units:
        table[x][0] = 1
        for b, d in product(units, repeat=2):
            table[x][(b + d + x * pow(b * d, -1, p)) % p] += p - 1
    return table


def equal_at_root(lhs, rhs):
    # Two integer vectors agree at a primitive p-th root iff their
    # difference is a multiple of 1+T+...+T^(p-1) for prime p.
    ensure(len(lhs) == len(rhs))
    ensure(len({a - b for a, b in zip(lhs, rhs)}) == 1, lhs, rhs)


def local_checks():
    transforms = correlations = 0
    for p in (3, 5, 7, 11, 13):
        table = kernel(p)
        equal_at_root([sum(col) for col in zip(*table)], [0] * p)
        for a, b in product(range(1, p), repeat=2):
            result = [0] * p
            for v in range(1, p):
                for i, x in enumerate(table[a * v % p]):
                    for j, y in enumerate(table[b * v % p]):
                        result[(i - j) % p] += x * y
            scalar = p**3 * (p - 1) * ((p - 1) * (a == b) - 1)
            equal_at_root(result, [scalar] + [0] * (p - 1))
            correlations += 1
        if p > 7:
            continue
        units = tuple(product(range(1, p), repeat=3))
        for a in range(1, p):
            for h, k, ell in product(range(p), repeat=3):
                # Direct complete transform multiplied by p-1.
                result = [0] * p
                for x, y, z in units:
                    result[(h * x + k * y + ell * z) % p] += (p - 1) * (x * y * z % p == a) - 1
                equal_at_root(result, table[(a * h * k * ell) % p])
                transforms += 1
    print("Exact local complete transforms and zero twists", transforms, correlations)


if __name__ == "__main__":
    parameters()
    classification()
    hb_identity()
    local_checks()
