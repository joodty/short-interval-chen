# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Exact finite checks for local.md. Python 3.10+, no external libraries.

Character sums are integer histograms modulo 1 + Z + ... + Z^(p-1).
Finite samples complement the proofs and do not check Deligne's theorem.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


def representatives(p):
    # The pair v,w may have a zero component but is primitive at p.
    if p <= 7:
        for v, w in product(range(p), repeat=2):
            if v or w:
                for row in product(range(p), repeat=5):
                    yield (v, w, *row)
    else:
        rng = Random(1000 + p)
        for _ in range(2048):
            row = tuple(rng.randrange(p) for _ in range(7))
            if row[0] or row[1]:
                yield row


def local_identities(p):
    inv = [0] + [pow(n, -1, p) for n in range(1, p)]
    nonzero = range(1, p)
    kl = []
    for arg in range(p):
        hist = [0] * p
        for x, y in product(nonzero, repeat=2):
            hist[(x + y + arg * inv[x * y % p]) % p] += 1
        kl.append(hist)
    assert [c - kl[0][-1] for c in kl[0]] == [1] + [0] * (p - 1)
    count = Counter()

    def ramanujan(a):
        return p * (a % p == 0) - 1

    previous = None
    for v, w, f, g, a, b, theta in representatives(p):
        k = (v * g - w * f) % p
        z = theta * k % p
        actual = [0] * p
        # In the exhaustive runs only the twists vary in the inner loops.
        if previous != (v, w, f, g):
            previous = (v, w, f, g)
            support = []
            for u in range(p):
                for d in nonzero:
                    den = (v * u + f * d) * (w * u + g * d) % p
                    if den:
                        support.append((u, d, inv[den]))
        for u, d, reciprocal in support:
            actual[(z * reciprocal + a * u + b * d) % p] += 1
        rhs = [0] * p
        if not k:
            if v * w:
                rhs[0] = ramanujan(a) * ramanujan(b - a * f * inv[v])
                case = "rank one"
            else:
                case = "empty"
        else:
            first = (a * g - w * b) * inv[k] % p
            second = (v * b - a * f) * inv[k] % p
            arg = z * first * second % p
            if v:
                b0 = (b - a * f * inv[v]) % p
                assert arg == theta * (a * b0 - v * w * b0**2 * inv[k]) % p
            if z == 0:
                rhs[0] = ramanujan(first) * ramanujan(second)
                case = "theta zero"
            elif first == second == 0:
                rhs[0] = -(p - 1)
                case = "both zero"
            elif not first:
                rhs[0] = 1
                case = "first zero"
            elif not second:
                rhs[0] = 1
                case = "second zero"
            else:
                rhs = kl[arg].copy()
                case = "generic"
            if v * w:
                for u in nonzero:
                    rhs[(z * inv[v * w * u**2 % p] + a * u) % p] -= 1
        diff = [x - y for x, y in zip(actual, rhs)]
        assert len(set(diff)) == 1, (p, v, w, f, g, a, b, theta, actual, rhs)
        count[case] += 1
    if p <= 7:
        assert len(count) == 7 and sum(count.values()) == (p**2 - 1) * p**5
    return count


def normality(p):
    # x -> alpha + beta / (x+t), beta nonzero. The pole shift is absorbed
    # in x. Use finite projective images to check equality up to sign.
    collisions = 0
    inv = [0] + [pow(n, -1, p) for n in range(1, p)]
    for alpha, beta in product(range(p), range(1, p)):
        images = set()
        for t in range(p):
            values = tuple(None if (x + t) % p == 0 else
                           (alpha + beta * inv[(x + t) % p]) % p
                           for x in range(p))
            if values[0] == 0 and t:
                collisions += 1  # zero at the pole of the unshifted map
            images.add(values)
            images.add(tuple(None if y is None else -y % p for y in values))
        assert len(images) == 2 * p
    assert collisions == (p - 1)**2

    repeats = 0
    for s1, s2, s3 in product(range(p), repeat=3):
        shifts = (0, s1, s2, s3, s1 + s2, s2 + s3, s1 + s3, s1 + s2 + s3)
        signed = [0] * p
        for shift, sign in zip(shifts, (1, -1, -1, -1, 1, 1, 1, -1)):
            signed[shift % p] += sign
        is_normal = any(x % 3 for x in signed)
        assert is_normal == bool(s1 * s2 * s3)
        repeats += is_normal and len({x % p for x in shifts}) < 8
    assert repeats > 0
    return repeats, collisions


def margins():
    ell, mlo, mhi = map(F, (".100565", ".384825", ".401125"))
    periods = tuple(map(F, (".09378", ".087", ".07345")))
    eta = F("1e-12")
    assert F(".021") < periods[0]
    qlo = mlo - sum(periods) - 3 * eta
    qhi = mhi - sum(periods)
    assert 0 < qlo < qhi
    nominal = [(ell - t) / 2**i for i, t in enumerate(periods, start=1)]
    nominal += [(ell - qhi / 2) / 8, (qlo + 3 * eta) / 16]
    assert nominal == list(map(F, (".0033925", ".00339125", ".003389375",
                                   ".0033896875", ".0081621875")))
    rounded = [(ell - t - eta) / 2**i for i, t in enumerate(periods, start=1)]
    rounded += [(ell - qhi / 2) / 8, qlo / 16]
    assert min(rounded) > F(".00337")
    return rounded



def shear_test(p):
    # Vary the CRT unit and the unreduced global twist A. Verify preservation
    # of (n, n', D), the two linear forms, kappa and the additive twist.
    rng = Random(p + 4321)
    for v, w in product(range(p), repeat=2):
        if not (v or w):
            continue
        for a in range(p):
            f, g, b, c = (rng.randrange(p) for _ in range(4))
            unit = rng.randrange(1, p)
            for lam in range(p):
                h, k, r = (v * lam) % p, (w * lam) % p, (a * lam) % p
                assert (v * k - w * h) % p == 0
                assert (v * r - a * h) % p == 0
                for u, d in product(range(p), repeat=2):
                    new_u = (u + lam * d) % p
                    left = ((v * u + (f + h) * d) % p, (w * u + (g + k) * d) % p,
                            (a * u + (b + r) * d) * unit % p,
                            (v * (g + k + c) - w * (f + h + c)) % p)
                    right = ((v * new_u + f * d) % p, (w * new_u + g * d) % p,
                             (a * new_u + b * d) * unit % p,
                             (v * (g + c) - w * (f + c)) % p)
                    assert left == right


def four_vertices(p):
    # Projected coordinates are rescaled to (delta kappa, delta B_0).
    # The signature (d,b,-b^2) specifies pole offset, constant and residue,
    # after removing common nonzero scalars in each of the last two slots.
    good = zero = 0
    steps = [(d, e) for d, e in product(range(p), repeat=2) if d or e]
    for (d1, e1), (d2, e2), b0 in product(steps, steps, range(p)):
        points = ((0, b0, 1), (d1, b0 + e1, -1), (d2, b0 + e2, -1),
                  (d1 + d2, b0 + e1 + e2, 1))
        if any(b % p == 0 for _, b, _ in points):
            zero += 1
            continue
        signs = Counter()
        for d, b, s in points:
            signs[d % p, b % p, -(b**2) % p] += s
        assert all((d, -b % p, -res % p) not in signs for d, b, res in signs)
        assert any(t % 3 for t in signs.values())
        good += 1
    assert good + zero == (p**2 - 1)**2 * p
    return good, zero


def two_congruences():
    # p=5 and p=7 have different offsets. Test a nonzero starting point and
    # a B interval whose centre depends on j, including the shortest boxes.
    v, w, gamma, g0 = 11, 13, 17, 4
    offsets = {5: 0, 7: 19}
    divisors = (1, 5, 7, 35)
    for f, length, width in product((2, 17), (35, 71), (35, 67)):
        total = 0
        for j in range(-10, -10 + length):
            g = g0 + gamma * j
            k = v * g - w * f
            for b in range(j - 25, j - 25 + width):
                weight = 1
                for p, c in offsets.items():
                    if b % p == 0 and (k + c * (v - w)) % p == 0:
                        weight *= p
                total += weight**2
        majorant = sum(d**2 * (1 + F(length, d)) * (1 + F(width, d))
                       for d in divisors)
        assert total <= majorant <= 4 * len(divisors) * length * width


if __name__ == "__main__":
    for prime in (2, 3, 5, 7, 11):
        shear_test(prime)
        if prime > 3:
            good, zero = four_vertices(prime)
            print(f"p={prime}: {good} four-term normal tuples, {zero} with zero B0")
    two_congruences()
    total = Counter()
    for prime in (2, 3, 5, 7, 11, 13, 17, 19):
        total.update(local_identities(prime))
        if prime > 3:
            repeated, clashes = normality(prime)
            print(f"p={prime}: {repeated} normal repeated cubes, "
                  f"{clashes} zero/pole collisions")
    print(f"Exact local tests: {sum(total.values())} {dict(total)}")
    print("Five lower bounds for savings:", ", ".join(map(str, margins())))
