# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Exact finite checks for the three-coordinate completion. Python 3.10+.

No numerical Fourier transforms. Check the actual fourfold local product
in a cyclotomic ring and test the Fejer identity at fractional centres.
The analytic FKM estimate and the averaged lattice bounds require proofs.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def add(x, y, q):
    return tuple((a + b) % q for a, b in zip(x, y))


def convolution(a, b):
    n = len(a)
    result = [0] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[(i + j) % n] += x * y
    return result


def local_fourier(p, v, w, gamma, a):
    # (i,j,b) represents (F0+gamma*i, G0+gamma*j, b).
    # "a" here is the global first Fourier mode A, "unit" the CRT inverse.
    unit, theta, offset = 3, 2, 1
    states = list(product(range(p), repeat=3))
    kernel = {}
    for i, j, b in states:
        f = 4 + gamma * i + offset
        g = 3 + gamma * j + offset
        kappa = v * g - w * f
        hist = [0] * p
        for u, d in product(range(p), range(1, p)):
            den = (v * u + f * d) * (w * u + g * d) % p
            if den:
                phase = theta * kappa * pow(den, -1, p) + unit * (a * u + b * d)
                hist[phase % p] += 1
        kernel[i, j, b] = hist

    h1, h2 = (1, 1, 1), (1, 2, 0)
    h12 = add(h1, h2, p)
    corr = {}
    for x in states:
        direct = convolution(kernel[x], kernel[add(x, h12, p)])
        starred = convolution(kernel[add(x, h1, p)], kernel[add(x, h2, p)])
        corr[x] = convolution(direct, [starred[-i] for i in range(p)])
    shear = (v, w, gamma * a)
    assert all(corr[x] == corr[add(x, shear, p)] for x in states)

    # Compute the entire 3D transform. A coefficient vanishes at a primitive
    # p-th root precisely when its p histogram entries are equal.
    survivors = []
    for h in states:
        hist = [0] * p
        for x, values in corr.items():
            shift = dot(h, x)
            for i, val in enumerate(values):
                hist[(i - shift) % p] += val
        if len(set(hist)) != 1:
            survivors.append(h)
            assert dot(h, shear) % p == 0
    if v * w * a % p:
        assert survivors
        assert any(dot(h, (v, w, a)) % p for h in survivors)
        assert any(dot(h, (v, w, gamma**2 * a)) % p for h in survivors)
    assert len(survivors) <= p**2
    return len(survivors)


def remainder(coeff, divisor):
    # Integer division by a monic polynomial, low degrees first.
    coeff = list(coeff)
    while len(coeff) >= len(divisor):
        mul = coeff.pop()
        if mul:
            start = len(coeff) - len(divisor) + 1
            for i, c in enumerate(divisor[:-1]):
                coeff[start + i] -= mul * c
    return coeff


@cache
def cyclotomic(n):
    # Recover Phi_n from Z^n - 1 by exact division.
    poly = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        divisor = cyclotomic(d)
        quotient = [0] * (len(poly) - len(divisor) + 1)
        for i in reversed(range(len(quotient))):
            quotient[i] = mul = poly[i + len(divisor) - 1]
            for j, c in enumerate(divisor):
                poly[i + j] -= mul * c
        assert not any(poly)
        poly = quotient
    return tuple(poly)


def fejer(q, shear, lengths, centre):
    # The centre is encoded as an integer vector with common denominator 3.
    # Test a shear with no invertible first component as well as unit cases.
    assert gcd(*shear, q) == 1
    assert all(t >= 1 for t in lengths)
    group = {tuple(k * a % q for a in shear) for k in range(q)}
    dual = [h for h in product(range(q), repeat=3) if dot(h, shear) % q == 0]
    assert len(group) == q and len(dual) == q**2
    sizes = [max(1, int(t // 2)) for t in lengths]
    assert all(t <= 4 * m and (m == 1 or 2 * m <= t)
               for m, t in zip(sizes, lengths))

    # Expand the product of squared geometric sums. No trigonometric
    # rounding: compare the two sides modulo Phi_(3q).
    left, right = [0] * (3 * q), [0] * (3 * q)
    lifts = 0
    for t in product(*(range(1 - m, m) for m in sizes)):
        weight = prod(m - abs(x) for x, m in zip(t, sizes))
        shift = dot(t, centre)
        for h in dual:
            left[(3 * dot(t, h) - shift) % (3 * q)] += weight
        if tuple(x % q for x in t) in group:
            lifts += 1
            right[-shift % (3 * q)] += q**2 * weight
    assert not any(remainder([a - b for a, b in zip(left, right)], cyclotomic(3 * q)))
    assert lifts >= 1  # t=0 contributes even for very narrow boxes.

    # pi < 4 gives a safe rational majorant 4^3 for the inverse minimum
    # of the product of three normalised Fejer kernels on the central box.
    box_bound = Fraction(4**3 * q**2 * lifts, prod(sizes))
    bins = Counter()
    mass = Fraction()
    for h in dual:
        signed_dist = [(3 * k - z + (3 * q) // 2) % (3 * q) - (3 * q) // 2
                       for k, z in zip(h, centre)]
        scaled = [Fraction(d, 3 * q) * length for d, length in zip(signed_dist, lengths)]
        label = tuple((1 if x > 0 else -1) * max(0, -(-abs(x) // 1) - 1)
                      for x in scaled)
        bins[label] += 1
        mass += prod(1 / max(Fraction(1), abs(x)) for x in scaled)
    assert max(bins.values()) <= box_bound
    # The shell n>=1 in either direction costs at most 1/n.
    harmonic = prod(1 + 2 * sum(Fraction(1, k) for k in range(1, int(t) + 1))
                    for t in lengths)
    assert mass <= box_bound * harmonic
    return lifts, bins[(0, 0, 0)], max(bins.values())


if __name__ == "__main__":
    for prime in (5, 7, 11):
        n = local_fourier(prime, 2, 3, 2, 1)
        print(f"p={prime}: {n} nonzero Fourier modes on the {prime**2}-point plane")
    local_fourier(5, 0, 3, 2, 1)
    local_fourier(7, 2, 3, 2, 0)
    for q, s, lengths, centre in (
        (5, (2, 3, 2), (20, 9, 6), (0, 0, 0)),
        (11, (2, 3, 2), (16, 20, 12), (-2, 5, 4)),
        (35, (5, 7, 6), (6, 9, 11), (5, 1, 3)),
        (55, (3, 4, 6), (Fraction(17, 2), 6, 7), (1, -3, 8)),
        (77, (4, 9, 5), (1, 3, 2), (-4, 6, 1)),
    ):
        lifts, central, largest = fejer(q, s, lengths, centre)
        print(f"q={q}: {lifts} primal lifts, {central} central, max bin {largest}")
