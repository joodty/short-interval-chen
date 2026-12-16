# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Exact phase checks for dispersion.md, sections 3 and 4. Python 3.10+.

Compare exponents modulo p, keeping the CRT inverses and the common
residue. The shared factor c remains in the denominators. Its own local
weight is handled separately in dispersion_check.py. These finite tests
check identities only, with no assertion about analytic cancellation.
"""

from itertools import product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


# D = gamma * D', d = d0 * D, u_i = g1 * m_i. All factors below are prime.
D0, GAMMA, D_PRIME = 3, 5, 7
A0, G1, M1, M2, B, C = 11, 13, 17, 19, 23, 29
A_STAR, ELL = 31, -4
D = GAMMA * D_PRIME
d = D0 * D
M0 = D0 * A0 * G1 * M1 * M2
M = C * M0 * B
Q1 = d * C * A0 * G1 * M1 * B
Q2 = d * C * A0 * G1 * M2 * B
M0B_PRIMES = (D0, A0, G1, M1, M2, B)


def phase(q, j, x, p):
    """Local exponent for a single record. An absent prime contributes 0."""
    if q % p:
        return 0
    return A_STAR * j * pow((q // p) * x, -1, p) % p


def combine_records():
    assert lcm(Q1, Q2) == D * M == Q1 * M2 == Q2 * M1
    combined = ratios = 0
    frequencies = []
    for j, jp in product(range(-32, 33), repeat=2):
        if gcd(j, A0 * G1 * M1 * B) != 1 or gcd(jp, A0 * G1 * M2 * B) != 1:
            continue
        w = j * M2 - jp * M1
        if gcd(D, w) != GAMMA:
            continue
        z = w // GAMMA
        frequencies.append(z)
        for p in (*M0B_PRIMES, GAMMA, D_PRIME):
            for n in range(1, 40):
                x = n + d * ELL if p == B else n
                if x % p == 0:
                    continue
                # Section 3: the two records combine over DM with numerator w.
                direct = (phase(Q1, j, x, p) - phase(Q2, jp, x, p)) % p
                assert direct == phase(D * M, w, x, p), (p, n, j, jp)
                combined += 1
                if p == GAMMA:
                    assert direct == 0
                if p == D_PRIME:
                    # Modulo D' the phase depends only on the unit class n/z.
                    ratio = n * pow(z, -1, D_PRIME) % D_PRIME
                    assert direct == phase(D_PRIME * M, 1, ratio, p)
                    ratios += 1
    return frequencies, combined, ratios


def pair_ratios(frequencies):
    paired = 0
    # Retain repeated frequency representations and both endpoint trials,
    # even when |v|=1. Counts are evaluations, not distinct residue tuples.
    for z1, z2 in product(frequencies[:80], repeat=2):
        if z1 * z2 < 0:
            continue
        h0 = gcd(z1, z2)
        v, vp = z1 // h0, z2 // h0
        for f, g, u in product((0, abs(v) - 1), (-4, 0, 7), (-2, 1, 3)):
            k = v * g - vp * f
            n1 = v * u + f * D_PRIME
            n2 = vp * u + g * D_PRIME
            assert (z1 * n2 - z2 * n1) % D_PRIME == 0
            for p in M0B_PRIMES:
                # Section 4: v X2 - v' X1 = kappa D' for either offset.
                offset = GAMMA * D0 * ELL if p == B else 0
                x1, x2 = n1 + offset * D_PRIME, n2 + offset * D_PRIME
                kappa = k + offset * (v - vp)
                assert v * x2 - vp * x1 == kappa * D_PRIME
                if x1 * x2 % p == 0:
                    continue
                first = phase(D * M, GAMMA * z1, x1, p)
                second = phase(D * M, GAMMA * z2, x2, p)
                reduced = phase(M, h0 * kappa, x1 * x2, p)
                assert (first - second) % p == reduced, (p, z1, z2, f, g, u)
                paired += 1
    return paired


if __name__ == "__main__":
    frequencies, combined, ratios = combine_records()
    paired = pair_ratios(frequencies)
    assert (combined, ratios, paired) == (128150, 15844, 528102)
    print("Admissible frequency pairs:", len(frequencies))
    print("Common-denominator tests:", combined)
    print("Ratio-class tests:", ratios)
    print("Paired determinant-phase tests:", paired)
