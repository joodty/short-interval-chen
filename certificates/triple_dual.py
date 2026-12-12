# Copyright (c) 2026 joodty (https://github.com/joodty)
# SPDX-License-Identifier: MIT
"""Rational certificate for the layered triple dual in WEIGHTS.zh.md.

Requires Python 3 only. Positive outputs certify bounds in the stated
continuous linear-sieve budget model. They do not test or prove distribution
of primes, and impose no lower bound on what a different method can do.
"""

from fractions import Fraction as F
from functools import lru_cache

A = F(93, 1000)
D = F(42, 100)
K = F(43, 5)
CUT = F(196, 1000)
BONUS = F(4, 5)
STEPS = [5020, 235, 158, 179, 201, 229, 261, 298, 343, 398, 463, 545, 270]
LAYERS = [(A + F(i, 100), F(c, 1000)) for i, c in enumerate(STEPS)]
SCALE = 10**16


def ceildiv(x, y):
    return (x + y - 1) // y


@lru_cache(None)
def logs(u):
    """Enclose log(u) by 64 terms of 2 atanh((u-1)/(u+1)) and its tail."""
    assert u >= 1
    y = (u - 1) / (u + 1)
    z = y.numerator * SCALE
    p, q = z // y.denominator, ceildiv(z, y.denominator)
    a, b = p*p // SCALE, ceildiv(q*q, SCALE)
    lo = hi = 0
    assert 0 <= a <= b < SCALE
    for j in range(1, 128, 2):
        lo += (2*p) // j
        hi += ceildiv(2*q, j)
        p, q = p*a // SCALE, ceildiv(q*b, SCALE)
    hi += ceildiv(2*q*SCALE, 129*(SCALE-b))
    return F(lo, SCALE), F(hi, SCALE)


def low(u):
    return logs(u)[0]


def high(u):
    return logs(u)[1]


def show(name, *bounds):
    # Floating point is used solely to display previously certified bounds.
    print(name.ljust(34), *(f"{float(x):.10f}" for x in bounds))


def sieve():
    """Upper certificate for 4 f*(D/A)/D and lower certificate for 4 F*/D."""
    s = D/A
    assert 4 < s < 5
    f_hi = high(s-1) + (s-4)**3 / 36
    # For s>4, F*(v-1)-1 <= (v-4)^2/4 on [4,s].
    mesh = (s-3) / 400
    F_lo = 1 + sum(mesh*low(1+i*mesh)/(2+(i+1)*mesh) for i in range(400))
    # Signs for the monotone extension to every smaller distribution level.
    assert f_hi < s/(s-1)
    assert high(s-2) < (s-1)/(s-2)
    assert s*high(s-2)/(s-1) < F_lo
    assert high(s-1) < s/(s-1)
    return 4*f_hi/D, 4*F_lo/D


def mass(grid=30000):
    """Riemann bounds on the ordered triple simplex.

    If x is the smallest exponent, integrate dy/(x*y*(1-x-y))
    over x <= y <= (1-x)/2. The remaining integrand is decreasing.
    """
    assert grid % 3000 == 0 and (grid*A).denominator == 1
    lo = hi = 0
    steps = {int(grid*b): int(1000*c) for b, c in LAYERS}
    cumul = 0
    def summand(i):
        l, h = logs(F(grid-2*i, i))
        down = ((l*SCALE).numerator * grid) // (i*(grid-i))
        up = ceildiv((h*SCALE).numerator*grid, i*(grid-i))
        return down, up

    i0 = int(grid*A)
    previous = summand(i0)
    for i in range(i0, grid//3):
        cumul += steps.get(i, 0)
        current = summand(i+1)
        lo += cumul*current[0]
        hi += cumul*previous[1]
        previous = current
    assert F(cumul, 1000) == K
    patch = BONUS*(CUT-2*A)**2/(4*A*A*(1-CUT))
    return F(lo, 1000*SCALE), F(hi, 1000*SCALE) + patch


def first():
    """Check the reduced one-variable marginal inequalities."""
    c0 = LAYERS[0][1]
    assert K == sum(c for _, c in LAYERS)
    assert CUT-A == LAYERS[1][0]
    assert c0 + BONUS <= K
    assert 1-CUT > D
    # All exposed upper rows are dominated by 4/(D-t).
    ratios = []
    for t, _ in LAYERS:
        assert t < F(1, 3)
        v = sum(c * high((1-t-b)/b) for b, c in LAYERS if b <= t) / (1-t)
        if t == A:
            v += BONUS*(CUT-2*A)/(A*(1-CUT))
        ratios.append(v*(D-t)/4)
    assert max(ratios) < 1
    # For positive rows a lower sieve gives zero if D-t <= 2*z.
    # If z>=A, marginal minus lower price is smallest at z=A.
    assert c0*D < 4
    r = (1-D+2*A)/A
    assert low(r-1) > (r-1)/(r-2)
    v = c0*low((1-2*A)/A)/(1-A)
    need = 4*high((D-A)/A-1)/(D-A)
    assert v > need and (D-A)/A < 4
    show("maximum single upper ratio", max(ratios))
    show("single lower demand, supply", need, v)


def pairs():
    """A small corner requires the extra pair bonus."""
    c0 = LAYERS[0][1]
    assert 4*(1-2*A) >= K*(D-2*A)
    assert 2*A < CUT < D-2*A
    for s, c in ((2*A, c0+BONUS), (CUT, c0)):
        lhs = c/(1-s)
        rhs = 4*high((D-s)/A-1)/(D-s)
        assert lhs > rhs
        show("pair lower demand, supply", rhs, lhs)
    assert D < 5*A
    assert F(4)*F(817, 1000)/(F(817, 1000)-F(1,2)) > K
    assert F(4)/(F(697, 800)-F(1,2)) > K
    assert F(817, 1000)*F(513, 1000) < D


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    first()
    pairs()
    l, u = sieve()
    lower, upper = mass()
    assert l < lower < upper < u
    show("sieve floor ceiling, roof floor", l, u)
    show("witness mass enclosed", lower, upper)
    show("mass certificate slack", lower-l, u-upper)
    print("All certificate comparisons hold (integer and rational arithmetic).")


if __name__ == "__main__":
    main()
