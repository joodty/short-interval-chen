# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Costs for the version with direct-side proofs in Lean.

The four-factor term vanishes because a+3b=1. The factor 3 in
the mesh lets us keep the cutoff 181/600 exactly.
"""
from fractions import Fraction
import ChenAster9145 as m

if not __debug__:
    raise RuntimeError("do not run with -O")


def check(u, ds, L, upper):
    m.A, m.B, m.H = 95000, Fraction(181*m.M, 600), u
    assert m.A+3*m.B == m.M
    profile = [ds]*334
    c0 = m.triples(False, profile, unit=3)
    c1 = m.triples(True, profile, unit=3)
    print("u, ds", u, ds, "scale", m.T, "loss bounds", c0, c1, c0+c1)
    assert (c0+c1)*100000 < upper*m.T
    assert L-upper >= 50
    if u < m.M:
        assert 4*ds+5*(m.M-u)-2*m.M < 3*140000
        assert 2*477000-u < 140000
    else:
        assert 2*ds-742500 <= 204600
        assert 2*473550-742500 == 204600


if __name__ == "__main__":
    check(817000, 376240, 342298, 342245)
    check(1000000, 473550, 333900, 332900)
