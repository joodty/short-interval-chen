# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Directed bounds at the requested window lengths.

Reuses only the one-dimensional rational integrators from ChenAster9145.
Switching profiles are generated afresh. Original notes give the analytic
premises and explain which prime discrepancies have not been controlled.
"""
from fractions import Fraction as F
from collections import Counter
import ChenAster9145 as base

M = base.M
T = base.T


def profile(h):
    results = []
    counts = Counter()
    z, r = M-h, 2*h-M
    for i in range(333000, 500000, 500):
        limits = []
        for p in (i, i+500):
            limits.append((F(3*p-2*z+4*r, 10), F(2*p+8*r, 17),
                           F(5*p-3*z+12*r, 27), F(8*r, 15),
                           F(M-z-p), F(4*r+5*(p-z), 12)))
        short = min(min(t[:5]) for t in limits)
        long = min(t[5] for t in limits)
        method = 'S' if short >= long else 'L'
        d = max(int(max(short, long))-210, h-M//2-20)
        if d < h-M//2-10:
            method = 'low'
        else:
            for row in limits:
                assert d+210 <= (min(row[:5]) if method == 'S' else row[5])
        assert 0 < 2*d < h
        counts[method] += 1
        results.append(d)
    return results, counts


def test(h, u, a, b, d):
    # u pays for log(prime) in the reflected estimate at the base height.
    assert 3*b > M and 0 < a < M-2*b and M-2*b < b
    assert a+b < d and d <= M//2
    assert (h, u) in [(817000, 817000), (871250, M)]
    base.A, base.B, base.D, base.H = a, b, d, u
    table, counts = profile(h)
    main = base.direct(50000)
    debit = base.triples(True, table)
    print('window, endpoint, sieve, mark, level:', h, u, a, b, d)
    print('switch profiles:', counts, min(table), max(table))
    print('scale', T, 'direct >=', main, 'debit <=', debit)
    print('net >=', main-debit, '/', T)
    print('exceptional exponent times 10^6:', 2*d-2*h+u)
    return main-debit


def bridge():
    # Take b=1/3 exactly via scaling the exponent mesh by three.
    old = base.M, base.H, base.A, base.B
    try:
        base.M, base.H, base.A, base.B = M, 817000, 100000, F(M, 3)
        anchored = base.triples(True, profile(817000)[0], unit=3)
        base.H, base.B = M, 346000
        moving = base.triples(True, profile(871250)[0])
        print("Lean parameters, triple upper at scale", T, anchored, moving)
        assert anchored*1000 < 2382*T and moving*1000 < 2014*T
    finally:
        base.M, base.H, base.A, base.B = old


def run():
    assert __debug__
    bridge()
    assert test(817000, 817000, 92000, 335000, 489000)*1000 > T
    assert test(871250, M, 92000, 342000, 493000)*1000 > T


if __name__ == '__main__':
    run()
