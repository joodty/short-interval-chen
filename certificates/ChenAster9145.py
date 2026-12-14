# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Rational upper and lower sums for the 0.9145 candidate.

No numerical quadrature libraries or external data. Units of exponents
are 10^-6. Formulas and orientations are described in the companion note.
Requires Python 3.10 or newer. Do not run with -O.
"""
from fractions import Fraction as F
from math import floor
from collections import Counter

M = 10**6
A, B, D, H, D4 = 92000, 293000, 470750, 914500, 414300
S = 10**27
T = 10**15


def up(p, q):
    return -((-p) // q)


def first(p, q, n):
    # Floor approximation to S * 2 atanh(p/q).
    assert 0 <= 3*p <= q
    x = S*p//q
    r = 0
    for k in range(1, 2*n, 2):
        r += x//k
        x = x*p*p//(q*q)
    return 2*r


# Truncation tail in units of S < 1, powers rounded down by < 9/8.
for t, n in [(3, 32), (128, 8)]:
    assert 2*S*t*t < (t*t-1)*(2*n+1)*t**(2*n+1)
tab = [first(i-64, i+64, 32) for i in range(64, 129)]


def log_bounds(p, q):
    assert p >= q > 0
    k = p.bit_length() - q.bit_length()
    if p < (q << k):
        k -= 1
    q <<= k
    j = 64*p//q
    a, b = 64*p-j*q, 64*p+j*q
    assert 0 <= 128*a <= b and 64 <= j < 128
    lo = k*tab[-1] + tab[j-64] + first(a, b, 8)
    return lo, lo + 165*(1+k)+45


def direct(n):
    # P=(D-A)/A. The loss integrand uses (P+1-v)*v/P,
    # decreasing on [3,P] for P<5. Its log is nonnegative.
    assert 3*A < D-A < 5*A and A < B < D and D-B < 3*A
    main = log_bounds((D-A)*(D-B), A*B)[0]
    width = D-4*A
    q = A*n
    p = (D-A)*n
    penalty = 0
    for x in range(3*q, p, width):
        y = x+width
        c = log_bounds(y-2*q, q)[1]
        f = log_bounds(x*(p+q-x), p*q)[1]
        penalty += up(c*f*width*T, (x-q)*S*S)
    return 2*M*(main*T//S - penalty)//D


def levels():
    # Each of the two branches has to be valid on the *entire* cell.
    # Return one common scale per cell in units 1/M, normalized at h=H/M.
    result = []
    counts = Counter()
    for i in range(333000, 500000, 500):
        caps = []
        for h in [F(H), F(M+H, 2), F(M)]:
            z, r, u = M-h, 2*h-M, min(M, 2*h-H)
            for alpha in [i, i+500]:
                a = alpha-z
                row = [(3*alpha-2*z+4*r)/10, (2*alpha+8*r)/17,
                       (5*alpha-3*z+12*r)/27, 8*r/15, M-z-alpha,
                       (4*r+5*a)/12]
                caps.append(tuple(c*H/u for c in row))
        short = min(min(row[:5]) for row in caps)
        long = min(row[5] for row in caps)
        n = floor(max(short, long))-210
        method = 'S' if short >= long else 'L'
        for row in caps:
            assert n+210 <= (min(row[:5]) if method == 'S' else row[5])
        result.append(n)
        counts[method] += 1
    assert len(result) == 334 and min(result) > 410000 and max(result)*2 < H
    return result, counts


def triples(mark, profile, unit=1):
    # Upper sums for the largest-prime exponent w. The inner endpoints
    # are in units of 1/(2U). log(y(R-x)/(x(R-y))) decreases in R.
    U = M*unit
    m = 2*unit*(A if mark else B)
    assert int(m) == m
    m = int(m)
    b = 2*unit*B
    assert int(b) == b
    b = int(b)
    end = U-(b+m)//2
    cost = 0
    for l in range(U//3, end):
        r = l+1
        lower = min(l, U-r)
        upper = min(r, U-l, U//2)
        i = (lower-333000*unit)//(500*unit)
        j = min(333, (upper-333000*unit)//(500*unit))
        assert 0 <= i <= j <= 333 and j <= i+1
        d = min(profile[i], profile[j])
        small, large = 2*(U-r), 2*(U-l)
        x = max(m, 2*U-4*r)
        y = min(U-l, large-b, b if mark else U)
        if y > x:
            assert 0 < x < y < small
            val = log_bounds(y*(small-x), x*(small-y))[1]
            cost += up(4*H*U*val*T, (1+mark)*l*(U-r)*S*d)
    return cost


def quartet():
    # For z>=0, integral_0^z log(1+t)/(2+t) dt <= z^2/4.
    # Only one marked prime is possible. Its exponent is below B.
    assert A < M-3*B < B and 2*A+3*B > M and 4*B > M
    cost = 0
    for l in range(A, M-3*B):
        cost += up(2*H*M*(M-l-3*B)**2*T,
                   D4*l*(M-l-1)*4*B*B)
    return cost


def run():
    assert __debug__ and 2*D4 < 2*H-M
    for h in [F(H), F(M+H, 2), F(M)]:
        assert D4*min(M, 2*h-H)/H <= h-F(M, 2)-100
    profile, counts = levels()
    print('parameters', A, B, D, H, D4)
    print('switch', counts, min(profile), max(profile))
    low = direct(50000)
    c0 = triples(False, profile)
    c1 = triples(True, profile)
    c4 = quartet()
    net = low-c0-c1-c4
    print('scale', T, 'direct >=', low, 'debits <=', c0, c1, c4)
    print('net >=', net, '/', T)
    assert net*1000 > T


if __name__ == '__main__':
    run()
