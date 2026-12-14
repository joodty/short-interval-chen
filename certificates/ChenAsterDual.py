# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""A dual certificate for the one-prime marking model, not for the primes.

Run python -B ChenAsterDual.py. Python 3.10+, standard library only.
All endpoints, upper and lower sums, and tests are rational. Units for
one-dimensional exponents 1/M and for the final result 1/B.
"""
from functools import lru_cache
from ChenAster9145 import S, log_bounds, up

M, B, V = 120000, 10**12, 50000
D, K = 421*M//1000, 19*B//2
MIN, TOP = 71*M//1000, M//3
if not __debug__:
    raise RuntimeError('run without -O')
assert M % 120000 == 0
assert D < 6*MIN and 3*D > M and D % 2 == 0


def ln_lo(p, q):
    return B*log_bounds(p, q)[0]//S


@lru_cache(maxsize=300000)
def ln_hi(p, q):
    return up(B*log_bounds(p, q)[1], S)


# Prefix sums for j(v)=log(v-2)/(v-1), 3 <= v <= 5.
# Upper sums are paired with a lower log(v/3) for the subtracted term.
jl, jh, mixed = [0], [0], [0]
for m in range(3*V, 5*V):
    low = ln_lo(m-2*V, V)//(m+1-V)
    high = up(ln_hi(m+1-2*V, V), m-V)
    jl.append(jl[-1]+low)
    jh.append(jh[-1]+high)
    mixed.append(mixed[-1]+high*ln_lo(m, 3*V))


def jlow(p, q):
    return jl[max(0, p*V//q-3*V)]


def value_hi(p, q):
    # log(P) + integral of j(v) log(P/v) over [3,P] when P>3
    if p <= 3*q:
        return ln_hi(p, q)
    n = up(p*V, q)-3*V
    return ln_hi(p, q)+up(jh[n]*ln_hi(p, 3*q)-mixed[n], B)


# Monotonicity of the linear sieve functions on the whole required range.
fu = 4*(B+jl[-1])-5*ln_hi(3, 1)
fl = 6*(B+jl[-1])-5*value_hi(5, 1)
assert 3*ln_hi(3, 1) < 4*B and min(fu, fl) > 0
# t >= 1/3. Bound the marginal by the one for k=9.5.
assert K*ln_hi(2*M//3-MIN, MIN)*(D-TOP) < B**2*4*(M-TOP)

# The two scaled sieve functions have a common limit C in this interval.
Clo, Chi = 1122*B//1000, 1125*B//1000
assert 4*(B+jh[-1]) < 5*Chi
# At s=6 keep the integral, this time rounding down.
def value5_lo():
    h = ln_lo(5, 1)
    for i in range(1, 2*V+1):
        h += (jl[i]-jl[i-1])*ln_lo(5*V, 3*V+i)//B
    return h


assert 4*value5_lo() > 6*Clo

# Lift to all smaller a using decorations in [a,b), retaining exactly
# three factors >= b. Cut on total decoration size, not on factor count.
LOW, CUT = 18*M//1000, 70*M//1000
mass = [0]*(LOW+1)
for x in range(LOW+1, TOP+1):
    mass.append(mass[-1]+M*ln_lo(M-2*x, x)//(x*(M-x)))

# K J(r/b)/r is smallest at r=1. Check the derivative sign for r>=1-CUT.
R = M-CUT-D
assert 3*LOW < R and ln_lo(R-LOW, LOW)*(R-LOW) > B*R
# J(x) >= 1/2 log((x-1)/2)^2 by v-2 >= (v-1)/2.
# The sign test bounds the two sides independently.
assert ln_lo(M-CUT-LOW, 2*LOW)**2*(M-CUT-LOW) > (
    2*B*ln_hi(M-2*LOW, LOW)*(M-CUT))
# Marginal bound at t <= D after multiplication by t.
assert K*ln_hi(R-LOW, LOW)*LOW < (1111*B//1000)*B*R
# Cantelli for S+a with mean b and variance <= b^2/2.
# Use the decreasing function (1-s) 1_{s<=cut} to ensure a strict gap.
num = 2*(CUT-LOW)**2
den = num+LOW**2
tilt = M*num-LOW*den
assert K*mass[TOP]*LOW*tilt > Chi*M**2*B*den


def certify(lo, hi, width):
    """One certificate applies for every real roughness exponent in [lo,hi]/M."""
    assert LOW <= lo < hi <= D//2
    if lo < MIN:
        # Linear sieve comparison, valid at any s, including s > 6.
        assert hi <= MIN
        gross = up(Chi*M, lo)
        kmax = 9*B if lo < 27*M//1000 else K
        # t >= 1/3. Lower bound uses max(C(1-t)/hi,4(1-t)/(D-t)).
        bound = max(4*(M-TOP)*B//(D-TOP), 4*B+Clo*(M-D)//hi)
        assert kmax*ln_hi(2*M//3-hi, hi) <= B*bound, (lo,hi)
    else:
        gross = up(4*M*value_hi(D-lo, lo), D)
        kmax = K
    total = 0
    previous = []
    for l in range(hi, TOP, width):
        r = min(l+width, TOP)
        # For t in the current cell the older cells contribute at most past.
        # All summands have scale B^2. The new cell combines both positions.
        past = sum(k*(base+ln_hi(M-r-p, M-r-q))
                   for p, q, base, k in previous)
        if lo < MIN:
            if hi <= 36*M//1000:
                cap = max(4*(M-l)*B**2//(D-l), (4*B+Clo*(M-D)//hi)*B)
            else:
                cap = max(4*(M-l)*B**2//(D-l), Clo*(M-r)*B//hi)
        else:
            cap = 4*(M-l)*(B+jlow(D-r, hi))*B//(D-l)
        assert past <= cap, (hi, l)
        k = min(kmax, (cap-past)//ln_hi(M-2*l, l))
        assert past+k*ln_hi(M-2*l, l) <= cap
        previous.append((l, r, ln_hi(r, l), k))
        total += k*(mass[r]-mass[l])
    return total//B-gross, lo, hi, gross, total//B


if __name__ == "__main__":
    print("scale, F and f derivative checks:", B, fu, fl)
    print("b times core capacity after the tail loss, b times max marginal:",
          K*mass[TOP]*LOW*tilt//(M**2*B*den), up(K*ln_hi(R-LOW, LOW)*LOW, B*R))
    assert LOW == 2160 and MIN == 8520 and D//2 == 25260
    results = []
    for a, b, da, dx in [(LOW, 3600, 60, 120), (3600, 6600, 60, 120),
                          (6600, 7800, 30, 120), (7800, MIN, 15, 120),
                          (MIN, 10800, 15, 120), (10800, 14400, 60, 120),
                          (14400, D//2, 240, 240)]:
        rows = [certify(i, min(i+da, b), dx) for i in range(a, b, da)]
        results.extend(rows)
        print("range, count, worst (gap, lo, hi, gross, dual):",
              (a, b), len(rows), min(rows))
    assert all(x[2] == y[1] for x, y in zip(results, results[1:]))
    assert results[0][1] == LOW and results[-1][2] == D//2
    print("global margin:", min(results)[0])
    assert min(results)[0] > 39*B//1000
    assert min(x[0] for x in results if x[1]>=MIN) > 158*B//1000
