# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Exact finite checks for the shearing lattice. No floating point.

h=(f,g,b), Lambda(T) = Z(v,w,a) modulo T, w=v'. The two counters
below are independent: enumerate the line, or reconstruct from minors.
The tested divisor weight d dominates sqrt(d). The script does not
certify the analytic estimates or the choice of scales in a prime sum.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import gcd


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def divisors(n):
    return [k for k in range(1, n + 1) if n % k == 0]


def ceil_div(n, d):
    return -(-n // d)


@dataclass(frozen=True)
class Box:
    v: int
    w: int
    gamma: int
    length: int
    width: int
    start: int
    count: int
    period: int
    remaining: int


def direct(box, d):
    v, w, gamma, length, width = box.v, box.w, box.gamma, box.length, box.width
    t = box.period * d
    hits = set()
    for a in range(box.start, box.start + box.count):
        line = {(v*i % t, w*i % t, a*i % t) for i in range(t)}
        check(len(line) == t, box)
        for i, j in product(range(ceil_div(1-v, gamma), ceil_div(v, gamma)),
                            range(-length, length + 1)):
            f, g = gamma*i, gamma*j
            for b in range(-width, width + 1):
                if not (f or g or b):
                    continue
                if (f % t, g % t, b % t) in line:
                    hits.add((a, f, g, b))
    return hits


def reconstruct(box, d):
    v, w, gamma, length, width = box.v, box.w, box.gamma, box.length, box.width
    t = box.period * d
    lo, hi = box.start, box.start + box.count - 1
    # |n| <= 3vL/T. The excluded n=0 would force f=g=b=0.
    stop = 3 * v * length // t
    hits = set()
    for n in range(-stop, stop + 1):
        if not n:
            continue
        r = gcd(v, gamma*n)
        residue = (-gamma*n*t*pow(w, -1, v)) % v
        # At most two f in the open interval (-v,v), even if (v,T)>1.
        for f in (residue - v, residue):
            g = (gamma*n*t + w*f) // v
            check(v*g - w*f == gamma*n*t)
            if abs(f) >= v or abs(g) > gamma*length or f % gamma or g % gamma:
                continue
            # m=(v*b-a*f)/T lies in a translated interval. Bounding |m|
            # instead of its interval length would fail for large |lo|.
            mlo = ceil_div(-v*width - max(lo*f, hi*f), t)
            mhi = (v*width - min(lo*f, hi*f)) // t
            check((mhi - mlo) * t <= 3*v*width, box)
            for m in range(ceil_div(mlo, r)*r, mhi + 1, r):
                # w*m = a*gamma*n (mod v); the reduced modulus can equal 1.
                modulus = v // r
                offset = w*(m // r)*pow(gamma*n // r, -1, modulus) % modulus
                first = lo + (offset - lo) % modulus
                for a in range(first, hi + 1, modulus):
                    b, rem = divmod(t*m + a*f, v)
                    check(rem == 0 and (w*b-a*g) % t == 0, box, n, m, a)
                    if abs(b) <= width:
                        hits.add((a, f, g, b))
    return hits


def verify(box):
    v, w, gamma, length, width = box.v, box.w, box.gamma, box.length, box.width
    a_len, p, q = box.count, box.period, box.remaining
    check(gcd(v, w) == 1 and abs(w) <= 2*v)
    check(gcd(gamma, p*q) == gcd(p, q) == 1)
    check(1 <= a_len <= width < p and v <= gamma*length and v*width >= gamma*p)
    volume = F(v*length*width, gamma)
    tau = len(divisors(v))
    total, weighted = 0, 0
    for d in divisors(q):
        t = p*d
        hits = direct(box, d)
        other = reconstruct(box, d)
        check(hits == other, box, d, (hits ^ other))
        # Sum gcd(v,gamma*n) by divisors, then count m and a by intervals.
        nmax = F(3*v*length, t)
        sum_gcd = sum(gcd(v, gamma*n) for n in range(1, int(nmax) + 1))
        check(sum_gcd <= nmax * gamma * tau)
        upper = 4*nmax*(F(1, a_len) + F(gamma*tau, v)
                        + 3*F(width, t)*(1 + F(v, a_len)))
        check(F(len(hits), a_len) <= upper, box, d)
        check(upper*d*p*p / volume <= 48*gamma*tau*(1 + F(v, a_len)))
        total += len(hits)
        weighted += d*len(hits)
    check(F(weighted*p*p, a_len)/volume
          <= 48*gamma*tau*len(divisors(q))*(1 + F(v, a_len)))
    return total, weighted


def cases():
    # Include both signs of w, translated A intervals and shared divisors
    # of v with gamma, P, or d. Real use on the final good primes is easier.
    for v, gamma, p in product(range(2, 10), range(1, 4), (3, 4, 5, 7, 9, 10)):
        if gcd(gamma, p) != 1 or v*(p - 1) < gamma*p:
            continue
        q = next(n for n in (6, 10, 15, 21, 35, 55, 77) if gcd(n, p*gamma) == 1)
        width = p - 1
        length = ceil_div(v, gamma) + 1
        for w, start, count in ((v-1, 0, width), (v+1, 10**25+1, 1),
                                (-v-1, -10**25, ceil_div(width, 2))):
            yield Box(v, w, gamma, length, width, start, count, p, q)


if __name__ == "__main__":
    count = total = weighted = 0
    for case in cases():
        hits, d_hits = verify(case)
        total += hits
        weighted += d_hits
        count += 1
    check(weighted > total > count > 0)
    print(f"Lattice boxes: {count}. Nonzero steps summed over d: {total}. "
          f"Weighted by d: {weighted}.")
