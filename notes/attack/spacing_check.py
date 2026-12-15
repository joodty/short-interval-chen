"""Finite checks for spacing.md. Standard library only. No files written."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import factorial, gcd, lcm, prod


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def phi(ps):
    return prod(p - 1 for p in ps)


def kernel(ps, t):
    return prod((p if t % p == 0 else 0) - 1 for p in ps)


def crt():
    # Numerator of K_v is kernel(ps,t), denominator is v.
    p = 13
    labels = tuple(subsets((3, 5, 7, 11)))
    hits = full = 0
    for dp in labels:
        d = prod(dp)
        for sp in labels:
            s = prod(sp)
            length = lcm(d, s)
            ts = tuple(n - p for n in range(2, 2 * length + 1, 2)
                       if (n - p) % s == 0 and gcd(n, d) == 1)
            folded = F(0)
            for vp in subsets(dp):
                v = prod(vp)
                actual = F(sum(kernel(vp, t) for t in ts), length * v)
                expected = F(1, s)
                for q in dp:
                    if q in vp:
                        expected *= F(q - 1, q) if q in sp else F(1, q * q)
                    elif q not in sp:
                        expected *= F(q - 1, q)
                assert actual == expected
                hits += 1
                if v % s == 0:
                    folded += F(v, d) * actual
            if d % s == 0:
                assert folded == F(phi(sp), s * d)
                full += 1
    print("CRT complete means and folded coefficients:", hits, full)


def admissible(row, start, D):
    for index, p in enumerate(row, 1):
        start *= p
        if index % 2 and start * p**2 > D:
            return False
    return start <= D


def upper_tails():
    # A marked row with first two ordinary primes r>q, and a seven-prime
    # unmarked row. Both start the tail at the next checked (odd) position.
    samples = 0
    for mark, head in [(47, (29, 23)), (1, (43, 41, 37, 31, 29, 23, 19))]:
        s = mark * prod(head)
        extras = tuple(q for q in (17, 13, 11, 7, 5, 3) if q < min(head))
        for level in (1, 26, 27, 124, 125, 374, 375, 2048, 4095):
            D = level * s + 1
            if mark == 1:
                prefix = head[0]
                left = head[1:]
            else:
                prefix = mark
                left = head
            if not admissible(left, prefix, D):
                continue
            assert s * min(head)**3 > D
            harmonic = F(0)
            for tail in subsets(extras):
                ok = admissible(tail, 1, D // s)
                assert ok == admissible(left + tail, prefix, D)
                if ok:
                    harmonic += F((-1)**len(tail), prod(tail))
            assert harmonic >= prod(F(q - 1, q) for q in extras)
            samples += 1
    assert samples >= 4
    print("upper-tail samples:", samples)


def constants():
    assert 6 * 61100 < 371240 < 7 * 61000
    assert 8 * 61100 < 498000 < 10 * 61000
    assert 7 * 61000 + 95000 > 498000
    assert 17 * 61000 > 1000000
    assert 371100 < 371240 < 371300
    assert 437400 + 498000 < 1000000
    assert 371300 - 2 * 95000 > 95000
    assert F("13.4") * F(2, 27) < 1
    # gamma_E < H_1024-log(1024); positive partial sum for log 2.
    log2_lower = 2 * sum(F(1, (2*i+1) * 3**(2*i+1)) for i in range(8))
    g = sum(F(1, k) for k in range(1, 1025)) - 10 * log2_lower
    assert 0 < g < F(".578")
    e_lower = sum((-g)**i / factorial(i) for i in range(8))
    assert 3 * e_lower > F("1.68")


def inner_boxes():
    # Exponents measured in millionths. All cells have half-open faces.
    U, step = 1_000_000, 500
    counts = Counter()
    for x in range(20000, 95000, step):
        for y in range(x + step, 95000, step):
            start = max(371300 - x - y, 498100 - 4*x - y)
            stop = min(345900 - step, 497900 - 3*y - 4*step,
                       437400 - x - y - 3*step, 371100 - y - 2*step)
            for z in range(start, stop + 1, step):
                low = x + y + z
                assert 20000 <= x < x + step <= y < y + step <= 95000
                assert 181300 <= z and z + step <= 345900
                assert 371300 <= low and low + 3*step <= 437400
                assert low + 3*x >= 498100
                assert z + 3*y + 4*step <= 497900
                assert z + y + 2*step <= 371100
                counts[498000 - low] += 1
    volume = sum(F(n * step**3, U**2 * gap) for gap, n in counts.items())
    assert sum(counts.values()) == 364708
    assert F(".000432714") < volume < F(".000432715")
    gain = F("13.4") * F("1.68") * volume
    assert gain > F(".00972")
    assert F(".995") * F(".00972") > F(".0096") + F(".00007")
    mixed = F(".49") * F(".995") * F(".00972")
    assert mixed == F(".004738986") > F(".00473") + F(".000008")
    print("inner boxes:", sum(counts.values()))
    print("lower integral, gain, gain at .995:", *(f"{float(v):.12f}" for v in
          (volume, gain, F(".995") * gain)))


if __name__ == "__main__":
    constants()
    crt()
    upper_tails()
    inner_boxes()
