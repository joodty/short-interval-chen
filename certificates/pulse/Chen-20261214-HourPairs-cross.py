"""Exact checks for the signed component of the paper argument.

No computation here certifies the analytic estimates. The test of b
selection is finite and only intended to detect ordering mistakes.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from pathlib import Path
import runpy

M = 10**6


def signed(h, D, level, delta, u, suffix):
    rho = 2 * level - h
    assert rho > D - level > 0
    assert level - 301667 - rho > delta
    assert h - rho > D
    if suffix:
        # These affine upper bounds must be checked separately.
        caps = (lambda k: 2 * delta, lambda k: rho + D - k + delta)
    else:
        assert 2 * delta < 95000
        caps = (lambda k: 95000,)
    mins = [10*M] * 4
    for k, cap in product((level, D), caps):
        K = k + D - h - rho
        b = cap(k)
        a = k - rho - b
        omega = max(0, M - h + u + b - a)
        pays = (delta - K, u - 4*K, a - u - b, a - 8*K - omega)
        assert min(pays) > 0
        mins = list(map(min, zip(mins, pays)))
    print("h", h, "rho", rho, "minimum gaps", mins)
    return rho


def pairs():
    base = 817000
    exp = 117400
    # Endpoints of an affine band in (h,d).
    for h in (base, M):
        for d in (F(30000), F(375700 * (2*h - base), base)):
            E = (M-h-2*d, 2*(M-h)-95000-F(181*M,600),
                 3*(M-h)+2*d-M-95000, 4*(M-h)+4*d-2*M)
            assert max(E) <= min(2*exp, d+exp, h-d+exp)
    assert 375700*2 < base
    print("paired reflection exponent", exp)


def main_terms():
    base = Path(__file__).with_name("Chen-20261214-HourPairs.py")
    ref = runpy.run_path(str(base))
    I = ref["cap"]()
    for d, s, u in [(477000, 375700, 817000), (473200, 473200, M)]:
        gain = ref["direct"](F(d, M))
        loss = 4*I*u/s
        print("level", d, "gap >", (gain-loss)*10**9//1, "x1e-9")
        assert gain-loss > F(".0014")


def check_selection():
    primes = (2,3,5,7,11,13,17,19,23,29)
    count = 0
    for n in range(1, len(primes)+1):
        for original in combinations(primes, n):
            for cutoff in (3, 5, 7, 15, 21, 30, 70, 170):
                if prod(original) < cutoff:
                    continue
                small = tuple(p for p in original if p < cutoff)
                if prod(small) >= cutoff:
                    bset = []
                    for p in small:
                        bset.append(p)
                        if prod(bset) >= cutoff:
                            break
                else:
                    bset = [min(p for p in original if p >= cutoff)]
                b = prod(bset)
                assert b >= cutoff
                possible = []
                # Check each possible short suffix or single large element.
                for cand in [original[:j+1] for j in range(n)] + [(p,) for p in original[1:]]:
                    a = tuple(p for p in original if p not in cand)
                    if max(cand) < cutoff:
                        valid = (max(cand) < min(a, default=10**6)
                                 and prod(cand) >= cutoff > prod(cand)//max(cand))
                    else:
                        valid = (len(cand) == 1
                                 and prod(p for p in a if p < cutoff) < cutoff
                                 and cand[0] < min((p for p in a if p >= cutoff), default=10**6))
                    if valid:
                        possible.append(prod(cand))
                assert possible == [b]
                count += 1
    print("selection tests", count)


def run():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for h in (817000, 921000):
        rho = signed(h, 477000, 467000, 21000, 81000, False)
        assert rho+h-817000 == 117000
    assert M+2*477000-2*921000 < 117000
    rho = signed(871250, 473200, 452700, 41200, 164500, True)
    assert M-871250+rho == 162900
    pairs()
    main_terms()
    check_selection()


if __name__ == "__main__":
    run()
