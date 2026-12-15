"""Directed finite checks for five.md. Run with Python 3.10+ and assertions."""
from collections import Counter
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2] / "certificates" / "pulse"
sys.path.insert(0, str(root))
spec = spec_from_file_location("old_mix", root / "Chen-20261214-PulseArithmeticMix.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
b = old.base
M, W = b.M, b.W
b.H, b.D4, b.WIDTH = 817000, 375700, 9
cuts = {485000: 430000, 494500: 446500}
levels = {k: min(355500, 302500 + k*M//136) for k in range(4, 9)}


def marks(D):
    b.D = D
    assert D-cuts[D] < F(4*M, 68)
    count = Counter()
    for p, weight in b.WEIGHT.items():
        j = len(p)
        assert 0 < weight <= M and tuple(sorted(p)) == p
        assert j <= 4 and (sum(p)+j)*M < D*68
        if j <= 2:
            assert b.score(p) <= M
        hi = F((sum(p)+j)*M, 68)
        if j % 2:
            assert D-hi >= F(4*M, 68)
        for i in range(j*255+1):
            fine = F((sum(p)*256+i+j)*M, 68*256)
            if j % 2:
                move = hi > b.BETA
            else:
                if D-fine < F(8*M, 68):
                    continue
                move = fine > b.BETA
                if move and (p[0]+1)*M > 91000*68:
                    continue
            if move:
                z = F((p[0]+1)*M, 68)
                assert j >= 2 and z <= F(6*M, 68)
                assert hi-z <= 323900 and hi+z <= F(31*M, 68) < D
            else:
                assert fine <= 323900
            count[int(move)] += 1
    print("marker checks", D, count[0], count[1])


def direct():
    result = {}
    for D in (485000, 494500):
        marks(D)
        by_size = b.direct(ns=90000, nb=256)
        print("direct", D, by_size)
        result[D] = sum(by_size)
    return result


def box_check():
    # Units 10^-6. All inequalities below are sufficient, with rounding slack.
    assert 2*cuts[494500]-817000 == 76000
    assert 2*cuts[485000]-817000 == 43000 and 2*cuts[485000] < 871250
    assert (183000 + 0)//2 == 91500
    assert 76600+23500//2 == 88350
    assert 817000-485000-200 > 323900
    assert F(6*M, 68)*F(3, 4)+153200//4 < 112500
    assert 3*153200//5 < 98900
    assert F(4*112500-153200, 3) > 98900
    assert 153200-98900 == 54300 < 76600-23500//2
    assert 98900-54300 == 44600
    assert 153200-F(3, 2)*98900 == 4850 < 44600
    assert 153200-F(3, 4)*(76600-4850) < 99400
    for t, h in ((112500, 817000), (129700, 840500)):
        assert 3*485000-2*h+40 < -150000
        assert 2000+F(3, 2)*485000+2*t-M < -10000
        assert 2*t+M-F(3, 2)*h <= -500
        assert t+M//4-F(h, 2) < -30000
    assert 200-20 > 100
    # A real support pattern, rounded central exponents before a tiny perturbation.
    assert b.WEIGHT[(4, 4, 4, 4)] == 241035
    x = 70755
    assert 4*M < 68*x < 5*M
    v = [50000]*3 + [199]*258
    p = 4*x
    assert p < b.BETA and p+F(8*M, 68) < 485000
    assert all(p+sum(v[:i])+2*v[i-1] < 485000 for i in range(2, len(v)+1, 2))
    k = p+sum(v)
    left = 816800-k-p
    assert k == 484362 and left//199 == 248
    assert 100000+F(51990, 4) > 112750
    B = 100000+258*199
    z0 = 2*k-816800-B
    z = 3*199
    assert z0 == 582 and z0 <= z <= z0+485000-k
    r = 50000+min(258-3, (76600-50000)//199)*199
    assert (r, B-r, z) == (76467, 74875, 597)
    assert B-r+z+F(r, 4) < 100000
    print("repair:", k, r, B-r, z)


def reflection():
    # Three independent uses of the fourth-moment bound.
    for case, hmin, limit, gap in (("curve", 817000, 77000, 57500),
                                   ("far", 871250, 127758, 166000),
                                   ("wide", 817000, 210064, 1900)):
        maxima, gaps = [], []
        for k, s0 in levels.items():
            s = 344800 if case == "wide" else s0
            for h in (hmin, 908500, M):
                u = min(M, 2*h-817000) if case == "curve" else M
                top = F(s*u, 817000)
                for d in (F(100000), top):
                    E = max(M-h-2*d, M-2*h+F(46*M, 68),
                            2*M-3*h+2*d-F(k*M, 68), 2*M-4*h+4*d)
                    assert E <= 2*limit and d-E >= gap
                    maxima.append(E/2)
                    gaps.append(d-E)
        print(case, "max E/2, min d-E in millionths:", max(maxima), min(gaps))
    profile = [375700]*334
    costs = Counter()
    boundary = good = 0
    for t in range(1, 17):
        for p in b.partitions(68-t, 4):
            if len(p) < 3 or t > len(p):
                continue
            w = b.score(p)
            if w <= 0:
                continue
            assert p[-1] <= 45
            if t == len(p):
                boundary += 1
                continue
            good += 1
            val = b.triple(p, w, profile, 768) if len(p) == 3 else b.multiple(p, t, w)
            costs[min(p[0], 8)] += val
    print("positive boxes:", good, boundary)
    assert (good, boundary) == (39008, 3605)
    print("reference costs:", [costs[k] for k in levels])
    return {485000: sum(b.up(costs[k]*375700, levels[k]) for k in levels),
            494500: b.up(sum(costs.values())*375700, 344800)}


if __name__ == "__main__":
    assert __debug__
    print("levels in millionths:", list(levels.values()))
    box_check()
    prices = direct()
    costs = reflection()
    for degree in prices:
        net = prices[degree]-costs[degree]
        print("scale", W, "level", degree, "credit, debit, net:",
              prices[degree], costs[degree], net)
        assert net == {485000: 1263643614228, 494500: 2803576993976}[degree]
        assert net > W//100
