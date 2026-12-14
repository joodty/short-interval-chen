"""Reverse arithmetic test of the fixed 148 weights at rho=.817.
The hypotheses on continuous geometry are separate. This is not a
counterexample to the counting problem.
"""
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
from fractions import Fraction as F


def module(tag):
    spec = spec_from_file_location(tag, Path(__file__).with_name(
        "Chen-20261214-" + tag + ".py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run():
    assert __debug__
    cfg = module("PulseArithmetic860")
    g = module("SoloArithmeticBarrier")
    assert len(cfg.WEIGHT) == 148 and cfg.WEIGHT[()] == g.M
    assert g.A == 4 and g.R == 68 and g.MARKERS == 4 and g.W == 10**14
    g.WEIGHT = g.base.WEIGHT = cfg.WEIGHT
    h = F(817, 1000)
    direct = (80*h-9)/128
    reflect = 5*(2*h-1)/8
    assert direct == F(4403125,10**7) and reflect == F(396250,10**6)
    mass = sum(g.triple_lower(p, g.score(p)) for i in (1, 2)
               for p in g.partitions(g.R-i, g.A)
               if len(p) == 3 and g.score(p)>0)
    adjusted = 4*h*mass/reflect
    cost = adjusted.numerator // adjusted.denominator
    print("caps", direct, reflect, "units", g.W)
    print("three-axis mass >=", mass, "loss >=", cost)
    for d in (441000, 450000, 452000, 453000, 460000):
        gain = sum(g.direct_upper(d))
        print(d, "best possible gain <=", gain, "net <=", gain-cost)
        if d<=452000:
            assert gain < cost
    assert mass == 53175023382391 and cost == 438551360034457


if __name__ == "__main__":
    run()
