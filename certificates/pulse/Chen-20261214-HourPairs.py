"""Integer checks for Chen-20261214-HourPairs.md.

Run with Python 3.10+ from the research directory. The previous directed
Rosser integral and the independent reflected positive series are used
unchanged. These calculations certify constants, not analytic estimates.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy

import ChenAster9145 as z


def direct(d):
    old = z.M, z.D, z.A, z.B
    try:
        z.M = 3 * 10**6
        z.D, z.A, z.B = (int(z.M * x) for x in (d, F(19, 200), F(181, 600)))
        assert z.D == d * z.M and z.A + 3 * z.B == z.M
        assert 4 * z.A < z.D < 6 * z.A and z.D - z.B < 3 * z.A
        return F(z.direct(50_000), z.T)
    finally:
        z.M, z.D, z.A, z.B = old


def cap():
    src = Path(__file__).with_name("Chen-20261214-HourTransfer.py")
    integrals = runpy.run_path(str(src))
    calc = integrals["integral"]
    _, ua = calc(F(19, 200))
    lb, _ = calc(F(181, 600))
    top = F(".393923444074")
    assert ua / 2 - lb / 6 < top
    return top


def run():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    I = cap()
    def show(v, up=False):
        n = v * 10**12
        return -((-n) // 1) if up else n // 1
    print("Units for the three right-hand columns: 1e-12")
    print("setting D s_at_base direct_lower debit_upper gap_lower")
    params = [
        ("short", ".477", ".37624", ".817", "3.42794", "3.42161"),
        ("origin", ".4744", ".38290", ".817", "3.36352", "3.36209"),
        ("moving", ".4732", ".4732", "1", "3.33306", "3.32988"),
    ]
    for label, d, s, u, low, hi in params:
        floor = direct(F(d))
        cost = 4 * F(u) * I / F(s)
        gap = floor - cost
        print(label, d, s, show(floor), show(cost, True), show(gap))
        assert F(low) <= floor and cost <= F(hi)
        assert F(low) - F(hi) > F(".001")
        assert gap > F(".001")
    assert F("2.41") * F(".383") < F("0.95")
    assert F(".35") + F(".03") + F(".002") < F(".383")
    assert F(".183") + F(".08") + F(".002") < F(".383")
    assert 2 * F(".4744") - F(".817") == 2 * F(".3829") + 1 - 2 * F(".817") == F(".1318")
    assert 2 * F(".4732") + 1 - 2 * F(".87125") == F(".2039")
    assert 2 * F(".477") - F(".650") == F(".304")


if __name__ == "__main__":
    run()
