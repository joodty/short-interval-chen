"""Independent positive power-series bounds for the reflected triple integral.

Uses exact fractions, no data files, no numerical quadrature. The accompanying
note derives the change of variable and the positive coefficient tail.
"""
from fractions import Fraction as F

A, B = F(19, 200), F(181, 600)
C = 1 - 2 * B


def integral(lo, terms=160):
    r = (C - lo) / (C * (1 - lo))
    assert 0 < r < 1
    coeff, series = F(0), F(0)
    for n in range(1, terms + 1):
        if n % 2:
            coeff += 2 * C**n / n
        series += coeff * r**(n+1) / (n+1)
    cap = 2 * C / (1 - C**2)
    tail = cap * r**(terms + 2) / ((terms + 2) * (1 - r))
    return series, series + tail


def interval(name, lo, hi):
    scale = 10**12
    l = int(lo * scale)
    u = -((-hi * scale) // 1)
    assert l <= lo * scale <= hi * scale <= u
    print(f"{name:26} [{l}, {u}] / 10^12")


def check():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    assert A + 3 * B == 1 and 0 < A < B < C < 1
    la, ua = integral(A)
    lb, ub = integral(B)
    # Integral for the all-large triples is J(B)/3.
    # Integral for exactly one designated small factor is (J(A)-J(B))/2.
    lo, hi = la / 2 - ub / 6, ua / 2 - lb / 6
    interval("all large", lb/3, ub/3)
    interval("one marked", (la-ub)/2, (ua-lb)/2)
    interval("total", lo, hi)
    for h, d, debit in [(F(".817"), F(".37624"), F("3.42245")),
                        (F("1"), F(".47355"), F("3.329"))]:
        interval(f"cost {h}", 4*h*lo/d, 4*h*hi/d)
        interval(f"min level {h}", 4*h*lo/debit, 4*h*hi/debit)
        assert 4*h*hi/d < debit
    assert 4 * F(".817") * hi / F(".37624") < F("3.421613227659840")
    assert 4 * hi / F(".47355") < F("3.327422771800441")
    assert 4 * F(".817") * hi / F(".376147") < F("3.42245")
    assert 4 * hi / F(".473324") < F("3.329")


if __name__ == "__main__":
    check()
