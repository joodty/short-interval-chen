# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Exact vertex certificates for shear.md and parameters.md. Python >= 3.10.
An arithmetic check is not a check of the analytic arguments.
"""
from fractions import Fraction as F
from itertools import product
from decimal import Decimal
from triple_check import bounds

ZERO = F(0)
HALF = F(1, 2)
LIMIT = F(957, 1820)
E_MAX = F(".00004")
P = F(".133")
Y0 = F(".095")
YMAX = F(".1")


def display(x):
    return str(Decimal(x.numerator) / Decimal(x.denominator))


def require(test, *diagnostic):
    if not test:
        raise ArithmeticError(diagnostic)


def loss_vertices(R):
    # x, f, c, g, d_y, z_gamma, z_h, relaxed to a simplex.
    yield (ZERO,) * 7
    for i, weight in enumerate((4, 2, 7, 2, 3, 2, 1)):
        yield tuple(R / weight if j == i else ZERO for j in range(7))


def verify(theta, verbose=True, *, ETA=F("1e-12"), TAU=F("1e-8"),
           GAP=F("1e-5"), R=F(".0195"), allow_zero=False):
    require(not allow_zero or (theta == LIMIT and ETA == TAU == GAP == ZERO))
    require(ZERO <= ETA <= F("1e-12"))
    delta = theta - HALF
    y_min = delta + 4 * TAU
    require(0 < y_min < Y0 < YMAX)
    margins = {}
    cases = 0

    def save(term, value):
        require(isinstance(value, F) and (value >= 0 if allow_zero else value > 0), term, value, theta)
        margins[term] = min(margins.get(term, value), value)

    # Global eta=ETA/2. Low level .49 is below Bombieri--Vinogradov.
    save("low level", HALF - F(".49"))
    save("prime powers", 1 - F(1, 3) - theta)
    save("global smoothness", ETA - ETA/2)
    # Use the wider Type III input with eta=1e-12 even in the limit check.
    save("Type III", bounds(theta, F(".210"), eta=F("1e-12"))[2])
    save("single free slot", 1 - F(".4") - theta)
    # Small y: C_* maximizes each cost, not necessarily Z itself alone.
    for y, ds in product((ZERO, y_min), (ZERO, ETA)):
        t = HALF - y
        sigma = y + delta + TAU + ds
        z = delta + sigma - y
        save("small: choose S", F(".49") - sigma)
        save("small: K", t - theta + sigma)
        save("small: CRT", 1 - theta - sigma)
        save("small: diagonal", sigma - z/2)
        save("small: short", theta + 3*sigma - 4*z)
        save("small: long", 2*t - theta - 3*sigma - 4*z)

    for y, ds, dl, dd in product((y_min, Y0, YMAX), *((ZERO, ETA),)*3):
        t = HALF - y
        sigma = y + delta + TAU + ds
        z = delta + sigma - y
        mu = 2*delta + 4*TAU + dl
        beta = z + mu
        rho = t - beta - GAP + dd
        ell = t - rho
        mref = HALF + y + beta - rho
        excess = 3*beta + mref - t - rho
        require(excess == 6*beta + 4*y - 1 + 2*(GAP - dd))
        save("choose S", F(".49") - sigma)
        save("CRT", 1 - theta - sigma)
        save("K", t - theta + sigma)
        save("choose u", sigma - mu)
        save("frequency diagonal", mu - z)
        save("rho positive", rho)
        save("D in actual d if B nonempty", 1 - t - 2*sigma - rho)
        save("real diagonal", t - beta - rho)
        save("B term", rho - 2*beta)
        save("C term", t - 3*beta)
        save("D term", mref - 2*beta)
        if y <= Y0:
            save("A before final range", -excess)
        if y < Y0:
            continue
        save("A tail", R - excess)
        save("P1 includes exceptions", P - 6*R)
        # actual exponents after losses. All comparisons are affine on
        # a product of intervals and a simplex, testing both branches
        # of max(0, t-m) separately.
        for losses, d1, dq in product(loss_vertices(R), (ZERO, ETA), (ZERO, ETA)):
            cases += 1
            x, f, c, g, dy, gam, h = losses
            gain = 4*x + 2*f + 7*c + 2*g + 3*dy + 2*gam + h
            H = x + f + c + g
            J = H + dy + gam + h
            require(H + J <= gain <= R)
            m = mref - H
            n = beta - J       # log v0
            a = m + n - t      # log A_*
            b = m - rho + gam  # log B_*
            w = n - gam + ell + b
            require(w == beta + ell + mref - rho - H - J)
            p1 = P + d1
            # choose P2 by upward rounding to M/(P1 sqrt(W))
            q = w/2 - dq
            p2 = m - p1 - q
            require(a - b == n - ell - gam and 2*q <= w)
            save("P2 target", p2 - dq)
            save("M/P1 available", m - p1)
            save("V/T length check", ell + gam - n)
            save("F width", n - gam)
            save("G width above R", ell - R)
            save("A width above R", a - R)
            save("B width above R", b - R)
            for label, period in (("P1", p1), ("P2", p2), ("Q", q)):
                save(label + " larger than B", period - b)
                save(label + " lattice count", n + b - period - gam)
            save("Q larger than F", q - n + gam)
            save("Q larger than G", q - ell)
            save("S4 shift 1", gain + w/2 - p1 - excess)
            for cost in (gam, gam + t - m):
                save("S4 shift 2", gain + (w - 2*p2)/4 - cost/2 - excess)
                save("S4 Fourier", gain + q/8 - cost - excess)
                save("S4 delete", gain + ell/4 - 3*cost/4 - excess)
    if verbose:
        print("theta", display(theta), "local eta", display(ETA), "global eta", display(ETA/2))
        print("critical vertex visits", cases, "before checking both D branches")
        for name, value in margins.items():
            print(f"{name:34} {display(value)}")
    require(cases == 512)
    return margins


def endpoint_certificate():
    # Each individual comparison is affine in e after parametrizing the
    # other variables by their interval / simplex vertices. Nonnegativity
    # at e=0 and strict positivity at E_MAX give strict positivity on
    # (0, E_MAX]. The zero endpoint is never an admissible parameter.
    ends = []
    for e in (ZERO, E_MAX):
        result = verify(LIMIT-e/2, False, ETA=e/40_000_000, TAU=e/100,
                        GAP=e/10, R=F(".020"), allow_zero=(e == ZERO))
        ends.append(result)
    lo, hi = ends
    require(lo.keys() == hi.keys() and min(lo.values()) == 0 and min(hi.values()) > 0)
    require(lo["S4 Fourier"] == ZERO and hi["S4 Fourier"] > F("10.9")*E_MAX)
    require(lo["real diagonal"] == ZERO and hi["real diagonal"] > F(".099")*E_MAX)
    print("epsilon certificate", LIMIT, "e in (0,", display(E_MAX), "]")
    print("vanishing at excluded e=0", [k for k in lo if lo[k] == 0])
    for name in ("S4 shift 1", "S4 shift 2", "S4 Fourier", "S4 delete", "A tail",
                 "A before final range", "P2 larger than B", "Type III", "real diagonal"):
        print(name, display(lo[name]), display(hi[name]))
    print("S4 Fourier surplus/e lower bound", display(hi["S4 Fourier"]/E_MAX))


def transfer():
    theta = F(".5258")
    beta = F(".1") + F("1.5") * (F(".1") - F(".096"))
    require(beta == F(".106"))
    result = bounds(theta, F(".2098"), beta=beta)
    require(result == tuple(map(F, (".209212", ".210276", ".00011899999975"))))
    require(F("2.5")*(YMAX-F(".096")) == F(".01"))
    require(4-7*theta-3*F(".1075")-3*F(".0001")-36*F(".000001")-F("1e-12") < 0)
    for residual, gap in ((".4", "-.8806"), (".2", "-.2806")):
        require(4-7*theta-3*F(residual) == F(gap) < 0)
    print("reallocated Type III", *(display(v) for v in result))


if __name__ == "__main__":
    transfer()
    verify(F(".5258"))
    # Same fixed scheme tested at intermediate targets.
    for target in (".5253", ".5255"):
        result = verify(F(target), False)
        print(target, "minimum S4 surplus", display(min(v for k, v in result.items() if k.startswith("S4"))))
    # Limitation of this proof, at y=1/10 with overshoot and slack sent to zero.
    limit = F(".525") + F(".3")/(16*24-20)
    require(limit == F(".525") + F(3, 3640))
    require(limit == LIMIT)
    endpoint_certificate()
