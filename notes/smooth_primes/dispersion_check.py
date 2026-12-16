# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Rational Type II inequalities and finite checks accompanying dispersion.md.

Python 3.10+, standard library only.  No parameters parsed through float.
The tests check the exponent arithmetic, not an asymptotic proof.
"""
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction as F
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O to keep assertions enabled.")

HALF, TENTH = F(1, 2), F(1, 10)
ETA = F("1e-12")
TAU = F("1e-8")
SMALL_LIMIT_INCREMENT = 4 * TAU


@dataclass(frozen=True)
class Plan:
    delta: F
    y0: F
    rho_general: F
    rho_last: F
    r: F
    periods: tuple[F, F, F]


BASE = Plan(*map(F, (".02514", ".0977", ".3017", ".299435", ".0035")),
            tuple(map(F, (".09378", ".087", ".07345"))))


def show(f):
    return str(Decimal(f.numerator) / Decimal(f.denominator))


def check(plan):
    d, y0, r = plan.delta, plan.y0, plan.r
    assert d + SMALL_LIMIT_INCREMENT < y0 < TENTH
    margins = {}

    def record(name, value):
        assert value > 0, (name, value)
        margins[name] = min(margins.get(name, value), value)

    # First Cauchy, then direct two-terminal completion.  The powers
    # of C in Z^4/(C S^4) and Z^4 C S^4/V^2 are positive.
    for y, ds in product((F(0), d + SMALL_LIMIT_INCREMENT), (0, ETA)):
        t = HALF - y
        sigma = y + d + TAU + ds
        z = d + sigma - y
        outer = HALF + d - sigma
        record("S exponent", sigma)
        record("ability to select S", F(".49") - sigma)
        record("K exponent", t - outer)
        record("same-column CRT", 1 - outer - 2 * sigma)
        record("small: diagonal", sigma - z / 2)
        record("small: short completion", outer + 4 * sigma - 4 * z)
        record("small: long completion", 2 * t - outer - 4 * sigma - 4 * z)

    for last in (False, True):
        rho_target = plan.rho_last if last else plan.rho_general
        ends = (y0, TENTH) if last else (d + SMALL_LIMIT_INCREMENT, y0)
        for y, ds, dl, dr in product(ends, (0, ETA), (0, ETA), (0, ETA)):
            rho = rho_target + dr
            sigma = y + d + TAU + ds
            mu = 2 * d + 4 * TAU + dl
            t = HALF - y
            outer = HALF + d - sigma
            z = d + sigma - y
            beta = z + mu
            m = HALF + y + beta - rho
            excess = 3 * beta + m - t - rho
            record("ability to select S", F(".49") - sigma)
            record("K exponent", t - outer)
            record("same-column CRT", 1 - outer - 2 * sigma)
            record("L inside S", sigma - mu)
            record("reduced frequency diagonal", mu - z)
            record("D inside reference C", outer - rho)
            record("real diagonal", t - rho - beta)
            record("B-term", rho - 2 * beta)
            record("C-term", t - 3 * beta)
            record("D-term", m - 2 * beta)
            if not last:
                record("general A-term", -excess)
                continue

            record("tail margin", r - excess)
            ell = t - rho
            # c, chi^{-1}, f^{-1}, gcd(u,u') each at most X^r.
            m_low = m - 4 * r
            a_min = m_low + beta - t - 7 * r
            b_min = m_low - rho
            record("A-width above cutoff", a_min - r)
            record("B-width above cutoff", b_min - r)
            assert a_min >= F(".055085") and b_min >= F(".08539")
            q_low = m_low - sum(plan.periods) - 3 * ETA
            q_high = m - sum(plan.periods)
            record("room for exceptional primes", plan.periods[0] - 6 * r)
            record("remaining period", q_low)
            record("j length above P1", ell - max(plan.periods) - ETA)
            for i, p in enumerate(plan.periods, 1):
                num = ell - p - ETA
                record(f"shift {i} net", num / 2**i - excess)
            record("completion length net", (ell - q_high / 2) / 8 - excess)
            record("completion period net", q_low / 16 - excess)
    print(f"\nType II: theta={show(HALF+d)}, eta={show(ETA)}")
    for key, value in margins.items():
        print(f"  {key:32} {show(value)}")
    return margins


def loss_check():
    # x = -log chi >= w = -log l_D >= 0. Evaluate each ray of the
    # nonnegative orthant (x-w,w,f,c,g,Yloss,gamma,h).
    for i in range(8):
        dx, w, f, c, g, dy, gamma, h = [int(i == j) for j in range(8)]
        x = dx + w
        s = 7*c + 4*x - 2*w + 2*f + 2*g + 3*dy + 2*gamma + h
        loss_a = 2*x - w + 2*f + 2*c + 2*g + dy + gamma + h
        loss_b = x - 2*w + f + c + g - gamma
        assert 0 <= loss_a <= s and 2*loss_b <= s
        assert loss_a + loss_b <= 2*s


def first_poisson_check():
    # Compare integer histograms modulo 1+z+...+z^(p-1) at z=e(1/p).
    # The scales for single and shared centered factors are p and p^2.
    total = 0
    for p in (3, 5, 7, 11):
        for a, n, nn, lam in product(range(1, p), range(p), range(p), range(p)):
            common, single, direct = [0]*p, [0]*p, [0]*p
            for m in range(p):
                x = p * (m*n % p == a)
                y = p * (m*nn % p == a)
                pos = lam*m % p
                single[pos] += (x-1) * bool(n)
                common[pos] += (x-1)*(y-1) * bool(n*nn)
                if n == nn:
                    direct[pos] += x
            if n:
                r = lam*a*pow(n, -1, p) % p
                single[r] -= p * bool(lam)
                if n == nn:
                    direct[r] -= p
                if nn:
                    s = lam*a*pow(nn, -1, p) % p
                    common[r] -= p*p * (n == nn) - p
                    common[s] += p
                    common[0] -= p * (lam == 0)
            assert len(set(single)) == len(set(common)) == len(set(direct)) == 1
            total += 1
    print("Exact first-Poisson tests:", total)


def ratio_check():
    # n=v u+F D', n'=v' u+G D'.  The two affine determinants
    # apply to C=0 and C=gamma d0 ell, respectively.
    cases = 0
    for v, w in product(range(1, 9), repeat=2):
        if gcd(v, w) > 1:
            continue
        for k, gamma, sign in product(range(-11, 12), range(1, 5), (-1, 1)):
            k0 = k % v
            f = (-k0 * pow(sign*w, -1, v)) % v
            g0 = (k0 + sign*w * f) // (sign*v)
            j1, j0 = divmod((k-k0) // (sign*v), gamma)
            g = g0 + j0 + gamma * j1
            assert sign * (v * g - w * f) == k
            assert (g - g0 - j0) % gamma == 0
            for u, d, c in product((-2, 3), (1, 5), (0, -3 * gamma)):
                n, nn = sign*v*u + f*d, sign*w*u + g*d
                det = k + c*sign*(v-w)
                assert sign*(v*(nn+c*d) - w*(n+c*d)) == det*d
                if n*(n+c*d)*nn*(nn+c*d):
                    assert F(sign*v, n+c*d)-F(sign*w, nn+c*d) == F(det*d, (n+c*d)*(nn+c*d))
                cases += 1
    print("Exact affine-coordinate tests:", cases)


if __name__ == "__main__":
    first_poisson_check()
    ratio_check()
    loss_check()
    check(BASE)
