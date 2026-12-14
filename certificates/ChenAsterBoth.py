# Copyright (c) 2026 joodty
# SPDX-License-Identifier: MIT
"""Two-sided exceptional-set sieve. Rational main terms only."""
import ChenAster9145 as m

if not __debug__:
    raise RuntimeError("do not run with -O")


def certify(d, a, b):
    # Both the direct and switched sieve use level X^d.
    # At moving windows the logarithmic price is one.
    m.A, m.B, m.D, m.H, m.D4 = a, b, d, m.M, d
    assert d > 435625 and 2*d < m.M
    assert a > 90000 and b > 190000 and a+b > 334000
    table = [d]*334
    low = m.direct(50000)
    c0 = m.triples(False, table)
    c1 = m.triples(True, table)
    c4 = m.quartet()
    print("six-place parameters", a, b, d, "exception exponent", 2*d-742500)
    print("scale", m.T, "direct >=", low, "losses <=", c0, c1, c4)
    net = low-c0-c1-c4
    print("net >=", net, "/", m.T)
    return net


def anchor(d, sw):
    m.A, m.B, m.D, m.H, m.D4 = 92000, 293000, d, 817000, sw
    assert 2*sw < m.H and d < m.M//2
    table = [sw]*334
    low = m.direct(50000)
    c0 = m.triples(False, table)
    c1 = m.triples(True, table)
    c4 = m.quartet()
    print("anchored direct, switch, direct exponent", d, sw, 2*d-m.H)
    print("scale", m.T, "direct >=", low, "losses <=", c0, c1, c4)
    net = low-c0-c1-c4
    print("net >=", net, "/", m.T)
    assert 4*sw+5*(m.M-m.H)-2*m.M < 3*(2*d-m.H)
    assert 2*(2*d-m.H) < m.H-501000
    assert 2*sw+m.M-m.H < m.M
    return net


if __name__ == "__main__":
    assert certify(473500, 92000, 293000)*1000 > 20*m.T
    assert anchor(478500, 376000)*1000 > 20*m.T
