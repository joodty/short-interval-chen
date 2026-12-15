"""Endpoint and finite arithmetic tests for uniform.md; no floating-point tests."""
from fractions import Fraction as F
from math import gcd, lcm
from itertools import product


def check(condition):
    if not condition:
        raise ValueError("arithmetic check failed")


def exponents():
    eps = F(".0005")
    c = 2*F(".0003")+2*F(".0064")
    check(c == F(".0134"))
    for name,h,x,delta in [("near", F(".817"), F(".817"), F(".4945")),
                           ("far", F(".87125"), F(1), F(".498"))]:
        u = F(".4")*x+c
        first = u+2*delta+1-3*h+6*eps
        second = 3*u+delta-2*h+4*eps
        two = c+3*delta/2+(x-h)/2+3*eps-h
        check(max(first/2, second/2, two) < -eps)
        check(h-delta-2*eps > 1-h+2*eps)
        check(F(".008")*x > F(".0064"))
        check((x-h)/x < F(".4")/3)
        print(name, "squared exponents", first, second, "double Poisson", two)
        for eta in [F(0),F(".01")]:  # affine in eta
            q = h-x/3-eta
            check(q > delta)
            check(q+x/3-h == -eta)
            check(q+F(".3")*eta+x/3-h == F("-.7")*eta)
            check(F(".3")*eta+3*q/2+(x-h)/2+3*eta/20-h == F("-1.05")*eta)


def mass(scale=300000):
    # Lower sum for the exact integral in section 6.
    check(scale % 375 == 0)
    unit = 10**22
    total = 0
    for a in range(scale//125, scale//3):
        b = a+1
        if 5*a < scale:
            n, d = 3*scale//5, 2*scale//5-a  # left endpoint
        else:
            n, d = scale-2*b, b             # right endpoint
        u, v = n-d, n+d
        check(0 <= 2*u <= v)
        # first 24 positive terms of 2*atanh(u/v), rounded down
        term, low = unit*u//v, 0
        for j in range(1, 48, 2):
            low += 2*term//j
            term = term*u*u//(v*v)
        total += low*scale//(b*(scale-b))
    check(1000*total > 2431*unit)
    print("integral J >=", F(total,unit), "=> mass > 4.862 W asymptotically")


def reverse():
    # Includes non-squarefree d, coincidences, and d sharing factors with jN.
    count = 0
    for d, e, m in product(range(1, 97), range(1, 97), (1, 4, 18, 60, 77, 210, 30030)):
        g = gcd(d,e)
        q = lcm(d,e)
        a = m*(d-e)//g
        r = d//gcd(d,m)
        check(gcd(a,q) <= g*gcd(d,m)*gcd(e,m))
        check(gcd(a,q)*r <= q*gcd(r,e))
        count += 1
    for d, s in product(range(2, 101), repeat=2):
        if gcd(d,s) == 1:
            check((d*pow(d,-1,s)+s*pow(s,-1,d)-1) % (d*s) == 0)
    print("reverse-phase gcd inequalities checked:", count)


if __name__ == "__main__":
    exponents()
    mass()
    reverse()
