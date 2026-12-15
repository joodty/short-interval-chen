"""Small exact checks for fullmom.md, not verification of asymptotic estimates."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm


def run():
    assert F(1, 10**6 * 2**96) - F(2, 10**40) > F(1, 10**37)
    assert F(2, 10**42) < F(1, 10**40)
    assert F(".004") - F(1, 10**40) > F(".0039")
    assert F(".0039")*F(99, 2) > F(".184")
    checks = 0
    for a, b, q in product(range(1, 18), range(1, 23), range(1, 16)):
        Q = lcm(a, b)
        period = lcm(q, a, b)
        E = q//gcd(q, Q)
        cnt = [0]*q
        for k in range(E):
            cnt[(Q*k) % q] += 1
        for r, n in enumerate(cnt):
            expected = F(int(r % gcd(q, Q) == 0), period)
            assert F(n, period) == expected
            checks += 1
    print("CRT progression means:", checks)
    w = (2, 7, 3, 11, 1)
    b = (-4, 9, -7, 1, 11)
    n = 0
    for s in product((F(0), F(1,2), F(1), F(3,2), F(2)), repeat=len(w)):
        v = sum(m*(x-1)**2 for m, x in zip(w,s))
        assert v == sum(m*x*x for m,x in zip(w,s))-2*sum(m*x for m,x in zip(w,s))+sum(w)
        diff = sum(m*(x-1)*f for m,x,f in zip(w,s,b))
        assert diff**2 <= v*sum(m*f*f for m,f in zip(w,b))
        n += 1
    print("two-sided energy and signal checks:", n)


if __name__ == "__main__":
    run()
