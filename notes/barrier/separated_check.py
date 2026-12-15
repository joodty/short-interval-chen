"""Exact finite checks of the separated positive sums in separated.md.

The cutoff profile here is a rational interpolant (the identities use only
its range and plateau). No statistical estimate about primes is tested.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod, isqrt
from random import Random


def require(condition, memo):
    if not condition:
        raise ArithmeticError(memo)


def primes(n):
    a = bytearray([1])*(n+1)
    for i in range(2, isqrt(n)+1):
        if a[i]:
            a[i*i:n+1:i] = bytes((n-i*i)//i+1)
    return [p for p in range(2,n+1) if a[p]]


def partitions(ps):
    for j in range(len(ps)+1):
        for a in combinations(ps,j):
            yield a, tuple(p for p in ps if p not in a)


def exercise(ps, totals, broad=False):
    m = prod(ps)
    r = (3*m+1)//2
    degree, power = (3,1) if broad else (5,2)
    rr = r**power
    if 4**degree > rr:
        return 0
    p_small = {p for p in ps if p**degree <= r}
    p_large = {p for p in ps if (4*p)**degree > rr}

    @lru_cache(None)
    def phi(n):
        t = (4*n)**degree
        if t <= rr:
            return F(1)
        if t >= (2**degree)*rr:
            return F(0)
        return F((2**degree)*rr-t,(2**degree-1)*rr)

    def u(d):
        return 1-phi(d)

    # The original signed divisor expression, before pairing.
    direct = F(0)
    oriented = F(0)
    ordered = [F(0) for _ in range(5)]
    for a,b in partitions(ps):
        aa,bb = prod(a),prod(b)
        direct += (-1)**len(a)*phi(aa) - u(aa)*u(bb)/2
        even_a, even_b = len(a)%2 == 0, len(b)%2 == 0
        small_a = p_small.intersection(a)
        terms = [F(0) for _ in range(4)]
        if even_a and even_b:
            terms[0] = u(aa)*u(bb)
        # Integral t^(nu(a)-1) t^nu(b) equals 1/nu(ab).
        if small_a and not even_a and even_b:
            terms[1] = sum(u(aa//p) for p in small_a)*u(bb)/len(p_small)
        if small_a and even_a and not even_b:
            terms[2] = u(aa)*u(bb)*sum(1+phi(aa//p) for p in small_a)/len(p_small)
        if (not broad and len(a)==1 and len(b)==2 and not p_small and a[0] in p_large):
            terms[3] = F(2,1+len(p_large.intersection(b)))
        if broad:
            da = sum((phi(aa//p) for p in small_a),F(0))
            db = sum((phi(bb//p) for p in p_small.intersection(b)),F(0))
            ratio = (da-db)/len(p_small) if p_small else F(0)
            require(-1 <= ratio <= 1, "orientation")
            oriented += u(aa)*u(bb)*(1+(-1)**len(a)*(1+ratio))/2
        for i,t in enumerate(terms):
            if t:
                require(t>0 and (4*min(aa,bb))**degree>rr, (ps,a,b,t))
                ordered[i] += t
    if not broad and len(ps)==3 and not p_small and not p_large:
        ordered[4] = F(2)
    require(direct + sum(ordered) == int(len(ps)==1), (ps,direct,ordered))
    if broad:
        require(oriented == sum(ordered), (ps,ordered,oriented))
    for i, t in enumerate(ordered):
        totals[i] += int(t>0)
    if len(ps)==2:
        require(not any(ordered), "semiprime survived")
    return 1


def central(m=600000):
    # area with t in [1/5,1/3], a=max(t,3/5-t)
    # integrate log((1-t-a)/a)/(t*(1-t)). Enclose both directions.
    require(m%30==0, "grid")
    unit=10**22

    def logarithm(q):
        a=max(q,3*m//5-q)
        n=m-q-a
        u,v=n-a,n+a
        require(0<=3*u<=v, "log series")
        t = unit*u//v
        s = 0
        for j in range(1,65,2):
            s += 2*t//j
            t = t*u*u//(v*v)
        return s

    lo=hi=0
    for a in range(m//5,m//3):
        b=a+1
        x,y=logarithm(a),logarithm(b)
        lo += min(x,y)*m//(b*(m-b))
        hi += -(-((max(x,y)+200)*m)//(a*(m-a)))
    require(lo*100000>9300*unit and hi*100000<9302*unit,(lo,hi))
    print("central triple integral in", F(lo,unit), F(hi,unit))


def main(broad):
    totals=[0]*5
    cases=0
    pr=primes(30000)
    for k in range(1,6):
        for ps in combinations(pr[:13],k):
            if (3*prod(ps)+1)//2 < 32:
                continue   # Y must be at least 1
            cases+=exercise(ps,totals,broad)
    # Central all-three-small examples need fairly large integers at the 1/4 cutoff.
    rng=Random(81787125)
    for k in range(3,11):
        for _ in range(20):
            cases+=exercise(tuple(sorted(rng.sample(pr,k))),totals,broad)
            ps=tuple(sorted(rng.sample(pr[:6],k//2)+rng.sample(pr[12:],k-k//2)))
            cases+=exercise(ps,totals,broad)
    for ps in [(2,3,5,7,11,13,17,19,23,29),(2,3,5,7,11,13,17,19,23),
               (2,101,103),(3,5,71),(2,3,1031),(2,3,5,7,101),(5,17,41,127,241)]:
        cases+=exercise(ps,totals,broad)
    require(min(totals[:3] if broad else totals)>0,totals)
    require(not broad or totals[3:]==[0,0], "extra terms")
    print("one-sided Mobius test" if broad else "narrow factor range")
    print("squarefree cases", cases, "branch occurrences", totals)



if __name__=="__main__":
    main(False)
    main(True)
    central()
    print("PASS. Finite identities and integral bounds only.")
