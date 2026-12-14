"""Exact reflection constants, simplex vertices, and a finite projection check.

Run with Python 3 in the study directory. No network or external packages.
The small Fourier tests are numerical checks and never stand in for asymptotic estimates.
"""
from fractions import Fraction as F
from itertools import product
from math import floor, gcd, log, prod, pi
from cmath import exp


a, b = F(19, 200), F(181, 600)
h0, dmax, dmin = F(817, 1000), F(3757, 10000), F(8, 100)
kappa = dmax / h0
c = 1 - 2*b


def interval(l, m=192):
    r = (c-l)/(c*(1-l))
    coef = lo = F(0)
    for j in range(1, m+1):
        if j % 2:
            coef += 2*c**j/j
        lo += coef*r**(j+1)/(j+1)
    return lo, lo + 2*c*r**(m+2)/((1-c*c)*(m+2)*(1-r))


def out(label, l, u, base=10**13):
    def fmt(n):
        return f"{n//base}.{n%base:013d}"
    assert l <= u
    print(f"{label} in [{fmt((l*base)//1)}, {fmt(-((-u*base)//1))}]")


def constants():
    ya, za = interval(a)
    yb, zb = interval(b)
    lo, hi = ya/2-zb/6, za/2-yb/6
    assert F('0.393923444073') < lo <= hi < F('0.393923444074')
    out('I', lo, hi)
    out('debit', 4*lo/kappa, 4*hi/kappa)
    assert 4*hi/kappa < F('3.426515345313')
    out('uniform h with d cap', F(1, 2)+kappa, F(1, 2)+kappa)
    out('uniform h at A=0', F(1, 2)/(1-kappa), F(1, 2)/(1-kappa))


def vertices():
    assert a+3*b == 1
    simplex = [(1-2*b, b, b), (a, 1-a-b, b), (a, b, 1-a-b)]
    affine = [(h, d) for h in (h0, F(1)) for d in (dmin, kappa*(2*h-h0))]
    # Taking the larger trapezoid avoids a separate cap at h=0.9085.
    results = {}
    for (h,d), xyz, mask in product(affine, simplex, product([0,1], repeat=3)):
        e = 1-h-2*d+sum(m*(2*d-h+x) for m,x in zip(mask, xyz))
        results.setdefault(sum(mask), []).append((e, e-d))
    for i, vals in sorted(results.items()):
        print(f'E{i} max = {max(x for x,y in vals)}, max(E{i}-d) = {max(y for x,y in vals)}')
    assert max(x for vals in results.values() for x,y in vals) == F('0.2348')
    assert max(y for vals in results.values() for x,y in vals) == F('-0.057')
    assert dmax+F(1, 2)-h0 == F('0.0587')


def squarefree(q):
    out = []
    i = 2
    while i*i <= q:
        if q % i == 0:
            q //= i
            if q%i == 0:
                return None
            out.append(i)
        i += 1
    if q > 1:
        out.append(q)
    return out


def primitive_row(n, m, q):
    return prod((F(0) if m%p == 0 else F(int((n-m)%p == 0))-F(1,p-1))
                for p in squarefree(q))


def kernel_check():
    count = 0
    for n in range(12, 82, 2):
        for q in range(1, 65):
            if gcd(n,q) != 1 or squarefree(q) is None:
                continue
            divisors = [d for d in range(1,q+1) if q%d == 0]
            for m in range(1, n):
                # Sum the primitive blocks with all induced unit lifts.
                left = sum(F(primitive_row(n,m,r)) / prod(p-1 for p in squarefree(q//r))
                           for r in divisors)
                g = gcd(q,m)
                true = F(int((n-m)%(q//g) == 0),prod(p-1 for p in squarefree(g)))
                assert left == true >= int((n-m)%q == 0)
                count += 1
    print(f'kernel and nonunit correction checks = {count}')


def dft_check():
    edges = [(11,13,17,19), (17,19,23,29,31), (23,29,31,37,41,43)]
    bases = (10,16,22)
    ntrials = 0
    worst = 0.
    for u in (1,2,5,17,41,67):
        j = 8*u
        def g(y, p):
            return floor(u*log(p/y))
        def tone(t,m):
            return exp(2j*pi*((t*m)%j)/j)
        def chi(m):
            return (0, 1, 1j, -1j, -1)[m%5]
        triples = [(prod(t),sum(g(y,x) for x,y in zip(t,bases))) for t in product(*edges)]
        freq = [prod(sum(chi(p)*tone(t,g(y,p)) for p in edge)
                     for y,edge in zip(bases,edges)) for t in range(j)]
        for l,r in ((3200,4300), (5400,8000), (9100,9101), (20000,27000), (100,104)):
            cells = {tag for m,tag in triples if l<=m<r}
            assert len(cells) <= (u*(r-l)+l-1)//l+3
            assert all(j>k>=0 for m,k in triples)
            for m,k in triples:
                if k in cells and not (l<=m<r):
                    assert u*min(abs(m-l),abs(m-r)) < 24*prod(bases)
            quant = sum(chi(m) for m,k in triples if k in cells)
            value = sum(sum(tone(-t,k) for k in cells)*freq[t]/j for t in range(j))
            worst = max(worst,abs(value-quant))
            ntrials += 1
    assert worst < 1e-9
    print(f'discrete Fourier tests = {ntrials}, max float error = {worst:.3g}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that checks are active.')
    constants()
    vertices()
    kernel_check()
    dft_check()
