"""Directed budget for the 0.102 multi-marker exceptional-set candidate.

Only finite comparisons. Analytic inputs are documented in the companion note.
Run with python -B and enabled assertions. Standard library and the local
SoloArithmetic900 and ChenAster9145 certificates only.
"""
from collections import Counter
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

spec = spec_from_file_location("old_solo", Path(__file__).with_name("Chen-20261214-SoloArithmetic900.py"))
base = module_from_spec(spec)
spec.loader.exec_module(base)
M, W = base.M, base.W
H0, D, D0, MAXH = 817000, 473000, 459500, 922000
EXP = 102000
ETA, DELTA, SHIFT = 100, 28000, 109000
R, A, BETA = base.R, base.A, base.BETA
LEVELS = [356900, 364250, 368000]
COMMON = 375700
NB = 256


def markers():
    assert R == 68 and A == 4 and BETA == 323900
    assert D-D0 < F(A*M,R)
    assert 2*DELTA < F(A*M,R)
    assert D0-BETA-(2*D0-H0) > DELTA
    assert D0 > F(31*M,R)
    counts = Counter()
    for p,w in base.WEIGHT.items():
        j = len(p)
        assert 0 < w <= M and sorted(p) == list(p)
        assert j <= 4 and (sum(p)+j)*M < D*R
        if j <= 2:
            assert base.score(p) <= M
        smax = F((sum(p)+j)*M,R)
        if j%2:
            assert D-smax >= F(A*M,R)
        for l in range(max(0,j*(NB-1))+1):
            shi = F((sum(p)*NB+l+j)*M,R*NB)
            if j%2:
                move = smax > BETA
            else:
                if D-shi < F(2*A*M,R):
                    continue
                move = shi > BETA
                if move and (p[0]+1)*M > 91000*R:
                    continue
            if move:
                upper = F((p[0]+1)*M,R)
                assert j >= 2 and upper <= F(6*M,R)
                assert smax-upper <= BETA
                assert smax+upper <= F(31*M,R)
            else:
                assert shi <= BETA
            counts[int(move)] += 1
    print("active mark ranges, ordinary / moving",counts[0],counts[1])


def direct_geometry():
    assert M+2*D-2*MAXH <= EXP
    for h in (F(H0),F(M+H0,2),F(2*D0),F(MAXH)):
        rho=max(0,2*D0-h)
        assert rho+min(h-H0,M-h) <= EXP
        assert 4*h-3*M-rho >= 140000
    for mult in (4,6):
        alpha=F(mult*M,R)
        hmin=F(H0) if mult==4 else 2*D0-alpha
        records=[]
        for h in (hmin,F(2*D0),F(MAXH)):
            rho=max(0,2*D0-h)
            if mult==6:
                assert rho<=alpha
            for k in (F(D0),F(D)):
                astar=k-rho-alpha
                kappa=k+D-h-rho
                omega=max(0,M-h+SHIFT+alpha-astar)
                assert astar-SHIFT-alpha-2*ETA>0
                margins=(ETA,(DELTA-kappa)/2-ETA,SHIFT/F(4)-kappa-ETA,
                         (astar-omega)/8-kappa-F(7*ETA,4))
                assert min(margins)>0
                records.append(margins)
        print("direct alpha",mult,"/68, margins in millionths",
              [str(min(terms)) for terms in zip(*records)])


def reflection_geometry():
    for num,s in zip((4,5,6),LEVELS):
        for h in (F(H0),F(M+H0,2),F(M)):
            dmax=F(s,H0)*min(M,2*h-H0)
            for d in (F(80000),dmax):
                vals=(M-h-2*d,M-2*h+F(46*M,R),
                      2*M-3*h+2*d-F(num*M,R),2*M-4*h+4*d)
                assert max(vals)<=2*EXP and max(vals)<d-1000


def reflection_cost():
    profile=[COMMON]*334
    costs=Counter()
    counts=Counter()
    boundary=Counter()
    for t in range(1,17):
        for p in base.partitions(R-t,A):
            m=len(p)
            if m<3 or t>m:
                continue
            w=base.score(p)
            if w<=0:
                continue
            assert p[-1]<=45
            if t==m:
                boundary[m]+=1
                continue
            if m==3:
                price=base.triple(p,w,profile,768)
            else:
                price=base.multiple(p,t,w)
            costs[min(p[0],6)]+=price
            counts[m]+=1
    print("positive volume by m",dict(sorted(counts.items())))
    print("boundary t=m by m",dict(sorted(boundary.items())))
    print("common debits",dict(sorted(costs.items())))
    return sum(base.up(costs[i]*COMMON,s) for i,s in zip((4,5,6),LEVELS))


def run():
    assert __debug__
    base.WIDTH=9
    base.D=D
    base.H=H0
    base.D4=COMMON
    markers()
    direct_geometry()
    reflection_geometry()
    prices=base.direct(ns=90000,nb=NB)
    print("scale",W,"direct",prices,sum(prices),flush=True)
    debit=reflection_cost()
    print("debit",debit,"net lower",sum(prices)-debit)
    assert sum(prices)-debit > 15*W//1000


if __name__=="__main__":
    run()
