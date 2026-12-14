"""Alternative reflection debit via a first-pair split. Python 3.10+, no -O.
Only the three-prime groups use the enlarged profile. Remaining groups keep
their original profile and their original selection rule.
"""
from collections import Counter
from fractions import Fraction as F
from importlib.util import spec_from_file_location, module_from_spec
from math import floor
from pathlib import Path
from sys import argv

spec=spec_from_file_location("base",Path(__file__).with_name("Chen-20261214-PulseArithmetic885.py"))
base=module_from_spec(spec)
spec.loader.exec_module(base)
M=10**6


def cap(a,b,K,method):
    # Bound 2*Phi by each of the four affine inequalities in (2).
    r=a+b
    Y=(1,40-a)
    if method==0:
        ts=[(4,-2*r+100),(F(1,5),0)]
        opt=b
    else:
        ts=[(F(2,3),F(2,3)*(40-a))]
        opt=min(b,(r+b)/3,5*(b-a)/2)
    for i in [0,1]:
        for j in [0,1]:
            A,B=5-2*i+2*j,1-i+j
            rhs=M+b-(F(M,2) if i else K)-(-(b-a) if j else K)
            for t in ts:
                bound=(rhs-A*Y[1]-B*t[1])/(1+A*Y[0]+B*t[0])
                opt=min(opt,bound)
    return opt


def vertices(H,i):
    for h in [F(H),F(H+M,2),F(M)]:
        u=min(M,2*h-H)
        for alpha in [F(i),F(i+500)]:
            yield alpha+h-M,h-alpha,F(u,H)


def check(H,i,level,method):
    for a,b,z in vertices(H,i):
        D=level*z
        assert b>D+100
        r=a+b
        assert 2*D/3<r/2-200
        assert a>D/3+100
        E=2*D-r+40
        Y=D-a+40
        assert 2*E<b-100
        if method==0:
            t=max(2*(E+10),D/5)
        else:
            assert b-a>2*D/5+50
            assert 3*D<r+b-100
            t=2*Y/3
        assert base.fee(Y,t,E,b-a)<-100


def price(H,i,level):
    k=F(H-500010,level)
    assert k>F(2,3)
    if k>=1:
        return level
    s=F(H-M+i-40,level)
    excess=27*(1-k)*max(0,F(2,3)-s)**2/(4*(k-F(2,3)))
    return floor(level/(1+excess))


def adjust(H,old):
    assert H==base.H and len(old)==334
    new=[]
    used=Counter()
    for m,entry in enumerate(old):
        i=333000+500*m
        best,choice=entry,-1
        for j in [0,1]:
            v=min(cap(a,b,M-H,j)/z for a,b,z in vertices(H,i))
            assert isinstance(v,F)
            raw=floor(v)-160
            if raw<=best:
                continue
            actual=price(H,i,raw)
            if actual<=best:
                continue
            check(H,i,raw,j)
            best,choice=actual,j
        assert best>=entry
        new.append(best)
        used[choice]+=1
    return new,used


def loss(H,old,new,fine=1536):
    tab=base.group_levels(old)
    costs=Counter()
    for t in range(1,base.R//base.A+1):
        for p in base.partitions(base.R-t,base.A):
            if len(p)<3 or t>=len(p):
                continue
            weight=base.score(p)
            if weight<=0:
                continue
            if len(p)==3:
                debit=base.triple(p,weight,new,fine)
            else:
                debit=base.multiple(p,t,weight,base.group(p,t,tab))
            costs[len(p)]+=debit
    return dict(sorted(costs.items()))


def solve(H,fine=1536):
    assert __debug__
    assert 817000<=H<=890000 and fine>=512
    base.H=H
    base.D4=H-500200
    old,_=base.levels()
    new,used=adjust(H,old)
    print(H,fine,dict(used),min(new),max(new),flush=True)
    costs=loss(H,old,new,fine)
    print(costs)
    print('three',costs[3],'all',sum(costs.values()),'units',base.W)
    return sum(costs.values())


if __name__=='__main__':
    solve(int(argv[1]) if len(argv)>1 else 870000,int(argv[2]) if len(argv)>2 else 1536)
