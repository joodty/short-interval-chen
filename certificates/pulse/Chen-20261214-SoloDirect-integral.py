"""Directed lower check by mass packing, odds ratios and slice moments.
Only the marker table and profile data come from the candidate program.
Run with Python 3.10+ (without -O); optional argument 906 or 908.
"""
from array import array
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod, comb
from pathlib import Path
from runpy import run_path
from sys import argv

M=10**6
C=10**15
H,D,D4=(908000,468700,407800) if '908' in argv else (906000,467600,405800)
source=run_path(str(Path(__file__).with_name('Chen-20261214-SoloArithmetic.py')))
source['levels'].__globals__.update(H=H,D=D,D4=D4)
profile=source['levels']()[0]
weights=source['WEIGHT']
assert __debug__ and min(profile)>=D4

def ceil(x,y):
    return -((-x)//y)

def perm(p):
    return prod(factorial(a) for a in Counter(p).values())

def sieve(n):
    # On [j/n,(j+1)/n], s*g and s*h increase, s^{-1} decreases.
    low=[array('Q',[0 if k==0 else 4*C])*(7*n+1) for k in (0,1)]
    high=[array('Q',v) for v in low]
    for i in range(n,6*n):
        for k in (0,1):
            if i<(1+k)*n:
                continue
            lo,hi=low[k],high[k]
            lo[i+n+1]=lo[i+n]+low[1-k][i]//(i+1)
            hi[i+n+1]=hi[i+n]+ceil(high[1-k][i+1],i)
    return low[0], high[1]

def price(n=105000,m=840):
    g,u=sieve(n)
    packed={}
    out=[0]*4
    assert m<2048 and (C**3*m**2).bit_length()<192
    for p,c in weights.items():
        j=len(p)
        lower=(j%2==0)
        f=1
        for i in p:
            key=(i,lower)
            if key not in packed:
                z=0
                for k in reversed(range(i*m,(i+1)*m)):
                    q=2*k+1
                    # 2/q <= log(1+1/k) <= 2q/(q^2-1).
                    term=(2*C)//q if lower else ceil(2*C*q,q*q-1)
                    z=(z<<192)+term
                packed[key]=z
            f*=packed[key]
        p0=D*52*m-M*sum(p)*m
        den=perm(p)*C**j
        while f:
            v=f%2**192
            f>>=192
            left=p0-j*M
            assert left>0
            if lower:
                y=g[(n*left)//(4*M*m)]
                out[j]+=y*c*v*52*m//(p0*den)
            else:
                y=u[ceil(n*p0,4*M*m)]
                out[j]-=ceil(y*c*v*52*m,left*den)
            p0-=M
    return out

def log_over(a,b):
    assert a>b>0
    t=ceil(C*(a-b),a+b)
    assert 0<t<C//2
    t2=ceil(t*t,C)
    y=t
    total=0
    for i in range(10):
        total+=ceil(y,2*i+1)
        y=ceil(y*t2,C)
    return 2*(total+ceil(y*C,21*(C-t2)))

def three(p,w,n=2048):
    # u=x/(1-z), z=largest, x=smallest, y=1-z-x.
    # dmu = dlog(u/(1-u)) dz/(z(1-z)).
    i,j,k=p
    V=52*n
    result=0
    for l in range(max(k*n,V//3),(k+1)*n):
        a=V-l
        b=a-1
        d=2*a*b
        xmin=max(2*i*n*b, d-2*(l+1)*a, d-2*(j+1)*n*a)
        xmax=min(2*(i+1)*n*a, a*b, d-2*j*n*b)
        if xmax<=xmin:
            continue
        assert xmin>0
        ix=[(M*r-333000*V)//(500*V) for r in [min(l,b),min(l+1,a,V//2)]]
        assert ix[1]-ix[0]<=1
        cap=min((profile[min(t,333)] if t>=0 else D4) for t in ix)
        x=log_over(xmax*(d-xmin),xmin*(d-xmax))
        result+=ceil(4*H*w*V*x,M*cap*min(l*a,(l+1)*b))
    return result

def four(p,weight):
    k=len(p)
    t=52-sum(p)
    vol=F(sum((-1)**j*comb(k,j)*(t-j)**(k-1) for j in range(t)),factorial(k-1))
    r=F(t,k)
    v=k*r*(1-r)
    u=[1/(i+r) for i in p]
    mean=sum(u)/k
    quad=v/(2*min(p)**2)
    var=v/(k-1)*sum((x-mean)**2 for x in u)
    end=quad+v*(max(u)-min(u))
    assert vol>0 and 0<end<2
    # e^(Z+quad) <= 1+(Z+quad)+e^end*(Z+quad)^2/2, EZ=0.
    bound=1+quad+(var+quad**2)*(2+end)/(2*(2-end))
    y=F(4*H*weight*52*C,M*D4*perm(p))*vol*prod(u)*bound
    return ceil(y.numerator,y.denominator)

def walk(p,budget):
    if len(p)>=3 and budget+1<len(p):
        w=sum((-1)**k*sum(weights.get(q,0) for q in combinations(p,k)) for k in range(4))
        if w>0:
            sums[len(p)]+=(three if len(p)==3 else four)(p,w)
    for i in range(p[-1] if p else 4,budget+1):
        walk(p+(i,),budget-i)

if __name__=='__main__':
    print(H,D,D4)
    gross=price()
    print('direct',gross,sum(gross))
    sums=Counter()
    walk((),51)
    print('reflection',sorted(sums.items()),sum(sums.values()))
    print('net >=',sum(gross)-sum(sums.values()),'/',C)
    assert sum(gross)>sum(sums.values())
