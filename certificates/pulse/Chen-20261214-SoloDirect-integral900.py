"""Directed lower check by mass packing, odds ratios and slice moments.
Only the marker table and profile data come from the candidate program.
Run with Python 3.10+ (without -O); optional argument 898 or 900.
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
H,D,D4=(898000,463450,397800) if '898' in argv else (900000,464500,399800)
R=68
beta=323900
max_single=91000
source=run_path(str(Path(__file__).with_name('Chen-20261214-SoloArithmetic900.py')))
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
    low=[array('Q',[0 if k==0 else 4*C])*(8*n+1) for k in (0,1)]
    high=[array('Q',v) for v in low]
    for i in range(n,7*n):
        for k in (0,1):
            if i<(1+k)*n:
                continue
            lo,hi=low[k],high[k]
            lo[i+n+1]=lo[i+n]+low[1-k][i]//(i+1)
            hi[i+n+1]=hi[i+n]+ceil(high[1-k][i+1],i)
    return low[0], high[1]

def price(n=105000,m=640):
    g,u=sieve(n)
    packed={}
    out=[0]*5
    assert m<2048 and (C**4*m**3).bit_length()<256
    for p,c in weights.items():
        j=len(p)
        lower=(j%2==0)
        assert tuple(sorted(p))==p and j<=4 and all(i>=4 for i in p)
        assert c>0 and (sum(p)+j)*M<D*R
        if j==1:
            assert M>=c
        if j==2:
            assert c<=weights[(p[0],)]+weights[(p[1],)]
        def can_transfer():
            return bool(p) and (p[0]+1)*M<=R*max_single and (sum(p[1:])+j-1)*M<=R*beta
        if not lower and (sum(p)+j)*M>R*beta:
            assert can_transfer() and (sum(p)+j+p[0]+1)*M<=D*R
        f=1
        for i in p:
            key=(i,lower)
            if key not in packed:
                out_bytes=bytearray()
                for k in range(i*m,(i+1)*m):
                    q=2*k+1
                    term=(2*C)//q if lower else ceil(2*C*q,q*q-1)
                    out_bytes.extend(term.to_bytes(32,'little'))
                packed[key]=int.from_bytes(out_bytes,'little')
            f*=packed[key]
        blocks=1+j*(m-1)
        raw=f.to_bytes(32*blocks,'little')
        den=perm(p)*C**j
        for k in range(blocks):
            v=int.from_bytes(raw[32*k:32*(k+1)],'little')
            right=D*R*m-M*(sum(p)*m+k)
            left=right-j*M
            assert left>0
            if lower:
                if left<8*M*m:
                    continue
                if D*R*m-left>beta*R*m:
                    if not can_transfer() or (p[0]+1)*M*m>left:
                        continue
                y=g[(n*left)//(4*M*m)]
                out[j]+=y*c*v*R*m//(right*den)
            else:
                y=u[ceil(n*right,4*M*m)]
                out[j]-=ceil(y*c*v*R*m,left*den)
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
    V=68*n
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
    t=68-sum(p)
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
    y=F(4*H*weight*68*C,M*D4*perm(p))*vol*prod(u)*bound
    return ceil(y.numerator,y.denominator)

inc=[[] for _ in range(R)]
counts=[0]*R
for q,w in weights.items():
    if q:
        inc[q[-1]].append(((-1)**len(q)*w, tuple(Counter(q[:-1]).items())))
def walk(p,budget,score=M):
    if len(p)>=3 and budget+1<len(p) and score>0:
        sums[len(p)]+=(three if len(p)==3 else four)(p,score)
        cases[len(p)]+=1
    for i in range(p[-1] if p else 4,budget+1):
        w=score
        for f,needs in inc[i]:
            for b,k in needs:
                f*=comb(counts[b],k)
            w+=f
        if len(p)<2:
            assert w<=M
        counts[i]+=1
        walk(p+(i,),budget-i,w)
        counts[i]-=1

if __name__=='__main__':
    print(H,D,D4)
    gross=price()
    print('direct',gross,sum(gross))
    sums=Counter()
    cases=Counter()
    walk((),67)
    print("positive",sorted(cases.items()))
    print('reflection',sorted(sums.items()),sum(sums.values()))
    print('net >=',sum(gross)-sum(sums.values()),'/',C)
    assert sum(gross)>sum(sums.values())
