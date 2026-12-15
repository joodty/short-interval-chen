"""Interval arithmetic for prefixes.md. Integers in units Q for logarithms."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial
from margin_check import Q,logs

def upper(y):
    assert 1<=y<=8
    return logs(y)[1] if y<=5 else logs(y/2)[1]+logs(F(2))[1]

def correction(step=200):
    # z cells of width 4/step; secondary integrals have mesh 1/step.
    assert step%4==0
    best=Q
    table=[Q]*9
    for a in range(4*step,9*step,4):
        b=a+4
        Z=F(b,step)
        t=Q-upper((Z+1)/2)
        # I2(z) increasing, use lower endpoints for each of the positive parts.
        for i in range(step,(a+step)//2):
            m=min(3*i,a+step-(i+1))
            if m>3*step:
                t+=logs(F(m,3*step))[0]//(i+1)
        # I3(Z) over the simplex, with no cutoff from the largest allowed factor.
        for i in range(2*step,b-3*step):
            t-=ceil(upper(F(i+1-step,step))*upper(F(b-2*step-i,step)),3*Q*i)
        if b>7*step:
            t-=ceil(Q*(b-7*step)**5,step**5*factorial(5)**2)
        best=min(best,t)
        table[a//step]=min(table[a//step],t)
    print('lower in successive units [4,9]',[v/Q for v in table[4:]])
    print('minimum',F(best,Q))
    return F(best,Q)

def ceil(a,b):
    return -((-a)//b)

def check():
    # Stress-test the alternating coefficient. The leading marked prime is omitted.
    cases=0; low=1
    samples=range(2,12)
    for n in (1,3,5):
        for a in combinations(samples,n):
            for fixed in ((q,1) for q in range(2,15) if q not in a):
                total=sum(a)+sum(fixed)
                if 3*fixed[0]>total:continue
                terms={}
                for mask in range(1<<n):
                    z=sorted(fixed+tuple(v for i,v in enumerate(a) if mask>>i&1),reverse=True)
                    bad=next((v for i,v in enumerate(z) if i%2==0 and sum(z[:i+1])+2*v>total),0)
                    terms[mask]=bad
                    if bad:
                        for j,v in enumerate(a):
                            if v<bad:
                                assert terms.get(mask^(1<<j),bad)==bad
                coeff=sum((-1)**mask.bit_count() for mask,v in terms.items() if not v)
                reduced=sum(-(-1)**mask.bit_count() for mask,v in terms.items() if v and v<=min(a))
                assert coeff==reduced and coeff<=1
                cases+=1
                low=min(low,coeff)
    print('subset checks',cases,'minimum coefficient observed',low)
if __name__=='__main__':
    check()
    assert correction()>F('.0216')
