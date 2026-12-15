"""Finite checks for triple_band.md. Run Python -B with NumPy.
All decisions and cost bounds use exact integers or rational numbers.
"""
from fractions import Fraction as F
from math import factorial
from collections import Counter
from triple_check import boxes, region, dickman
from triple_four import sign
import numpy as np
from itertools import product
def levels(ell,x,y,z,h=500):
    # Vector: x,y,z same shape. cover short edges from a=.37125 down.
    d=x+y+z+ell+4*h
    lets=(ell,x,y)
    rows=[]
    for sel in range(1,8):
        inner=tuple(v for j,v in enumerate(lets) if sel>>j&1)
        v=sum(inner)+h*len(inner)
        u=d-v
        a0=u+10
        base=2*d+4*v
        best=a0
        for C in product((0,1,2),repeat=len(inner)):
            t=sum(m*i for m,i in zip(C,inner))
            Tm=t+h*sum(C)
            nu=np.maximum(0,base+Tm-1356250+20)
            a1=742500-d-v+t-nu-10
            B=base+Tm-1742500+2*nu+np.maximum(0,500000-2*v-Tm)+np.maximum(0,Tm+2*d-1000000)
            best=np.where((nu<=128750)&(B<=-20),np.maximum(best,a1),best)
        rows.append((a0,best))
    a=np.full_like(d,371250)
    for turn in range(7):
        for a0,best in rows:
            a=np.where((best>=a)&(a0<a),a0,a)
    return a+128750

U=10**6
scale=10**20


def fee(t,d):
    T=F(t,U)
    k=5*T-2
    L=1-2*T
    M=(3*T-1)**2/(6*L*T*T)
    def vertex(a,b):
        g,h=L+k*a,L+k*b
        return 1/(g*h*(F(871247-d,U)-g-h))
    common=vertex(0,F(1,2))+vertex(F(1,2),F(1,2))
    J=(common+vertex(F(1,4),F(1,4)))/48+(common+vertex(F(1,3),F(2,3)))/72
    S=F(6,5)*k*k*J
    return M,S


def up(a,b):
    return -((-a)//b)


def scan():
    x0,y0,z0,h=np.array([b for b in boxes() if region(*b)],dtype='int64').T
    assert len(x0)==44960 and np.all(h==500)
    # Reorder by (fourth exponent, T, d) for the two remaining cost integrals.
    groups=Counter()
    counts=Counter()
    hhi=Counter()
    hlo=Counter()
    records={}
    for ell in range(15000,35000,500):
        keep=x0+y0+z0+ell+2000<=409500
        x,y,z=x0[keep],y0[keep],z0[keep]
        d=x+y+z+ell+2000
        t=levels(ell,x,y,z)
        if ell==15000:
            assert int(np.sum((t<=399940)&(d<=397800)))==10085
        keep=(t>399940)&(t<=428300)
        for a,b,c,r,m in zip(x[keep],y[keep],z[keep],t[keep],d[keep]):
            a,b,c,T,dmax=map(int,(a,b,c,r,m))
            T=max(400000,T)
            assert dmax==a+b+c+ell+2000
            assert dmax+1-38500<371240
            assert T+dmax+1<871250 and 7*T<3*U
            assert a>=38500 and b+500<=87500
            assert 2*(498000-dmax)>5*(ell+500)
            assert 100*(498000-(a+b+c))<846*ell
            assert 871247-dmax-T>0
            assert 871247-386300-2*(U-2*T)<3*(U-2*T)
            hi=up(500**4*scale,a*b*c*ell)
            lo=500**4*scale//((a+500)*(b+500)*(c+500)*(ell+500))
            # Improved numerator from the uniform marked-coefficient upper envelope.
            coef=up(190000*hi,ell)
            ref=(T,dmax)
            groups[ref]+=coef
            counts[ref]+=1
            hhi[ref]+=hi
            hlo[ref]+=lo
            records[ref]=max(records.get(ref,(0,)),(ell+500,a,b,c))
    agg=Counter()
    result={}
    for (T,d) in groups:
        M,S=fee(T,d)
        val=groups[T,d]
        m=up(M.numerator*val,M.denominator)
        s=up(S.numerator*val,S.denominator)
        agg[T,d]=m,s
    for threshold in (405000,410000,412000,416000,420000,422000,424000,428300):
        keys=[g for g in groups if g[0]<=threshold]
        n=sum(counts[k] for k in keys)
        y=F(sum(hlo[k] for k in keys),scale)
        z=F(sum(hhi[k] for k in keys),scale)
        m=F(sum(agg[k][0] for k in keys),scale)
        s=F(sum(agg[k][1] for k in keys),scale)
        record=max((*records[k],*k) for k in keys)
        print(threshold,n,'d,ell',max(k[1] for k in keys),record[0],
              'harmonic',float(y),float(z),'fees',float(m),float(s),float(m+s))
        result[threshold]=n,y,z,m+s
    print('highest ell with T<=.424',
          max((*records[k],*k) for k in groups if k[0]<=424000))
    return result


def upper(n=160, first=350, profile=False):
    """Upper envelope of the marked coefficient. All terms rounded outward."""
    from triple_four import log_span
    unit=10**12
    def ceiling(a,b=1):
        return -((-a)//b)
    lower,high={},{}
    for j in range(2*n,4*n+1):
        l,h=log_span(j-n,n)
        lower[j]=int(l*unit*n/j)
        high[j]=ceiling(h*unit*n,j)
    maxf=ceiling(unit*n+sum(high[t] for t in range(2*n+1,4*n+1)),5*n)
    E=[[0]*(3*n+1) for j in range(9*n)]
    O=[[0]*(3*n+1) for j in range(9*n)]
    for j in range(2*n,9*n):
        k=j-n+1
        hi=0 if k<2*n else high.get(k,maxf)
        lo=max(lower[4*n],unit*n//k)
        for i in range(n,3*n+1):
            if j-i>=3*n:
                lo-=ceiling(max(0,E[j-i-1][i],E[j-i][i]),i)
            O[j][i]=lo
            child=min(O[j-i-1][i],O[j-i][i]) if 3*i<=j else 0
            hi+=ceiling(max(0,-child),i)
            E[j][i]=hi
            if 3*(i+1)<=j:hi-=max(0,child)//(i+1)
    # a=3 contains all possible choices since t/3<2.82
    if profile:
        return [E[j][3*n] for j in range(9*n)]
    answer=max(E[j][3*n] for j in range(first*n//100,846*n//100+1))
    print('coefficient upper',float(F(answer,unit)))
    assert answer*1000<95*unit
    return answer


def small():
    upper()
    sign(first=350)
    beta=F(1,10**24)
    shift=F(1,10**12)
    assert beta==shift**2
    assert 4*shift/F('.015')+10**50*F(4,factorial(100))<F('3e-10')
    assert F('.127')/(3*F('.015'))<3
    r=F('3e-10')*3*2/(2*F('.66')*F('.015'))
    assert r<F('1e-7')
    extra=4*dickman(23)*U
    assert extra<F('1e-26')
    assert 16*14*F('1.1e-7')*F('.002')<F('5e-8')
    print('gap per coefficient',float(r))

if __name__=='__main__':
    small()
    result=scan()
    exact=[
        (405000,35844,14358,396),(410000,94882,37331,1227),
        (412000,125430,49002,1754),(416000,199589,76748,3299),
        (420000,288071,106391,5295),(422000,337949,121635,6487),
        (424000,392389,137502,7885),(428300,535361,177232,12264)]
    for T,num,lower,cap in exact:
        n,y,z,cost=result[T]
        assert n==num and y>F(lower,10**8) and z<F('.002')
        assert cost*(1+F('1e-26'))+F('5e-8')<F(cap,U)
