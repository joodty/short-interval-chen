"""Exact partial volumes and convex fee bounds for transfer_band §8."""
from pathlib import Path
from collections import Counter
from math import comb
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
from triple_band import boxes,region,levels,fee,up

U=10**6
unit=10**18
h=500
den=24*h**4


def max_d(x,y,z,e,t):
    # Integer ppm. t actual chosen threshold, d cap includes 1ppm tail.
    sig2=3*t-U+100
    c=x+y+e
    mark=z+h
    # Four strict upper conditions, equivalent to (10) with §7 (100ppm extra)
    top=np.minimum.reduce([
        (4712200-mark-2*sig2)//10,
        (2*(11038250-mark+c)-11*sig2)//48,
        (6068350+z-3*sig2)//14,
        (2*(1484700+z)-sig2)//8])
    twice_eff=8*top-2969800+sig2
    eta2=2*mark-twice_eff
    D2=6*top-3227500+2*sig2+twice_eff
    proper=(7*(x+y+z+1501)*2+3*sig2<6197400)
    valid=(proper & (c>128750) & (eta2>0) & (eta2<257300) & (eta2<sig2-100)
           &(twice_eff>2*(c+1601)))
    assert np.all(2*D2+eta2+200<sig2)
    assert np.all(4*D2+200<2*c+257500-eta2)
    assert np.all(D2+128850<z)
    assert np.all(twice_eff<2*(z-100))
    # alternative original §6 and basic §5
    d=c+z+2001
    a=6*d+4*(x+500)+sig2
    b=4*d-2*x+sig2
    old=(14*d+3*sig2<6197400)&(a<2969800)&(b<1742400)
    y2=8*d-2969800+sig2
    r=2*mark-y2
    wt=6*d-3227500+2*sig2+y2
    cycle=((y2<2*(z-100))&(y2>2*(c+1601))&(r<257300)&(r<sig2-100)
            &(2*wt+r+200<sig2)&(2*wt+100<c)&(wt+128850<z))
    return np.where(proper&(old|cycle),d,np.where(valid,top,0))-1


def improved(t):
    T=F(t,U)
    L=1-2*T
    k=5*T-2
    return k*k/6*(1/(L*T*T)+1/(2*L*(L+k)*T))+k**3/(48*(1-3*T/2)*L**3)

def main():
    xx,yy,zz,hh=np.array([b for b in boxes() if region(*b)],dtype='int64').T
    assert len(xx)==44960 and np.all(hh==h)
    groups=Counter()
    new=Counter()
    hist=Counter()
    for e in range(15000,35000,h):
        d=xx+yy+zz+e+4*h
        tt=levels(e,xx,yy,zz)
        keep=(d<=409500)&(tt>399940)&(tt<=416000)
        x,y,z=xx[keep],yy[keep],zz[keep]
        d=d[keep]
        t=np.maximum(tt[keep],400050)
        assert np.all((x>=38500)&(x+500<=67000)&(z>=233800)&(z+500<=271050))
        assert np.all((d+1-x-500<371240)&(d+1-z-500<174000))
        assert np.all((d-e-499<=392501))
        top=max_d(x,y,z,e,t)
        u=np.minimum(4*h,np.maximum(0,top-d+4*h))
        hits=sum((-1)**i*comb(4,i)*np.maximum(0,u-i*h)**4 for i in range(5))
        assert np.all((hits>=0)&(hits<=den))
        for row in zip(x,y,z,t,d,hits):
            a,b,p,T,D,n=map(int,row)
            coeff=up(190000*h**4*unit,a*b*p*e*e)
            new[T,D]+=coeff*n
            groups[T,D]+=coeff*den
            hist[T,0 if n==0 else 2 if n==den else 1]+=1
    for tmax in (405000,409000,410000,411000,412000,416000):
        total=0
        for (T,D),whole in groups.items():
            if T>tmax:continue
            cost=sum(fee(T,D))*(whole-new[T,D])+improved(T)*new[T,D]
            total+=up(cost.numerator,cost.denominator)
        counts=[sum(num for (t,k),num in hist.items() if t<=tmax and k==status)
                for status in (2,1,0)]
        ans=F(total,unit*den)*(1+F('1e-26'))+F('5e-8')
        expected={
            405000:([35844,0,0],381),409000:([81107,0,0],2980),
            410000:([94607,275,0],4360),411000:([107198,2429,17],6870),
            412000:([117208,7381,841],13500),416000:([132680,21330,45579],128900)}
        assert counts==expected[tmax][0] and ans<F(expected[tmax][1],10**8)
        print(tmax,counts,sum(counts),float(ans))


if __name__=='__main__':
    main()
