"""Four-cycle and tilted three-column estimates on triple_band boxes.
Run with -I -B. Imports adjacent exact scripts and NumPy."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from triple_band import boxes, region, levels, fee, up

U=10**6
unit=10**20


def new_fee(t):
    T=F(t,U)
    L=1-2*T
    k=5*T-2
    m3=k**2/(3*L*T**2)
    m4=k**3/(36*(1-3*T/2)*L**3)
    return m3,m4


def test(x,y,z,e,t,d):
    # x,y,z fourth e lower prime edges in 1e-6. d upper exponent incl extra.
    assert t>=400050 and t<=411000
    assert 3*t+100<10**6+2*(10**6-2*t)
    assert 2*(U-2*t)>3*t-U
    assert z>=235800 and z+500<=271050
    assert d<=409501 and d+t<871250 and d-e-500<=392501
    assert x>=38500 and x+500<=67000
    assert d-x-500<371240 and d-z-500<174000
    # sigma<=S/2.
    S=3*t-U+100
    # Proper moduli contain mark, but omit q, r, or both: gamma = 0.
    assert 4*371240+S <1742500 and 3*371240+F(S,2) <1485000
    # Proper modulus s with q retained.
    assert 7*392501+3*F(S,2)<3098750
    assert 3*392501+134000+F(S,2)<1485000
    assert 4*392501-77000+S<1742500
    # Full old switch(44), with gamma=x.
    a=3*d+2*(x+500)+F(S,2)
    b=4*d-2*x+S
    old=7*d+3*F(S,2)<3098700 and a<1484900 and b<1742400
    # If old short-window condition fails, the full modulus uses the new cycle.
    # Top bin exponent s - effective, capped at lambda and sigma for smaller packets.
    effective=4*d-1485000+F(S,2)+100
    mark=z+500
    c=x+y+e
    D=3*d-1613750+S+effective
    eta=mark-effective
    cubic = (
        effective<z-100 and effective>c+1501+100 and eta<128650 and 2*eta<S-100
        and 2*D+eta+100<F(S,2)
        and 4*D+100<c
        and 2*D+128850<z
    )
    return bool(old),bool(cubic), (effective,D,eta,c)


def scan(test=test,expected=None):
    xx,yy,zz,h=np.array([b for b in boxes() if region(*b)],dtype='int64').T
    assert len(xx)==44960 and np.all(h==500)
    groups=Counter()
    count=Counter()
    info={}
    cnt=Counter()
    for ell in range(15000,35000,500):
        mask=xx+yy+zz+ell+2000<=409500
        x,y,z=xx[mask],yy[mask],zz[mask]
        t=levels(ell,x,y,z)
        d=x+y+z+ell+2000
        keep=(t>399940)&(t<=411000)
        for raw in zip(x[keep],y[keep],z[keep],t[keep],d[keep]):
            a,b,p,T,D=map(int,raw)
            T=max(T,400050)
            old,cyc,meta=test(a,b,p,ell,T,D+1)
            flag='old' if old else ('new' if cyc else 'other')
            key=(T,D,flag)
            hi=up(500**4*unit,a*b*p*ell)
            coef=up(190000*hi,ell)
            groups[key]+=coef
            count[key]+=1
            info[key]=max(info.get(key,(0,)),(ell,a,b,p))
    if expected is None:
        expected={405000:(35844,157,0,522,391), 410000:(94882,31643,1587,47400,6430),411000:(109644,40653,6258,70100,14700)}
    for tmax in (405000,406000,407000,408000,409000,410000,411000):
        for select in (0,1):
            tally=Counter()
            total=0
            before=0
            dmax=0
            for (T,D,k),val in groups.items():
                if T>tmax:continue
                tally[k]+=count[T,D,k]
                dmax=max(dmax,D)
                ans=sum(fee(T,D))
                cost=sum(new_fee(T)) if k=='old' or (k=='new' and select) else ans
                total+=up(cost.numerator*val,cost.denominator)
                before+=up(ans.numerator*val,ans.denominator)
            after=F(total,unit)*(1+F('1e-26'))+F('5e-8')
            if tmax in expected:
                num,cyc,out,a0,a1=expected[tmax]
                assert sum(tally.values())==num and tally['new']==cyc and tally['other']==out
                assert after < F((a0,a1)[select],10**8)
                if tmax==411000:
                    assert F(before,unit)*(1+F('1e-26'))+F('5e-8')<F(1474,10**6)
            print(tmax,'cycle',select,'counts',dict(tally),dmax,'before',before/unit,'after',float(after))
    print('records',max((D,T,info[T,D,f]) for T,D,f in info if f=='new'))

def finite():
    # Nonbalanced large-prime labels. In the four-prime case the largest is label 0.
    for n in (3,4,5):
        def short(A):
            return len(A)<2 or len(A)==2 and (n==5 or n==4 and 0 not in A)
        td=sum((-1)**sum(b) for b in product(range(2),repeat=n)
               if short({i for i in range(n) if b[i]}))
        ways=0
        singleton=[0]*n
        for row in product(range(3),repeat=n):
            piles=[{i for i in range(n) if row[i]==j} for j in range(3)]
            if all(p and short(p) for p in piles):
                ways+=1
                for p in piles:
                    if len(p)==1:singleton[next(iter(p))]+=1
        expected={3:(-2,6,[6]*3),4:(0,18,[18,6,6,6]),5:(6,90,[18]*5)}
        assert (td,ways,singleton)==expected[n]
        print('large labels',n,td,ways,singleton)
    # For a fixed distribution of all small prime powers among three bundles,
    # the separate divisor sums kill every nonempty bundle.
    for t in range(1,181):
        def mobius(n):
            s=1
            for d in range(2,n+1):
                if n%d==0:
                    n//=d
                    if n%d==0:return 0
                    s=-s
            return s
        assert sum(mobius(d) for d in range(1,t+1) if t%d==0)==int(t==1)
    # Affine tests for real C3,C4,C5 coordinates use rational grids.
    n=20
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-max(a,b)+1):
                if a+b+c>=n:
                    f=4*(3*n-a-b-c)-6*n
                    assert 0<=f<=2*n
                for d in range(n-max(a,b,c)+1):
                    f=2*n-a-b-c-d
                    if f>=0 and f+max(a,b,c,d)<=n:
                        assert 12*(5*n-a-b-c-d-f)==36*n

if __name__=='__main__':
    finite()
    scan()
