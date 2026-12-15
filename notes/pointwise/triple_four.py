"""Exact four-prime certificate for triple_four.md. Run python -B triple_four.py."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from triple_check import boxes, region, old_possible, dickman
U=10**6

# x,y,z are log q, log r, log P. ell is the fourth prime.
# Each coordinate varies over the indicated lowercase value plus [0,h).
# As a separate convention, all inequalities use closed endpoints for testing.
def attack(x,y,z,ell,h=500):
    d=x+y+z+ell+4*h
    if d>397800:return None
    # The inner block is a nonempty subset of (ell,q,r). The outer block contains P.
    vmin=d-271180
    if 3*d+5*vmin+271190>2098750:return None
    lets=(ell,x,y)
    rows=[]
    for sel in range(1,8):
        inner=tuple(v for j,v in enumerate(lets) if sel>>j&1)
        v=sum(inner)+h*len(inner)
        u=d-v
        a0=max(271190,u+10)
        if a0>371250 or 3*d+5*v+a0>2098750:continue
        base=2*d+4*v
        best=a0
        label=None
        for C in product((0,1,2),repeat=len(inner)):
            t=sum(m*i for m,i in zip(C,inner))
            Tm=t+h*sum(C)
            nu=max(0,base+Tm-1356250+20)
            if nu>128750:continue
            a1=min(371250,742500-d-v+t-nu-10)
            if a1<=best:continue
            B=base+Tm-1742500+2*nu+max(0,500000-2*v-Tm)+max(0,Tm+2*d-1000000)
            if B>-20:continue
            best=a1
            label=a0,best,sel,C,nu
        if label:rows.append(label)
    a=271190
    cover=[]
    for r in sorted(rows):
        if r[0]>a:break
        if r[1]>a:
            a=r[1]
            cover.append(r)
        if a>=371250:return cover
    return None

def scan():
    cnt=Counter()
    mass=Counter()
    top=(0,)
    xmax=(0,)
    for x,y,z,h in boxes():
        if not region(x,y,z,h):continue
        d0=x+y+z+3*h
        for ell in range(15000,397800-d0,500):
            if ell>=35300: break
            rows=attack(x,y,z,ell,h)
            if not rows:continue
            d=d0+ell+h
            assert 15000<=ell<ell+h<=22000
            assert d<=395600 and x>=38500 and x+h<=67000 and z+h<=270800
            lower=h**4*10**20//((x+h)*(y+h)*(z+h)*(ell+h))
            upper=(h**4*10**20+x*y*z*ell-1)//(x*y*z*ell)
            cnt[ell]+=1
            cnt['all']+=1
            mass['all']+=lower
            mass['upper']+=upper
            mass['weighted']+=132000*lower//(ell+h)
            if not old_possible(x,y,z+ell,h+500):
                cnt['strict']+=1
                mass['strict']+=lower
            if ell>=20000:
                cnt['20']+=1
                mass['20']+=lower
            top=max(top,(d,x,y,z,ell,rows))
            xmax=max(xmax,(ell,x,y,z,rows))
    for k in ['all','strict','20']:
        print(k,cnt[k],float(F(mass[k],10**20)))
    print('upper',float(F(mass['upper'],10**20)))
    print('distribution',sorted((a,cnt[a]) for a in cnt if isinstance(a,int)))
    print('weighted coefficient mass lower',float(F(mass['weighted'],10**20)))
    assert cnt['all']==47559 and cnt['strict']==42503 and cnt['20']==891
    assert F(mass['all'],10**20)>F('.00021715')
    assert F(mass['upper'],10**20)<F('.000229')
    assert F(mass['strict'],10**20)>F('.00019510')
    assert F(mass['weighted'],10**20)>F('.00160')
    print('highest d',top)
    print('largest ell',xmax)

# Rational enclosures for the local marked-prime coefficient.
def log_span(a,b):
    assert b<=a<=3*b
    t=F(a-b,a+b)
    n=20
    lo=sum(2*t**(2*j+1)/(2*j+1) for j in range(n))
    return lo,lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))


def sign(n=120,first=565):
    assert first in (350,565)
    # G=f/(2 exp(gamma)), F0=F/(2 exp(gamma)). E lower, O upper.
    def up(u,v=1):
        return -((-u)//v)
    unit=10**12
    low,high={},{}
    for j in range(2*n,4*n+1):
        L,H=log_span(j-n,n)
        low[j]=int(L*unit*n/j)
        high[j]=up(H*unit*n,j)
    E=[[0]*(3*n+1) for j in range(9*n)]
    O=[[0]*(3*n+1) for j in range(9*n)]
    for j in range(2*n,9*n):
        sv=min(j-n,5*n)
        if sv<=3*n:
            upper=up(unit*n,sv)
        else:
            # Right-endpoint sum for integral from 2 to s-1 of G(u) du.
            upper=up(unit*n+sum(high[t] for t in range(2*n+1,sv-n+1)),sv)
        lower=low[min(4*n,max(2*n,j-n))]
        for i in range(n,3*n+1):
            if 3*i<=j:
                lower-=up(max(0,O[j-i-1][i],O[j-i][i]),i)
            E[j][i]=lower
            child=min(E[j-i-1][i],E[j-i][i]) if j-i>=3*n else 0
            upper+=up(max(0,-child),i)
            O[j][i]=upper
            if j-i-1>=3*n:
                upper-=max(0,child)//(i+1)
    answer=min(E[j][k] for j in range(first*n//100,846*n//100+1) for k in range(n,3*n+1))
    print('coefficient lower',F(answer,unit),float(F(answer,unit)))
    assert answer>unit*(66 if first==565 else 47)//1000
    return answer

def parameters():
    # Type III (switch 44) and 1e-6 extra factor.
    d=397801
    for sigma in (0,99910):
        assert 7*d+3*sigma<3098750
        assert 3*d+2*67000+sigma<1485000
        assert 4*d-2*38500+2*sigma<1742500
        assert 1613750-2*sigma-3*d>0
    assert 498000-395600>465*22000//100
    assert 498000-371300<846*15000//100
    rho=dickman(23)
    tail=96*F('.000229')*F('.112')*24*4*10**12*rho
    assert tail<F('5.7e-24')
    print('tail price',float(tail))

if __name__=='__main__':
    sign()
    parameters()
    scan()
