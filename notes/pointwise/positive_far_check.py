"""Exact finite estimates for positive_far.md (no asymptotic theorem verification)."""
from fractions import Fraction as F

D=10**6
delta=498000
scale=10**18
def up(a,b):
    return -((-a)//b)

def C0():
    prime=[1]*10001
    G=F(1)
    for p in range(2,10001):
        if prime[p]:
            if p>2:
                G*=1-F(1,(p-1)**2)
            for t in range(2*p,10001,p):prime[t]=0
    assert G*(1-F(1,9999)) > F('.66')

def shapes(s):
    k=5*s-2
    l=1-2*s
    h=s/2
    assert l>0
    M4=k**3/12*(1/((1-3*h)*h**3)+3/(s*l*l*(3*s-1)))/4
    M5=k**4/480*(27/(l*h**4)+5/((l+2*k/3)*(l+k/3)**4))/32
    return M4,M5

def mass(a=271000,b=299400,step=100,jstep=50):
    S=0;raw=0;count=0
    best=0
    for u in range(a,b,step):
        v=u+step
        s=u+129000
        assert s-v>=128751 and 7*s<3*D
        sigma=(3*s-D)//2+50
        assert sigma>0 and 2*s+sigma<D
        dtop=min((1549300+2*u)*2//11,(2*u+1484900-sigma)//5,(3098650-3*sigma)//7)
        assert dtop<=387290 and dtop>371240
        assert 2*dtop-u<=delta
        best=max(dtop,best)
        # worst end checks for all proper submoduli
        assert (delta-dtop)>3*35000
        assert delta-u<3*76000
        assert 387290+145000-742500<-200000
        assert 2*D-3*(dtop+128750)-2*sigma>0
        assert dtop-35000<371240
        assert dtop-35000+500000<871250
        assert dtop+350000<742500
        assert (dtop+v)<2*350000
        assert 7*dtop+5*76000<=2*1549300
        assert dtop+sigma+v+128750<999900
        assert 2*u-dtop>50000
        assert 2*u-dtop>4*dtop-1485000+sigma
        assert (2*u-dtop)-(1613750-3*dtop-2*sigma)<128750
        assert 7*dtop+3*sigma<3098750
        assert 11*dtop-4*u<=2*1549300
        m4,m5=shapes(F(s,D))
        C=up((m4+F('5.616')*m5).numerator*scale,(m4+F('5.616')*m5).denominator)
        for d in range(371240,dtop,jstep):
            e=min(d+jstep,dtop)
            # y in [yl,yh], r >= (delta-e)/3. Integral over q is a log.
            yl=d-v; yh=e-u
            n=3*yh-2*(delta-e)
            m=3*yh
            if n<=0: continue
            assert n<m and yl>0
            # 2/y * (z+z^3/(3(1-z^2))), z=n/m.
            A=2*D*n*(3*m*m-2*n*n)
            B=yl*3*m*(m*m-n*n)
            x=up(2*100*step*(e-d)*A*scale,66*u*(delta-e)*B)
            S+=x*C
            raw+=x
            count+=1
    print(a,b,"dmax",best,"cells",count,
          "harmonic upper x1e9",up(raw*10**9,scale),
          "loss upper x1e9",up(S*10**9,scale*scale))
    return S

if __name__=='__main__':
    C0()
    S=sum(mass(a,b) for a,b in ((271000,281500),(281500,287000),(287000,293000),(293000,299400)))
    assert S*10**6<1143*scale*scale
    print('total upper in billionths',up(S*10**9,scale*scale))
