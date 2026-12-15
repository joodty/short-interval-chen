"""Integer and rational bounds for positive_insertion.md. Does not certify analytic arguments."""
from fractions import Fraction as F
D=10**6
delta=498000
scale=10**18
def up(a,b):
    return -((-a)//b)
def ceil18(x):
    return up(x.numerator*scale,x.denominator)
def shapes(s,correct=True):
    k=5*s-2
    l=1-2*s
    h=s/2
    g=max(F(0),7*s-3)
    assert l>g and 4*l>s and 8>18*s
    r=(3*s-1)/2
    assert 1/r+1/(l+r)>2/(s-r)
    assert 1-3*h>F(".333") and 2*l>F(".22")
    M4=F(0)
    n=64
    for j in range(n):
        a=k*j/n; b=k*(j+1)/n
        lo=(s-b)/2;hi=(s+b)/2;hub=1-3*h+a/2
        M4+=(b**3-a**3)/12*(1/(lo**2*hi)+3/(lo*h*h))/(4*hub)
    M4t=g**3/(24*l**2*(s-l)**2)
    M5=k**4/480*(27/(l*h**4)+5/((l+2*k/3)*(l+k/3)**4))/32
    M5s=g**4/(144*(s-g/3)*l**4)
    M5p=5*g**4/(2304*l**5)
    M6b=g**5/(5760*(1-5*s/3)*l**5)
    M7=330*g**6/(5040*62208*l**7)
    if correct:
        M4t*=F(10,21)
        M5p*=F(24,35)
        M6b*=F(10,21)
        M7=F(0)
    items=[M4,M4t,M5+M5s+M5p,M6b,M7]
    factors=[1,F('4.13'),F('5.616'),F('8.80'),F('20.3')]
    assert all(2/(1-F('.12875')*j)<cost for j,cost in zip(range(4,8),factors[1:]))
    return [[ceil18(v*f) for v,f in zip(items,factors)],[ceil18(v) for v in items]]
def top(u):
    s=u+129000
    sig=(3*s-D)//2+50
    d=min((1549300+2*u)*2//11,(2*u+1484900-sig)//5, # S2 and S3 diagonal
           (2000000-3*128750-sig-(u+100)-110)//3, # e diagonals
           (4000000-6*128750-4*sig-3*(u+100)-220)//4, # h=0
           (4000000-7*128750-3*sig-(u+100)-max(0,128750-sig)-220)//6) # h neq 0
    assert d==(2000000-3*128750-sig-(u+100)-110)//3
    return d

def checks(u,d):
    v=u+100
    s=u+129000
    sig=(3*s-D)//2+50
    assert s-v>=128751 and s*9<4*D and sig>0
    assert d<=384000
    assert 2*d-u<=delta
    assert delta-d>=4*28000
    assert delta-u<3*64000
    assert d-28000<356000<371250
    assert d+350000<742500
    assert d+v<2*350000
    assert 7*d+5*64000<=2*1549300
    assert d+s<871250
    assert 11*d-4*u<=2*1549300
    assert 5*d+sig<2*u+1485000
    g=d-u
    assert 3*(g+128750)+sig < D
    assert sig>g and sig<u
    assert 299*(d-u)<200*(498000-d)
    for p in (u,v):
        c=d-p
        ld=128750
        A=2*p-d-(4*d-1485000+sig)
        charge=4*(d+p+sig-D)+6*ld
        gains=(2*(sig-c),p,p-2*c-ld+sig-max(0,ld-sig))
        assert min(gains)-charge>=200
        assert A>=90
def mass(a,b,step=100,jstep=25,correct=True):
    fees=[0]*5;alt=raw=0;count=0;best=0
    for u in range(a,b,step):
        v=u+step
        s=u+129000
        dtop=top(u)
        checks(u,dtop)
        best=max(dtop,best)
        C,Calt=shapes(F(s,D),correct)
        for d in range(371240,dtop,jstep):
            e=min(d+jstep,dtop)
            yl=d-v; yh=e-u
            x0=2*yh-(delta-e)
            if x0<=0:continue
            x1=2*yh
            assert 0<x0<x1 and yl>0
            # log((4y-h)/h) + 4y/h - 2, at y=yh/D and h=(delta-e)/D.
            # log <= 2z+2 z^3/(3*(1-z^2)), z=x0/x1
            L=2*x0*(3*x1*x1-2*x0*x0)
            M=3*x1*(x1*x1-x0*x0)
            L=L*(delta-e)+M*2*x0
            M*=delta-e
            x=up(2*10**4*step*(e-d)*D*L*scale,66*299*u*yl*yl*M)
            for j in range(5):fees[j]+=x*C[j]
            alt+=x*sum(Calt)
            raw+=x
            count+=1
    S=sum(fees)
    print(a,b,"dmax",best,"cells",count,
          "harmonic upper x1e9",up(raw*10**9,scale),
          "loss upper x1e9",up(S*10**9,scale*scale),
          "by shape", [up(y*10**9,scale*scale) for y in fees],
          "alternate",up(alt*10**9,scale*scale))
    return S,alt

def check_correction():
    # Integer models with cutoff 43.5%. Every listed indexed prime is
    # different, even when some normalized exponents coincide.
    models=[((1,1,1),0),((1,1,1,2),0),((1,2,2,2),2),
            ((1,1,1,1,1),0),((1,1,1,2,2),6),((1,1,1,1,3),0),
            ((1,1,1,1,1,2),30),((1,)*7,210)]
    for a,target in models:
        short=lambda b:b*200<87*sum(a)
        hits=0
        for i,v in enumerate(a):
            b=a[:i]+a[i+1:]
            n=len(b)
            for f in range(3**n):
                sums=[0]*3
                for x in b:sums[f%3]+=x;f//=3
                if min(sums)>0 and all(short(y+v) for y in sums):hits+=1
        assert hits==3*target
    print("checked 8 exact short-adjoin counts")

if __name__=='__main__':
    check_correction()
    groups=((307500,310000),(310000,312000),(312000,314000),(314000,315500))
    for correct in (True,False):
        S,A=map(sum,zip(*(mass(a,b,correct=correct) for a,b in groups)))
        pair=up(S*10**9,scale*scale),up(A*10**9,scale*scale)
        assert pair==((4932195,3652273) if correct else (5369470,3752949))
        print('correction',correct,'upper in billionths',*pair)
