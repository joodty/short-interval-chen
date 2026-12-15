"""Integer and rational bounds for positive_extension.md. Does not certify analytic arguments."""
from fractions import Fraction as F
D=10**6
delta=498000
scale=10**18
def up(a,b):
    return -((-a)//b)
def ceil18(x):
    return up(x.numerator*scale,x.denominator)
def shapes(s):
    k=5*s-2
    l=1-2*s
    h=s/2
    g=max(F(0),7*s-3)
    assert l>g and 4*l>s and 8>18*s and 8*l>1
    M4=k**3/12*(1/((1-3*h)*h**3)+3/(s*l*l*(3*s-1)))/4
    M4t=g**3/(96*l**4)
    M5=k**4/480*(27/(l*h**4)+5/((l+2*k/3)*(l+k/3)**4))/32
    M5s=(4*g/3)**4/(48*(s-g)*l**4)
    M5p=5*g**4/(48*l**5)
    M6a=max(F(0),6*k-1)**5/(960*l**6)
    M6b=(5*g/3)**5/(160*(1-5*s/3)*l**5)
    M7=F(11,168)*(2*g)**6/(720*l**7)
    items=[M4,M4t,M5+M5s+M5p,M6a+M6b,M7]
    factors=[1,F('4.13'),F('5.616'),F('8.80'),F('20.3')]
    assert all(2/(1-F('.12875')*j)<cost for j,cost in zip(range(4,8),factors[1:]))
    return [ceil18(v*f) for v,f in zip(items,factors)]
def top(u):
    s=u+129000
    sig=(3*s-D)//2+50
    d=min((1549300+2*u)*2//11,(2*u+1484900-sig)//5, # S2 and S3 diagonal
           (2000000-3*128750-sig-(u+100)-110)//3, # e diagonals
           (4000000-7*128750-4*sig-3*(u+100)-220)//4, # h=0
           (4000000-7*128750-3*sig-(u+100)-max(0,128750-sig)-220)//6) # h neq 0
    return d
def checks(u,d):
    v=u+100
    s=u+129000
    sig=(3*s-D)//2+50
    assert s-v>=128751 and s<437000 and sig>0
    assert d<=388450
    assert 2*d-u<=delta
    assert delta-d>3*35000
    assert delta-u<3*70000
    assert d-35000<353500<371250
    assert d+350000<742500
    assert d+v<2*350000
    assert 7*d+5*70000<=2*1549300
    assert d+s<871250
    assert 11*d-4*u<=2*1549300
    assert 5*d+sig<2*u+1485000
    g=d-u
    assert 3*(g+128750)+sig < D
    assert sig>g and sig<u
    for p in (u,v):
        c=d-p
        ld=128750
        A=2*p-d-(4*d-1485000+sig)
        charge=4*(d+p+sig-D)+6*ld
        gains=(2*(sig-c),p-ld,p-2*c-ld+sig-max(0,ld-sig))
        assert min(gains)-charge>=200
        assert A>=90
def mass(a,b,step=100,jstep=50,remove=True):
    fees=[0]*5;raw=0;count=0;best=0
    for u in range(a,b,step):
        v=u+step
        s=u+129000
        sig=(3*s-D)//2+50
        dtop=top(u)
        checks(u,dtop)
        best=max(dtop,best)
        C=shapes(F(s,D))
        # Remove exactly the preceding certificate when requested
        old=min((1549300+2*u)*2//11,(2*u+1484900-sig)//5,(3098650-3*sig)//7)
        lo=max(371240,old) if u<299400 and remove else 371240
        for d in range(lo,dtop,jstep):
            e=min(d+jstep,dtop)
            yl=d-v; yh=e-u
            n=3*yh-2*(delta-e)
            m=3*yh
            if n<=0: continue
            assert n<m and yl>0
            A=2*D*n*(3*m*m-2*n*n)
            B=yl*3*m*(m*m-n*n)
            x=up(2*100*step*(e-d)*A*scale,66*u*(delta-e)*B)
            for j in range(5):fees[j]+=x*C[j]
            raw+=x
            count+=1
    S=sum(fees)
    print(a,b,"dmax",best,"cells",count,
          "harmonic upper x1e9",up(raw*10**9,scale),
          "loss upper x1e9",up(S*10**9,scale*scale),
          "by shape", [up(y*10**9,scale*scale) for y in fees])
    return S
def check_local():
    # Exact additive orthogonality behind (4), without complex approximation.
    n=0
    for p in (3,5,7,11,13,17,19):
        for a in range(1,p):
            for b in range(1,p):
                if a==b:continue
                for j in range(p):
                    for u in range(1,p):
                        den=(a+j*u)%p
                        if not den:continue
                        v=b*u*pow(den,-1,p)%p
                        assert (a*pow(u,-1,p)-b*pow(v,-1,p)+j)%p==0
                        if j:
                            # u-v = (den + ab/den - a - b) / j.
                            assert ((u-v)*j-den-a*b*pow(den,-1,p)+a+b)%p==0
                        n+=1
    print("local phase identities",n)
def check_combinatorics():
    # All exponent shapes on a one-hundredth lattice at three cutoffs.
    from itertools import combinations
    # Strictly ordered grid with denominator 100 for exponents. Repeated
    # exponents here stand for different primes with equal coarse size.
    def ordered(sumleft,lo,hi,n):
        if n==1:
            if lo<=sumleft<=hi:yield (sumleft,)
            return
        for i in range(max(lo,sumleft-(n-1)*hi),min(hi,sumleft//n)+1):
            for rest in ordered(sumleft-i,i,hi,n-1):yield (i,)+rest
    counts={}
    for D1 in (83,85,87):
        # Cutoff is D1/200. Exponent units 1/100 avoid either threshold.
        for n in range(3,8):
            shapes=list(ordered(100,100-D1,D1//2,n))
            if D1==87:
                for b in [(1,2,2,2),(1,1,1,1,3),(1,1,1,2,2),(1,1,1,1,1,2),(1,)*7]:
                    if len(b)==n:shapes.append(tuple(F(w*100,7) for w in b))
            for a in shapes:
                z=[0]
                for x in a:z.extend([y+x for y in z])
                if any(D1<2*v<200-D1 for v in z):continue
                short=[2*v<D1 for v in z]
                long=sum(2*(x+y)>D1 for x,y in combinations(a,2))
                t=sum((-1)**bin(i).count('1') for i,w in enumerate(short) if w)
                total=(1<<n)-1
                q=0
                for i in range(1,total):
                    if not short[i]:continue
                    rest=total^i
                    j=(rest-1)&rest
                    while j:
                        if short[j] and short[rest^j]:q+=1
                        j=(j-1)&rest
                expect={3:0,4:6,5:36-6*long,6:90,7:330}[n]
                assert 3*t+q==3*expect and expect>=0
                counts[n]=counts.get(n,0)+1
    assert set(counts)==set(range(3,8))
    print("large-factor support checks by cardinality",counts)
if __name__=='__main__':
    S=sum(mass(a,b) for a,b in ((290000,295000),(295000,299400),(299400,302000),(302000,304000),(304000,307500)))
    print('additional upper in billionths',up(S*10**9,scale*scale))
    assert 10**6*S<1685*scale**2
    complete=mass(290000,307500,remove=False)
    assert 10**6*complete<2372*scale**2
    assert 10**9*S<=1684423*scale**2
    check_local();check_combinatorics()
