"""Rational signs and exact areas in triple_negative.md. Python 3, standard library."""
from fractions import Fraction as F
from itertools import combinations

HALF = F(1,2)
THIRD = F(1,3)
QUARTER = F(1,4)


def p2(x):
    return max(F(0),x)**2


def areas(D,u,l):
    """Masses of positive and negative coefficients on the ordered triangle.
    D=1,u=xi,l=lambda for normalized areas. Otherwise returns D^2 times them.
    """
    D,u,l = map(F,(D,u,l))
    assert D>0 and u>=0 and l>=D*THIRD
    def R(t):
        return (p2(D-3*t)-3*p2(D-2*t-l)+3*p2(D-t-2*l)-p2(D-3*l))/12
    m = min(D/2,2*u,l)
    B = (m*D-m*m-F(2,3)*(p2(D-l)-p2(D-l-3*m/2))
         +HALF*(p2(D-2*l)-p2(D-2*l-m)))
    P = R(2*u)
    N = P-R(0)+B/2
    assert P>=0 and N>=0
    return P,N


def adjustment(H,Y,r):
    """Upper adjustment for the n=3 term only. H=.498-d, Y=q0+r0, r=r0.
    Returns the number added to 1/H, before allowing any n>=5 terms.
    """
    H,Y,r = map(F,(H,Y,r))
    assert 0<3*r<H<=9*r and 2*r<=Y
    D,u,l = H-3*r,Y-2*r,(H-3*r+Y)/3
    assert 2*u<=H-r and l+r<=F('.095')
    P,N = areas(D,u,l)
    plus = P/((2*Y-3*r)**2*(H-4*Y+6*r)) if 6*u<D else 0
    assert 6*u<D or P==0
    result = plus - 27*N/H**3
    if 4*u>=D:
        assert result == -(F(9,8)*D*D-QUARTER*p2(2*D-Y))/H**3
    return result


def signs(a,b,c,u,l):
    # Integer test, with a<=b<=c, D=a+b+c.
    if c>l:
        return 0
    t = min(a,u)
    return int(a>=2*u)-int(b<2*t)-int(c<2*t)


def direct(a,b,c,u,bottom):
    # Multiply all logarithms by bottom. r = bottom, q = bottom+u.
    xyz = (a+bottom,b+bottom,c+bottom)
    q = u+bottom
    goal = sum(xyz)+q+bottom
    ans = 0
    for k in range(4):
        for J in combinations(xyz,k):
            terms = sorted((q,bottom,*J),reverse=True)
            if all(sum(terms[:i+1])+2*terms[i]<=goal for i in range(0,k+2,2)):
                ans += (-1)**k
    return ans


def by_segments(xi,lam):
    """Independent integration on the ordered triangle by partition into affine pieces."""
    # Lines specifying the cross-section as functions of a, given by slope,intercept.
    lines = [(1,0),(-1,1-lam),(-HALF,HALF),
             (2,0),(0,2*xi),(-3,1),(-1,1-2*xi)]
    edges = {F(0),THIRD}
    for (h,j),(k,m) in combinations(lines,2):
        if h!=k:
            a = F(m-j)/F(h-k)
            if 0<a<THIRD:
                edges.add(a)
    if 0<2*xi<THIRD:
        edges.add(2*xi)
    P,N = 0,0
    ends = sorted(edges)
    for x,y in zip(ends,ends[1:]):
        a = (x+y)/2
        L = max(a,1-a-lam)
        B = (1-a)/2
        t = min(a,xi)
        if a>=2*xi:
            P += max(0,B-L)*(y-x)
        N += (max(0,min(B,2*t)-L)+max(0,B-max(L,1-a-2*t)))*(y-x)
    return P,N


def checks():
    total = 0
    for bottom in range(1,7):
        for D in range(1,6*bottom+1):
            for u in range((D+2*bottom)//2+1):
                l = F(2*bottom+D+u,3)
                for a in range(D//3+1):
                    for b in range(a,(D-a)//2+1):
                        c = D-a-b
                        if a==0:
                            # Free coordinates on the boundary x_i=r have zero measure.
                            continue
                        exact = direct(a,b,c,u,bottom)
                        guess = signs(a,b,c,u,l)
                        assert exact == guess,(a,b,c,u,bottom,l,exact,guess)
                        total += 1
    print('direct subset tests',total)
    total = 0
    for j in range(1,61):
        p = F(j,10)
        for i in range(0,21):
            xi = F(i,20)*(HALF+1/p)
            lam = (1+xi+2/p)/3
            P,N = areas(1,xi,lam)
            assert by_segments(xi,lam)==(P,N)
            assert areas(p,p*xi,p*lam)==(P*p*p,N*p*p)
            if xi>=QUARTER:
                assert P==0 and N==F(1,24)-p2(1-lam)/12
            total += 1
    print('independent area tests',total)
    for j in range(1,61):
        p = F(j,10)
        for i in range(0,21):
            r = F(1,100)
            H = r*(3+p)
            Y = r*(2+F(i,20)*(1+p/2))
            adjustment(H,Y,r)
    H,Y,r = F('.1215'), F('.0648'), F('.027')
    correction = adjustment(H,Y,r)
    print('example H,Y,r',H,Y,r,'relative saving',-correction*H,float(-correction*H))
    assert -correction*H == F(217,1800)


def check_anchor():
    """Optional check against the separate anchor_check.py quadrature."""
    from anchor_check import neg,E,M,step,start
    cnt=0
    for d in range(12,241,12):
        # Test all lattice values on smaller versions, incl. corners L=d/3 and L>=d.
        for u in range(0,2*d//3+1,max(1,d//36)):
            prev=0
            for L in range(d//3,d+4,2*max(1,d//48)):
                got=neg(d,u,L)
                ref=12*d*d*by_segments(F(u,d),F(L,d))[1]
                assert got==ref and got>=prev
                assert got<=neg(d,u+1,L)
                cnt+=1
                prev=got
    print('exact / monotonicity',cnt)
    n=0
    for i in range(878,2001,11):
        A=36*i
        for j in range(start,E//36,13):
            d=E-36*j
            u=max(A-24*(j+1),0)
            L=(d+A)//3
            assert neg(d,u,L)==12*areas(d,u,L)[1]
            n+=1
    print('anchor lattice',n)


if __name__=='__main__':
    import sys
    checks()
    if '--anchor' in sys.argv:
        check_anchor()
