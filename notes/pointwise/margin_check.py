"""Integer interval certificate for margin.md. No third-party packages."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial

Q = 10**18
def down(x):
    return (x * Q) // 1
def up(x):
    return -down(-x)

@lru_cache(maxsize=200000)
def logs(y):
    """Bracket Q log y at rational 1 <= y <= 5."""
    assert 1 <= y <= 5
    r = down((y-1)/(y+1))
    z = r
    ans = 0
    for i in range(64):
        ans += z // (2*i+1)
        z = z * r // Q
        z = z * r // Q
    # Error of a power after 129 steps at most 6 units
    # (r/Q <= 2/3, each step adds at most 2). Tail < 1 unit.
    return 2*ans, 2*ans + 1024

def trap(f, a, b, c, n=8192):
    """Composite trapezoid, |f''| <= c; f returns integer bounds scaled by Q."""
    step = (b-a)/n
    lo = hi = 0
    for i in range(n+1):
        ll, hh = f(a+i*step)
        k = 1 if i==0 or i==n else 2
        lo += ll*k
        hi += hh*k
    err = (b-a)*step**2*c/12
    return lo*step/(2*Q)-err, hi*step/(2*Q)+err

def main_coefficients():
    a,b = F('.095'), F('.346')
    def triple(t):
        l,u = logs((1-t-b)/b)
        y = 2*t*(1-t)
        return (l/y)//1, -((-u/y)//1)
    I,J = trap(triple, a, 1-2*b, 3000)
    print('I0 %.11f .. %.11f' % (I,J))
    assert F('.2119621') < I < J < F('.2119625')
    out=[]
    for delta,level,x in [('.4945','.31699','.817'),('.498','.37124','1')]:
        d,e,x = map(F,(delta,level,x))
        P = d/a - 1
        def integrand(t):
            l,u = logs(t-2)
            r,s = logs(t*(P+1-t)/P)
            return l*r//(Q*(t-1)), -((-u*s)//(Q*(t-1)))
        L,U = trap(integrand,F(3),P,10)
        l,r=logs(P*(d-b)/b)
        g0=2*(F(l,Q)-U)/d
        g1=2*(F(r,Q)-L)/d
        c0,c1 = 4*x*I/e, 4*x*J/e
        print(delta,'G %.11f .. %.11f, cost %.11f .. %.11f, base margin %.11f .. %.11f' %
              (g0,g1,c0,c1,g0-c1,g1-c0))
        assert F('5.15') < 2*x/e < F('5.39')
        out.append((g0,c1))
    return out

def improvement():
    # t in [.01,.65], split at .5. h=1-v. use the monotone two-factor bound.
    N = 2000
    gain = F(0)
    count = 0
    for i in range(N//100,65*N//100):
        a,b = F(i,N),F(i+1,N)
        assert a>=F('.5') or b<=F('.5')
        v=max(a,1-b)
        logv = F(logs(1/v)[1],Q)
        ratio = 1/(1-a) if b<=F('.5') else 2*(1-b)/b
        A = 2*F(logs(ratio)[0],Q)/(2-a)
        ell = max(F(0),2*a-1)
        B = 2/((1-b+ell)*(1-ell))
        # The function for j=2 is maximal at z1+z2=1-v;
        # convolution with the j-2 remaining factors costs logv**(j-2).
        C = F(0)
        for j in (2,3,4):
            w=F(3,5) if j<4 else 1
            density = (2*logv/(1+v))*logv**(j-2)
            C += w*density/factorial(j)
        C *= F(4,3)/(F('.285')*F('.21196'))
        # Choose a convenient radius, then bound the integral by rationals.
        best = F(0)
        for r in [2*A/(3*C+2*B), 2*A/(3*C),ell]:
            r=min(r,a,F('.1'))
            loss=B*(2*r**3/3-ell*r*r+ell**3/3) if r>ell else 0
            best=max(best,r*r*A-loss-C*r**3)
        gain += F(down(best*(b-a)/b),Q)
        count += best>0
    print('positive cells',count,'relative improvement >=',float(gain))
    return gain

if __name__=='__main__':
    assert 2*Q*F(2,3)**129/(129*(1-F(4,9)))<1
    data=main_coefficients()
    gain=improvement()
    assert gain > F('.0007527')
    for (g,c),base,net,allow in zip(data,('.01322','.01367'),('.01486','.01539'),('.0144','.0149')):
        assert g-c > F(base) and g-c*(1-F('.0007527')) > F(net)
        assert F(net)-F(allow) > F('.0004')
    print('net margins after improvement',*[float(g-c*(1-gain)) for g,c in data])
