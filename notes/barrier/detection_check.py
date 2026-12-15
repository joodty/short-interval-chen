"""Finite arithmetic for detection.md and trial-adversary.md.
The small prime set here tests identities only, not the large-X bounds.
"""
from fractions import Fraction as F
from math import comb, factorial, prod
from itertools import combinations
from certificate import require


def laguerre(j):
    return [F((-1)**i*comb(j,i),factorial(i)) for i in range(j+1)]


def volterra(poly):
    return [F(0)]+[x/(i+1) for i,x in enumerate(poly)]


def subtract(a,b):
    return [(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def integrate(poly):
    # Exact integral on [0,10] against exp(-x) as A+B*exp(-10).
    return (sum(t*factorial(i) for i,t in enumerate(poly)),
            -sum(t*factorial(i)*sum(F(10**k,factorial(k)) for k in range(i+1))
                 for i,t in enumerate(poly)))


def inner(a,b):
    return sum(x*y*factorial(i+j) for i,x in enumerate(a) for j,y in enumerate(b))


def cube():
    ps=(5,7,11,13,17,19,23,29)
    subs=[s for n in range(len(ps)+1) for s in combinations(ps,n)]
    rho=F(7,8)
    for j in range(15):
        p=laguerre(j)
        require(subtract(p,volterra(p))==laguerre(j+1),"Volterra recursion")
        for i in range(j+1):
            require(inner(laguerre(i),p)==int(i==j),"orthogonality")
    for b in subs:
        j=len(b)
        p=laguerre(j)
        for q in ps:
            if q not in b:
                v=volterra(p)
                p=[(1-rho/q)*t+rho/q*s for t,s in zip(p+[F(0)],v)]
        l=integrate(p)
        r=[F(0),F(0)]
        for k in subs:
            if set(b)<=set(k):
                c=(-rho)**(len(k)-j)*F(prod(b),prod(k))
                for i,t in enumerate(integrate(laguerre(len(k)))):
                    r[i]+=c*t
        require(tuple(r)==l,"operator product")
    # Use arbitrary small rational coefficients to test the calibration separately.
    beta={s:F((-1)**len(s)*(len(s)+1),1000) for s in subs}
    beta[()]=F(1)
    z0=sum(t/prod(s) for s,t in beta.items())
    for s in subs[1:]:
        beta[s]/=1-z0
    z={b:sum(t*F(prod(b),prod(s)) for s,t in beta.items() if set(b)<=set(s))
       for b in subs}
    require(z[()]==0,"root")
    require(sum((-1)**len(b)*z[b]/prod(b) for b in subs)==1,"first inversion")
    require(sum(len(b)*(-1)**len(b)*z[b]/prod(b) for b in subs)
            ==-sum(beta[(p,)]/p for p in ps),"second inversion")
    avg=sum(F(1,p+1) for p in ps)
    mass=prod(1+F(1,p) for p in ps)
    low=avg-sum(abs(beta[(p,)])/p for p in ps)
    require(max(map(abs,z.values()))**2*avg*mass**2>=low**2,"lower bound")
    T={b:-F(137+len(b),prod(b)) for b in subs}
    c={b:beta[b]*T[()]/(prod(b)*T[b]) for b in subs}
    for b in subs:
        require(sum(c[k]*T[k] for k in subs if set(b)<=set(k))
                ==z[b]*T[()]/prod(b),"amplitude calibration")
    require(F(".00043985")*F(".0726")/F(".008")>F(".00399"),"constant")
    print("Laguerre degrees 0..14, 256 subset projections and calibrations passed")


def finite_density():
    # Lower Riemann sums for U_n, V_n in trial-analytic.md, section 6.
    M, Q = 1000, 10**12
    end = 20*M
    u,v=[0]*(end+1),[0]*(end+1)
    def suffix_exclusive(y):
        s=[0]*(end+1)
        for i in range(end-1,-1,-1):
            s[i]=s[i+1]+y[i+1]
        return s
    for _ in range(13):
        su,sv=suffix_exclusive(u),suffix_exclusive(v)
        for i in range(M,end+1):
            u[i]=(Q*max(0,3*M-i)+sv[max(2*M,i-M)])//i
        for i in range(2*M,end+1):
            v[i]=su[i-M]//i
    require(u[3*M]==183452723023,"finite depth")
    loss=F(".16")*F(".84")*F(".0296520709")*(1+F(u[3*M],Q))
    require(loss>F(".00471634"),"model")
    print("13 layers: U(3) >=",F(u[3*M],Q),"and 0.16 model loss > 0.00471634 B")


if __name__=="__main__":
    cube()
    finite_density()
