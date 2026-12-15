"""Finite checks for positive.md. No asymptotic estimates or spectral inputs certified."""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod, isqrt, tau
from cmath import exp

def sieve(n):
    mu=[1]*(n+1)
    ps=[]
    seen=[False]*(n+1)
    for p in range(2,n+1):
        if seen[p]: continue
        ps.append(p)
        for t in range(p,n+1,p):
            seen[t]=True
            mu[t]*=-1
        for t in range(p*p,n+1,p*p):
            mu[t]=0
    return mu,ps

def check_composites():
    n=12000
    mu,ps=sieve(n)
    primes=set(ps)
    div=[[] for _ in range(n+1)]
    for d in range(1,n+1):
        for t in range(d,n+1,d):
            div[t].append(d)
    triple=[0]*(n+1)
    for t in range(1,n+1):
        triple[t]=sum(mu[d]*mu[b]*mu[t//d//b] for d in div[t] for b in div[t//d])
    count=nonzero=0
    for m in range(30,n+1):
        for k in range(2,int(m**.4)+1):
            D=F(2*k+1,2)
            if D**5>=m*m or any(d>k and m//d>k for d in div[m]):
                continue
            if any(p in primes and p*D*D>m and m%(p*p)==0 for p in div[m]):
                continue
            Y=isqrt(int(D**3/m))
            if Y<1 or Y*D*D>=m: continue
            lhs=sum(mu[d] for d in div[m] if d<=k)
            q=sum(triple[e] for e in div[m] if e<=Y for a in div[m//e] if a<=k
                  for b in div[m//e//a] if b<=k and m<=k*e*a*b)
            assert 3*lhs+q==3*int(m in primes), (m,k,lhs,q)
            count+=1
            nonzero+=int(q!=0)
    print("composite identities, nonzero Q:", count, nonzero)
    assert nonzero>0

def bounds():
    for near in (True,False):
        h0,x0,p0,p1,d0,d1,z0,t0,sm,q0,c0=map(F,(
             ('.817','.817','.322','.324','.40849','.414','.020','.3241','.0777','.058','.38')
             if near else
             ('.87125','1','.266','.271','.37124','.378','.020','.39994','.09992','.078','.35')))
        B=[[],[],[],[]]
        for x,h in ([(h0,h0),(F(1),F(1))] if near else [(h0,h0),(x0,h0),(x0,x0)]):
            rho=2*h-x
            zeta=x-h
            T=t0*(1 if near else x)
            s=sm*(1 if near else x)
            assert 5*T<2*x and x-2*T>F('.16') and (3*T-x)/2<s
            assert x-2*T-s>F('.087')
            assert T+d1<h and d1-z0<rho/2 and T-zeta>p1
            assert d1+c0<rho and (d1+p1)/2<c0
            for d,u in product((d0,d1),(p0,p1)):
                g=d-u
                assert g<u
                A=4*(d+zeta)-2*x+max(2*s,s+g)-u
                C=d+zeta-x+max(s,g)
                Q=d+F(3,2)*zeta-x+s+u
                B[0].append(max(A,C))
                B[1].append(Q)
                for i,(y,t) in enumerate(((g,g),(q0,2*q0))):
                    E=F(7,2)*d+F(3,2)*y+t/2-2*rho-zeta/2+2*max(0,rho/2-d)
                    B[2+i].append(E)
        assert all(max(q)<0 for q in B)
        print("worst diagonal, off-diagonal, two bilinear costs, millionths:",
              [max(q)*10**6 for q in B])
    for v,delta in ((('.323','.048','.041'),'.4945'),(('.269','.056','.050'),'.498')):
        p,q,r=map(F,v)
        assert p+3*q<F(delta)<p+q+4*r

def local():
    count=0
    for p in (3,5,7,11,13,17,19):
        def e(a): return exp(1j*tau*(a%p)/p)
        def K(a):
            if a%p==0: return 0
            return sum(e(r+s+a*pow(r*s,-1,p)) for r in range(1,p)
                       for s in range(1,p))/p+1/(p*(p-1))
        vals=[K(a) for a in range(p)]
        assert abs(sum(vals))<1e-9
        assert abs(sum(abs(a)**2 for a in vals)-p+p/(p-1))<1e-9
        for k in range(1,p):
            rhs=sum(e(r-pow(k*r,-1,p)) for r in range(1,p))-1/p-1/(p*(p-1))
            assert abs(sum(a*e(k*i) for i,a in enumerate(vals))-rhs)<1e-9
            count+=1
    print("local K3 to K2:",count)
    count=0
    for c,b1,b2 in ((3,5,7),(5,3,7),(6,3,5),(15,3,5)):
        A=b1*pow(b1,-1,b2)
        B=b1*b2
        for j,k,a in product(range(-4,5),range(-3,4),range(45)):
            t=a+c*k*A
            if gcd(t,c*B)!=1: continue
            assert (pow(t,-1,c*B)%(c*b1))==pow(a,-1,c*b1)
            assert (pow(t,-1,c*B)%(c*b2))==pow(a+c*k,-1,c*b2)
            assert (j*(t-a)-j*c*k*b1*pow(b1,-1,b2))%(c*B)==0
            count+=1
    print("CRT translation including shared primes:",count)

if __name__=="__main__":
    bounds()
    local()
    check_composites()
