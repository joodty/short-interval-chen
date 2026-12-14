"""Small arithmetic audits of K3, K6, L1, T5, T8. No external libraries."""
from cmath import exp
from math import gcd, lcm, pi, prod
from functools import lru_cache
from random import Random

N = 2**31
rng = Random(20261214)
def inv(n,q):
    return pow(n,-1,q)

def e(n,q):
    return exp(2j*pi*(n%q)/q)

def check(a,b):
    assert abs(a-b) < 1.e-8, (a,b)

def overlap():
    # Local m-sum when both y's contain the prime.
    cases = 0
    for p in (3,5,7,11,13,17):
        def weight(x):
            return (float((x-N)%p == 0)-1/(p-1)) if x%p else 0.
        for h in range(p):
            for a in range(p):
                for n in range(1,p):
                    n2=(n+h)%p
                    if n2 == 0:
                        continue
                    raw=sum(weight(m*n)*weight(m*n2)*e(m*a,p) for m in range(1,p))
                    formula=(int(h==0)-1/(p-1))*e(a*N*inv(n,p),p)
                    formula-=e(a*N*inv(n2,p),p)/(p-1)
                    formula+=(p*int(a==0)-1)/(p-1)**2
                    check(raw,formula)
                    cases+=1
    return cases

def shift(B1,B2):
    return B1*inv(B1,B2)

def pure(n,q,D,j):
    return e(N*j*inv(D*n,q),q) if gcd(n,q)==1 else 0j

def lift():
    cases=collisions=0
    for _ in range(220):
        c=rng.randrange(1,10)
        factors=[3,5,7]
        first=[[],[]]
        second=[[],[]]
        for p in factors:
            which=rng.randrange(2)
            mask=rng.randrange(1,4)
            if mask&1:
                first[which].append(p)
            if mask&2:
                second[which].append(p)
        f1,f2=map(prod,first)
        w1,w2=map(prod,second)
        B1,B2=lcm(f1,w1),lcm(f2,w2)
        B=B1*B2
        A0=shift(B1,B2)
        A1=shift(f1,f2)
        A2=shift(w1,w2)
        v,w=f1*f2,w1*w2
        assert (A0-A1)%v==(A0-A2)%w==0
        D=rng.choice([1,11,13,143])
        k=rng.randrange(-11,12)
        j1,j2=rng.randrange(-6,7),rng.randrange(-6,7)
        Z=(j1*w-j2*v)//gcd(v,w)
        values=[]
        for n in range(c*B):
            raw=pure(n+c*k*A1,c*v,D,j1)*pure(n+c*k*A2,c*w,D,j2).conjugate()
            check(raw,pure(n+c*k*A0,c*B,D,Z))
            values.append(raw)
        for ell in (0,1,rng.randrange(-10,11)):
            lhs=sum(value*e(ell*n,c*B) for n,value in enumerate(values))
            rhs=e(-ell*k*A0,B)*sum(pure(n,c*B,D,Z)*e(ell*n,c*B) for n in range(c*B))
            check(lhs,rhs)
        cases+=1
        collisions+=int(gcd(c,B)>1)
    return cases,collisions

@lru_cache(None)
def kl(x,p):
    if not x%p:
        return 0j
    return sum(e(u+v+x*inv(u*v,p),p) for u in range(1,p)
                                      for v in range(1,p))/p+1/(p*(p-1))

def three():
    cases=0
    for p in [3,5,7]:
        def mask(x):
            return (float((x-N)%p == 0)-1/(p-1)) if x%p else 0.
        for i in range(p):
            for j in range(p):
                for k in range(p):
                    c=rng.randrange(1,p)
                    raw=sum(mask(c*x*y*z)*e(i*x+j*y+k*z,p)
                            for x in range(1,p) for y in range(1,p) for z in range(1,p))
                    check(raw,p*kl((N*i*j*k*inv(c,p))%p,p))
                    cases+=1
    return cases

def crt_kernel(q,c,v):
    return prod(kl((N*v*inv(c,p)*inv(q//p,p)**3)%p,p)
                for p in (3,5,7) if not q%p)

def pairs():
    cases=0
    mods=[3,5,7,15,21,35,105]
    for q in mods:
        for s in mods:
            for c in range(1,11):
                for d in range(1,11):
                    if gcd(q,c)>1 or gcd(s,d)>1:
                        continue
                    raw=sum(crt_kernel(q,c,v)*crt_kernel(s,d,v).conjugate()
                            for v in range(lcm(q,s)))
                    expected=0 if s!=q else prod(p*int((c-d)%p==0)-p/(p-1)
                                                   for p in (3,5,7) if q%p==0)
                    check(raw,expected)
                    cases+=1
    return cases

if __name__=="__main__":
    print("K3",overlap())
    print("K6 / L1",lift())
    print("T5",three())
    print("T8 zero twist",pairs())
