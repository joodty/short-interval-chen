"""Finite checks for cubic.md. Python 3.9+ standard library."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations, product
from math import gcd, prod, factorial


def verify(test, *where):
    if not test:
        raise ArithmeticError(where)


def bands():
    # All exponents in 10^-5 units. Last four columns are also printed.
    data = [
        (81700,81700,41550,2000,34600,4800,34750),
        (81700,81700,44400,2000,9500,16200,26200),
        (81700,81700,42900,0,34600,8200,34700),
        (81700,81700,45300,0,9500,17800,27500),
        (87125,100000,40900,2000,34600,17100,34675),
        (87125,100000,42000,2000,9500,21500,31375),
        (87125,100000,42250,0,34600,20500,34625),
        (87125,100000,42900,0,9500,23100,32675),
        (87125,100000,42540,500,32700,22160,32755),
        (87125,100000,42540,0,33700,21660,33755),
    ]
    for h,x,d,y,p,lo,hi in data:
        z=d+x-h
        a,b=4*z-2*x+y,2*x-2*y-3*z
        verify((a,b)==(lo,hi), d,a,b)
        verify(min(b-p,b-a-9500,d-a) >= 25, d,a,b,p)
        verify(min(32*x//100,2*h-x-69500)>4000)
        print("10^-5 units:",d,y,p,"bounds",a,b,"margins",b-p,b-a-9500,d-a)


def localsplit():
    N=1024
    primes=[3,5,7,11]
    ncases=0
    for m in range(1,1001):
        def unit(p):
            return int(m%p!=0)*(int((N-m)%p==0)-F(1,p-1))
        def remainder(p):
            return F(1,p*(p-1))-F(int(m%p==0),p-1)
        lhs=prod(int((N-m)%p==0)-F(1,p) for p in primes)
        rhs=sum(prod((unit,remainder)[b](p) for b,p in zip(bits,primes))
                for bits in product((0,1),repeat=4))
        verify(lhs==rhs,m)
        ncases+=1
    for p in primes:
        for vals in product(range(1,10),repeat=4):
            rhs=sum((-1)**(k+1)*sum(all(a%p==0 for a in subset)
                                      for subset in combinations(vals,k))
                    for k in range(1,5))
            verify(rhs==(prod(vals)%p==0),p,vals)
            ncases+=1
    print("Local center and inclusion-exclusion:",ncases)


def factor(n):
    out=[]
    for p in range(2,n+1):
        while n%p==0:
            out.append(p)
            n//=p
    return out


def coeffs():
    # Enumerate all divisors of m. This includes repeated large primes.
    from functools import lru_cache
    ncases=nrep=nnontrivial=0
    for t in range(1,12):
        low=factor(t)
        for ps in combinations_with_replacement([13,17,19,23],3):
            m=t*prod(ps)
            factors=low+list(ps)
            divs=sorted(set(prod(s) for k in range(len(factors)+1)
                             for s in combinations(factors,k)))
            pairs={d:[a for a in divs if d%a==0] for d in divs}
            @lru_cache(None)
            def mu(d):
                return 1 if d==1 else -sum(mu(a) for a in pairs[d] if a!=d)
            def conv(f,g):
                @lru_cache(None)
                def apply(d):
                    return sum(f(a)*g(d//a) for a in pairs[d])
                return apply
            mu3=conv(mu,conv(mu,mu))
            for X in [24,28,39,45,51,64,90,110,145]:
                if min(ps)**2<X or t*X*X>=m:
                    continue
                U=lambda d: int(d<X)
                atom=lambda d: int(1<d<X)
                f=atom
                exact=F(0)
                for j in range(1,len(factors)+1):
                    exact+=F((-1)**(j-1)*f(m),j)
                    f=conv(f,atom)
                cubic=conv(U,conv(U,U))
                y=t
                trial=F(sum(mu3(e)*cubic(m//e) for e in pairs[m] if e<=y),3)
                mult=prod(factorial(ps.count(p)) for p in set(ps))
                Ds=[lambda n,p=p: int(n*p<X) for p in ps]
                formal=F(2,mult)*conv(mu3,conv(Ds[0],conv(Ds[1],Ds[2])))(t)
                verify(exact==trial==formal,t,ps,X,exact,trial,formal)
                ncases+=1
                nrep+=int(len(set(ps))<3)
                nnontrivial+=int(t>1 and exact!=0)
    verify(nrep and nnontrivial)
    print("Cubic identity:",ncases,"repeated primes:",nrep,
          "nonzero with extra factor:",nnontrivial)


if __name__=="__main__":
    bands()
    localsplit()
    coeffs()
