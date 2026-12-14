"""Local tests for (P3)-(P6). No data, API or network required."""
from itertools import product
from math import gcd, lcm, prod
from random import Random
from cmath import exp
from math import pi

rng = Random(20261214)
primes = [3,5,7,11,13,17,19,23,29]
N = 2**61
def e(n,p):
    return exp(2j*pi*(n%p)/p)
def inv(n,p):
    return pow(n, -1, p)
def loc(y1,y2,c,q,j,p,k,n):
    assert q%p == 0
    a = j*inv(q//p,p)
    def centered(m,n):
        return (((m*n-N)%p == 0) - 1/(p-1)) if (m*n)%p else 0.
    def mask(m):
        t = float((m*n-N)%p == 0) if c%p == 0 else 1.
        if y1%p == 0:
            t *= centered(m,n)
        if y2%p == 0:
            t *= centered(m,n+c*k)
        return t
    V = sum(mask(m)*e(a*m,p) for m in range(p))
    assert abs(V) < 1 + 1/(p-1) + 1.e-8
    if y1%p == y2%p == 0:
        return V
    pole = n if y2%p else n+c*k
    W = (e(N*a*inv(pole,p),p) + (0 if c%p == 0 else 1/(p-1))) if pole%p else 0.
    if c%p and j%p == 0:
        W = 0.
    assert abs(W-V)<1e-8
    return V

def patterns():
    for c,f1,f2,z1,z2,z3,z4 in product((0,1), repeat=7):
        u1,u2,u3,u4 = f1+z1,f2+z2,f1+z3,f2+z4
        if c+max(u1,u2,u3,u4)>1 or u1*u2 != u3*u4:
            continue
        yield (c,f1,f2,z1,z2,z3,z4)
P = list(patterns())
def test(pats,extra):
    c,f1,f2,z1,z2,z3,z4 = [
       prod(p**a for p,a in zip(primes,exps)) for exps in zip(*pats)]
    y1,y2,y3,y4=f1*z1,f2*z2,f1*z3,f2*z4
    g=gcd(y1,y2)
    assert gcd(y3,y4)==g
    def pick(mod):
        while True:
            j=rng.randrange(-200,201)
            if j and gcd(j,mod)==1:
                return j
    j1,j2=pick(y1*y2//(g*g)),pick(y3*y4//(g*g))
    v,w=z1*z2,z3*z4
    Z=j1*w-j2*v
    B=f1*f2
    delta=gcd(v,w)
    A1,A2=c*y1*y2//g,c*y3*y4//g
    D=lcm(A1,A2)
    assert D*g*delta==c*B*v*w
    if not Z:
        assert gcd(j2,w)<=g*g
        extra["Z=0"]+=1
        return
    k=rng.randrange(-24,25)
    for p in primes:
        if D%p:
            continue
        if g*delta%p == 0:
            extra["shared"]+=1
            continue
        if c*B%p == 0 and Z%p == 0:
            extra["degenerate"]+=1
            continue
        if c*B%p == 0:
            C=N*g*Z*inv((c*B//p)*v*w,p)
            shift=(0 if (c*f1)%p==0 else c*k)
            extra["fixed"]+=1
        elif v%p == 0:
            C=N*j1*inv(A1//p,p)
            shift=(0 if z1%p==0 else c*k)
            extra["moving"]+=1
        else:
            C=-N*j2*inv(A2//p,p)
            shift=(0 if z3%p==0 else c*k)
            extra["moving"]+=1
        assert C%p
        vals=[]
        for n in range(p):
            V1=loc(y1,y2,c,A1,j1,p,k,n) if A1%p == 0 else 1.
            V2=loc(y3,y4,c,A2,j2,p,k,n) if A2%p == 0 else 1.
            val=V1*V2.conjugate()
            main=e(C*inv(n+shift,p),p) if (n+shift)%p else 0.
            assert abs(val-main)<=4/p + 1e-8
            vals.append(val)
        assert abs(sum(vals)) <= 5+1e-8
        for m in range(1,p):
            assert abs(sum(u*e(m*n,p) for n,u in enumerate(vals))) <= 2*p**0.5+4+1e-8
def run():
    stats={"Z=0":0,"shared":0,"degenerate":0,"fixed":0,"moving":0}
    for pat in P:
        test([pat],stats)
    for _ in range(1500):
        test([rng.choice(P) for _ in range(rng.randrange(1,len(primes)+1))],stats)
    # Exponents use millionths.
    for h in (817000,898000,1000000):
        a=h-500000
        z=1000000-h
        D=h-458400
        delta=40
        assert 4*D+delta < 5*a
        assert 12*D+7*delta < 13*a+z
        print(h,D,5*a-4*D-delta,13*a+z-12*D-7*delta)
    print(len(P),"patterns",stats)
if __name__ == "__main__":
    run()
