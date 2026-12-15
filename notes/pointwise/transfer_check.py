"""Exact checks for transfer.md. No floating-point Kloosterman approximation."""
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from random import Random


def inv(x,p):
    return pow(x,-1,p)


def field():
    num,collide,ratio=0,0,0
    for p in (5,7,11,13,17,19):
        # K(v) times sqrt(p) in Z[X]/(X^p-1), X=e(1/p).
        kl=[]
        units=range(1,p)
        for n in range(p):
            z=[0]*p
            for u in units:
                z[(u+n*inv(u,p))%p]+=1
            kl.append(z)
        def conv(a,b):
            out=[0]*p
            for i,x in enumerate(a):
                if x:
                    for j,y in enumerate(b):
                        out[(i+j)%p]+=x*y
            return out
        chi=[0]+[-1]*(p-1)
        for v in units:
            chi[v*v%p]=1
        for t in units:
            pair={}
            disc={}
            for a in units:
                if a==t: continue
                A=(a-t)%p
                B=A*inv(a*t*t,p)%p
                if A==B: continue
                pair[a]=[conv(kl[A*x%p],kl[B*x%p]) for x in units]
                disc[a]=[((z-A-B)**2-4*A*B)%p for z in range(p)]
            for a,b in product(pair,repeat=2):
                if a>=b: continue
                v=[0]*p
                for c,d in zip(pair[a],pair[b]):
                    v=[x+y for x,y in zip(v,conv(c,d))]
                assert len(set(v[1:]))==1
                s=sum(chi[x*y%p] for x,y in zip(disc[a],disc[b]))
                assert v[0]-v[1]==p*p*(s-1)-3*p-1
                # Two scaled monic quadratics cannot coincide identically.
                collide += any(x==0 and y==0 for x,y in zip(disc[a],disc[b]))
                num+=1
        for a,b in product(units,repeat=2):
            if a==b: continue
            assert (a*a*b-1)%p or (b*b*a-1)%p
            ratio+=1
    print('cyclotomic fourth products',num,'including finite root collisions',collide,
          'nonconstant cross-ratios',ratio)


def exponents():
    # Units 10^-6; bounds on individual primes imply this four-dimensional box.
    atoms=[253120,43700,30300,30000,28000,26000,25300,19350,19330]
    assert sum(atoms)==475100 and atoms==sorted(atoms,reverse=True)
    margins={}
    for signs in product((-1,1),repeat=len(atoms)):
        a=[n+s for n,s in zip(atoms,signs)]
        y,u,b=a[:3]
        c=sum(a[3:])
        d=sum(a)
        s=u+y-b
        x=817000
        r=x-2*d+s
        p=min(a)
        cost=3*d+s-2*x
        values={
            'first diagonal':s-4*d+2*x,
            'first repeated factors':3*p-cost,
            'second diagonal':r-b-u-cost,
            'mixed fourth product':F(c,4)+F(u,2)-cost,
            'ellipsoid projection':y-c-u-F(b+r-u,2),
            'diagonal vector':y-b-c-u,
            'boundary':F(r-b,2)-F(c,4),
            'u larger than b':u-b,
            'row longer than b':y-(r-u)-b,
            'marked prefix':min(494500-sum(a[:i])-2*a[i-1] for i in range(2,len(a),2)),
            'new prefix fails':d+3*p-494500,
            'old single test fails':7*d-4*x,
            'old u saving insufficient':cost-F(c+u,4),
            'harmonic lower threshold':d-408490,
        }
        for k,z in values.items():
            assert z>0,(k,z)
            margins[k]=min(z,margins.get(k,z))
    print('512 corners of the actual marked family, margins in millionths')
    print(' | '.join('%s %s'%(key,v) for key,v in margins.items()))


def columns():
    # Congruences in the row-column separation, including repeated primes of h.
    rng=Random(2119857)
    cases=0
    equal=0
    for b,u,c,g in ((3,5,7,11),(5,7,11,3),(5,11,21,13),(3,7,55,13)):
        for _ in range(8000):
            h=rng.choice((1,3,5,7,11,15,25,27,35,49,77,121,143))
            h*=rng.choice((-1,1))
            A=b*abs(h)
            v1=rng.randrange(1,400)
            v2=rng.randrange(1,400)
            if gcd(v1*v2,A*c*g*u)!=1 or gcd(v1,v2)!=1: continue
            if (v1-v2)%b: continue
            theta=v2*inv(v1,A)%A
            assert (theta-1)%b==0
            for s in range(1,7):
                i=rng.randrange(1,200)
                j=theta*i+u*g*h+s*A
                if gcd(i*j,c*g*u)!=1: continue
                assert (v1*j-v2*i)%h==0
                v=(v1*j-v2*i)//h
                assert (v-u*g*v1)%b==0
                k=(j-i-u*g*h)//b
                assert (k-((theta-1)//b)*i)%abs(h)==0
                if gcd(h,u)==1:
                    lam=j*inv(i,u)%u
                    t=v2*inv(v1,u)%u
                    assert (v*inv(i*v1*v1,u)-(lam-t)*inv(h*v1,u))%u==0
                    assert (v*inv(j*v2*v2,u)-(1-t*inv(lam,u))*inv(h*v1*t*t,u))%u==0
                    equal+=int(lam==1)
                cases+=1
    assert equal and cases>100
    print('affine lattice and CRT identities',cases,'slope-one trials',equal)


if __name__=='__main__':
    field()
    exponents()
    columns()
