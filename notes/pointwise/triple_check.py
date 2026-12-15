"""Finite certificates for triple.md. No external packages or network access."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, prod

U = 10**6


def status(d, v, E, t, dt):
    # Times 2 throughout. Require nu >= 0 and every inequality strictly clear.
    n = max(0, 2*d+4*v+t+dt-1356250+100)
    if n>128750 or t-E-n < 50:
        return False
    t += dt
    b = 2*d + 4*v + t - 1742500 + 2*n + max(0, 500000-2*v-t) + max(0, t+2*d-1000000)
    return b<=-100


def region(x, y, z, h=0, e=0):
    # Top endpoints x+h, y+h, z+h. The total extra log modulus is <= e.
    d=x+y+z+3*h+e
    if z+h+e>271050 or d>392500:
        return False
    X=x+h
    Y=y+h
    if not any(status(d,X+Y,2*d-742500+X+20,t,j*h)
               for t,j in ((x,1),(y,1),(2*x,2),(x+y,2),(2*y,2),(2*x+y,3),(x+2*y,3),(2*x+2*y,4))):
        return False
    if not any(status(d,Y,2*d-742500+Y-x+20,j*y,j*h) for j in (1,2)):
        return False
    if not any(status(d,X,d+X-371250,j*x,j*h) for j in (1,2)):
        return False
    return True


def old_possible(x,y,z,h):
    # Necessary conditions only. If this returns false the whole box misses bridge (1).
    d=x+y+z
    if z>270900 or d>393000 or x+h<35000 or y>85000:
        return False
    for t,dt in ((y,h),(2*x,2*h),(x+y,2*h)):
        if (t+dt>=2*d+x-742500+50 and 2*(t+dt)>=x+y
            and 2*d+4*(x+y)+t<=1356150 and 2*d+2*(x+y)+t<=1113700
            and 2*d+4*y<=1113700):
            return True
    return False


def boxes():
    # Identical lower grid to spacing_check.py.
    step=500
    for x in range(20000,95000,step):
        for y in range(x+step,95000,step):
            start=max(371300-x-y,498100-4*x-y)
            stop=min(345900-step,497900-3*y-4*step,437400-x-y-3*step,371100-y-2*step)
            for z in range(start,stop+1,step):
                assert z+3*y+4*step<=497900
                assert z+y+2*step<=371100
                assert x+y+z+3*x>=498100
                assert z>181300 and x>=31750
                yield x,y,z,step


def geometry():
    cs={k:Counter() for k in ['all','new','strict','tail5','tail10','tail15']}
    sm={k:0 for k in cs}
    maxd=(0,)
    hard=Counter()
    size=0
    mass=0
    for x,y,z,h in boxes():
        gap=498000-x-y-z
        def add(k):
            cs[k][gap]+=1
            # lower integral of 1/(xyz(.498-x-y-z)), down-rounded
            sm[k]+=U*h**3*10**17//((x+h)*(y+h)*(z+h)*gap)
        add('all')
        if not region(x,y,z,h):continue
        add('new')
        size+=(h**3*10**19+x*y*z-1)//(x*y*z)
        mass+=(h**3*x*y*z*10**30)//U**6
        assert x>35000 and x+y+z+3*h<=392500 and z+h<=271050
        for threshold in (15000,10000,5000,2000,1000,500,0):
            if region(x,y,z,h,threshold):
                hard[threshold or 5]+=1
                break
        if not old_possible(x,y,z,h):add('strict')
        maxd=max(maxd,(x+y+z,x,y,z))
        for e in [5000,10000,15000]:
            if not region(x,y,z,h,e):break
            add('tail'+str(e//1000))
    results={}
    for k,c in cs.items():
        V=sum(F(n*500**3,U**2*gap) for gap,n in c.items())
        G=F('13.4')*F('1.68')*V
        results[k]=sum(c.values()),G,F(sm[k],10**17)*F('1.68')
        print(k,results[k][0],*[f'{float(v):.12f}' for v in (G,G/results['all'][1],results[k][2])])
    print('high d example in millionths',maxd)
    assert results['all'][0]==364708
    assert F(size,10**19)<F('.007')
    print('upper harmonic',size,'in 10^-19, second moment lower',float(F('13.4')**2*F(mass,10**30)))
    print('partition',hard)
    assert sum(hard.values())==results['new'][0]
    assert results['new'][0]==44960 and results['strict'][0]==6851
    assert 10000*results['new'][1]>1078*results['all'][1]
    assert results['new'][2]>F('.08679') and results['strict'][2]>F('.01230')
    assert results['tail5'][0]==25311 and results['tail10'][0]==10706 and results['tail15'][0]==2039
    return results


def dickman(t, n=10000):
    unit=10**50
    vals=[unit]*n
    sumv=n*unit
    for k in range(n,t*n+1):
        r=(sumv+k-1)//k
        vals.append(r)
        sumv+=r-vals[k-n]
    return F(vals[-1],unit)


def parameters():
    assert 399940+392501<871250 and 399940-128750>271050+10
    assert 7*392501 + 3*99910 < 3098750
    assert 3*392501+2*95000+99910 < 1485000
    assert 4*392501-2*35000+2*99910 < 1742500
    assert 1613750-2*99910-3*392501 > 0
    assert 371300>371240 and 498100-392500>3*35000
    assert 498000-371300<127000
    assert 371300 - 371250 > 0
    # Nonempty large tail, in 10^-8. A 630-prime tail with log exponents near 0.00020.
    assert region(46500,85500,239300,500,5000)
    assert not old_possible(46500,85500,239300,500)
    d=37160*1000
    assert d+3*100+631*20001<49800000
    assert d-3*100+633*19999>49800000
    assert d-3*100+630*19999>49759000
    assert 24*20001<500000
    print('high-tail example: 630 extra primes, log modulus > .49759')
    rho=dickman(23)
    assert rho<F('2.4e-35')
    theta=F(5,U)
    cost=48*F(400,theta)*rho*(24*99)**2 * (F('.127')*24*100/theta)*F('.007')
    assert cost<F('2.3e-13')
    print('Dickman rho(23) upper, total price upper:',float(rho),float(cost))


def local():
    # Parent and child sieve identity. Only toy levels, all hit patterns.
    from itertools import combinations
    def subsets(a):
        for i in range(len(a)+1):
            yield from combinations(a,i)
    def admissible(d,E,upper):
        r=1
        for i,p in enumerate(sorted(d,reverse=True),1):
            r*=p
            if i%2==upper and r*p*p>=E:return False
        return r<E
    low=(3,5,7)
    high=(11,13,17)
    checked=0
    for cap in (100,1500,30000,200000,10000000):
        E=cap+1
        c={d:(-1)**len(d) if admissible(d,E,True) else 0 for d in subsets(low+high)}
        for core in subsets(high):
            for hit in subsets(low):
                lhs=rhs=F(0)
                for e in subsets(low):
                    a=sum(F(w*prod(core)*prod(e),prod(n)) for n,w in c.items()
                          if prod(n)%(prod(core)*prod(e))==0)
                    lhs += a*prod(F(int(p in hit))-F(1,p) for p in e)
                for j in subsets(tuple(p for p in high if p not in core)):
                    highpart=tuple(sorted(core+j))
                    if not c[highpart]:continue
                    value=0
                    for b in subsets(hit):
                        part=cap//prod(highpart)+1
                        if admissible(b,part,len(highpart)%2==0):
                            value+=(-1)**len(b)
                    rhs+=F(c[highpart]*value,prod(j))
                assert lhs==rhs
                checked+=1
    print('exact smooth-tail projections:',checked)


if __name__=='__main__':
    geometry()
    parameters()
    local()
