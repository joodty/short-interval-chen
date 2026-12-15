"""Finite checks for triple_projection.md. Use python -B triple_projection.py."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from positive_far_check import mass, scale, shapes
from triple_check import dickman


def test_levels():
    # Millionths. h >= .87125 and x <= 1.
    D=10**6
    theta=2
    for u in range(271000,299400,100):
        p=u+100
        s=u+129000
        sigma=(3*s-D)//2+50
        d=min((1549300+2*u)*2//11,(2*u+1484900-sigma)//5,(3098650-3*sigma)//7)
        w=d+theta
        m4,m5=shapes(F(s,D))
        assert m4+F('5.616')*m5<1
        assert s+w<871250
        assert s-128750>p+theta
        assert w-35000<352300
        assert w+350000<742500
        assert d+p+2*theta<700000
        assert 11*d-4*u+7*theta<2*1549355
        assert 7*w+5*76000<2*1549355
        assert 3*(w-u+128750)-D+sigma<0
        assert 2*u-w>128750
        assert 2*D-3*(w+128750)-2*sigma>0
        assert 5*w+sigma<2*u+1485000
        assert 7*w+3*sigma<3098750
        assert p+w+sigma<871250
    assert 4*357000>10*128750
    assert 357000-2*128750>2*theta
    assert F(2)/(1-F('.12875')/F('.2')-F(2*theta,D)/F('.17425'))<F('5.616')
    u=F(theta,D)
    err=8*14*2*F('.127')*24/u*4/u*dickman(23)
    assert err<F('1.7e-20')
    print('gap upper (B)',float(err))
    S=mass(271000,299400)
    price=F(S,scale*scale)*F('.66')
    print('prior cap times .66',float(price))
    assert price+err<F('.000754')


def test_positivity():
    def parts(a):
        for j in range(len(a)+1):
            yield from combinations(a,j)

    def ok(a,E,up):
        b=1
        for i,p in enumerate(sorted(a,reverse=True),1):
            b*=p
            if i%2==up and b*p*p>=E:return False
        return b<E

    # Independent Bernoulli average over higher primes in the full sieve,
    # compared to the prefix formula, then test positivity after truncation.
    lower=(3,5,7)
    higher=(11,13,17,19)
    hits=0
    for cap in (400,2000,5000,50000,500000,1000000,10**10):
        E=cap+1
        for a in parts(lower):
            exact=F(0)
            for h in parts(higher):
                probability=prod(F(1,p) if p in h else 1-F(1,p) for p in higher)
                exact+=probability*sum((-1)**len(j) for j in parts(h+a) if ok(j,E,True))
            for R in (50,100,1000,15000,10**12):
                val=F(0)
                lead=F(0)
                for j in parts(higher):
                    if not ok(j,E,True):continue
                    c=F((-1)**len(j),prod(j))
                    e=min(cap//prod(j)+1,R)
                    up=len(j)%2==0
                    tail=sum((-1)**len(k) for k in parts(a) if ok(k,e,up))
                    assert c*tail>=c*int(not a)
                    val+=c*tail
                    lead+=c
                assert lead>=0 and val>=lead*int(not a)
                if R>=E:assert val==exact
                hits+=1
    print('nonnegative projected and truncated sieves',hits)


def test_extension():
    from positive_extension_check import top, mass as extra, shapes as costs
    theta=2
    D=10**6
    for u in range(290000,307500,100):
        s=u+129000
        sigma=(3*s-D)//2+50
        v=u+100
        assert sum(costs(F(s,D)))<scale
        d=top(u)
        w=d+theta
        assert s+w<871250
        assert (D-2*s)*F('.87125')>110000
        assert s-128750>v+theta
        assert w-35000<353500<371240
        assert w+350000<742500
        assert d+v+2*theta<700000
        assert 11*d-4*u+7*theta<2*1549355
        assert 7*w+5*70000<2*1549355
        assert 3*(w-u+128750)-D+sigma<0
        assert 5*w+sigma<2*u+1485000
        assert sigma>w-u
        for p in (u,v):
            charge=4*(w+p+sigma-D)+6*128750
            gains=(2*(sigma+p-w),p-128750,
                   3*p-2*w-128750+sigma-max(0,128750-sigma))
            assert charge<min(gains)
    assert 4*345000>10*128750
    assert 345000-2*128750>2*theta
    for k,limit in enumerate(('4.13','5.616','8.80','20.3'),4):
        assert 2/(1-(F('.12875')+F(2*theta,D)/F('.87125'))*k)<F(limit)
    S=extra(290000,307500)
    price=F(S,scale*scale)*F('.66')
    print('increment with smooth projection',float(price))
    assert price+F('1e-18')<F('.001112')


if __name__=='__main__':
    test_positivity()
    test_levels()
    test_extension()
