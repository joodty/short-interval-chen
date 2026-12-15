"""Rational bounds for leaf.md, using the same cells as the two projection estimates."""
from fractions import Fraction as F
from itertools import product,combinations
from positive_far_check import D,delta,scale,shapes,up
from positive_extension_check import top

def old_top(u):
    z=(3*(u+129000)-D)//2+50
    return min(2*(1549300+2*u)//11,(2*u+1484900-z)//5,(3098650-3*z)//7)

def cost(s0):
    s=F(s0,D)
    L=1-2*s
    k=5*s-2
    g=max(F(0),7*s-3)
    h=s/2
    m4,m5=shapes(s)
    extra=g**3/(96*L**4)+(4*g/3)**4/(48*(s-g)*L**4)+5*g**4/(48*L**5)
    extra+=max(F(0),6*k-1)**5/(960*L**6)+(5*g/3)**5/(160*(1-5*s/3)*L**5)
    extra+=F(11,168)*(2*g)**6/(720*L**7)
    assert L>0 and 8*L>1 and 4*L>s
    assert m4+m5+extra<1
    return up((m4+m5+extra).numerator*scale,(m4+m5+extra).denominator)

def threshold(u,stop):
    # Millionths. theta=2 for the short part of the smooth tail.
    w=stop+2
    v=u+100
    s=u+129000
    L=D-2*s
    sig=min((2*u+1484900-5*w),
            (2000000-386250-3*w-v-130),
            (4000000-901250-3*v-240)//4-w,
            (4000000-901250-6*w-v-240)//3,
            s//2-100)
    if sig<=max(L+100,128751):return L
    U=(sig+L-50)//2
    k=5*s-2*D
    assert L<U<2*L and 2*U-L<sig
    assert U+max(U,k)+3*s//2<D and U+2*max(U,k)+s<D
    assert 2*U < L+s//2
    assert 2*u-w>0 and u>sig
    assert w-v>0
    assert 3*(w-u+128750)-D+sig < 0
    assert 5*w+sig < 2*u+1485000
    # Use worst corners of each affine combination, not the rectangle of terms.
    assert 3*w+v+sig < 2*D-3*128750
    assert 4*(w+sig-D)+7*128750+3*v < 0
    assert 6*w+3*sig+v+7*128750 < 4*D
    assert sig>128750
    assert w+v+7500+sig<D
    assert (w+v+7500)*D<871250*(D-sig)
    assert 2*w+10000+193125<D
    assert w+v<871250
    return U

def rebate(u,U):
    s=u+129000
    L=D-2*s
    k=5*s-2*D
    if U==L:return 0
    # Units are 1/D for lengths. 12 times the volume of the surviving stars.
    K=s-2*U
    assert 0<K<k
    rest=3*K**3-2*max(0,(3*K-k)//2)**3
    assert (3*K-k)%2==0
    g=max(0,k-L)
    a=min(U-L,g)
    gap2=g**3-2*(g-a)**3+max(0,g-2*a)**3
    saved=max(0,k**3-rest-6*gap2)
    loss4=(16*D*saved*scale)//(12*(2*D-3*s)*s**3)
    loss5=(3*3125*(U-L)**4*scale)//(16*D**4)
    return loss4+loss5

def measure():
    sums=[0,0]
    naive=[0,0]
    hits=[0,0]
    mass=[0,0]
    num=[0,0]
    for u in range(271000,307500,100):
        v=u+100
        s=u+129000
        price=cost(s)
        edge=old_top(u) if u<299400 else 371240
        for j,lo,hi in [(0,371240,edge),(1,edge,top(u) if u>=290000 else 371240)]:
            for d in range(lo,hi,50):
                e=min(hi,d+50)
                yl=d-v; yh=e-u
                n=3*yh-2*(delta-e)
                m=3*yh
                if n<=0: continue
                assert n<m and yl>0
                A=2*D*n*(3*m*m-2*n*n)
                B=yl*3*m*(m*m-n*n)
                c=up(2*100*(e-d)*A*scale,u*(delta-e)*B)
                U=threshold(u,e)
                save=rebate(u,U)
                assert price>=save>=0
                hits[j]+=save>0
                num[j]+=1
                naive[j]+=c*price
                sums[j]+=c*(price-save)
                mass[j]+=c
    print('cells, improved cells',num,hits)
    print('density alone x1e12',*[up(x*10**12,scale**2) for x in naive])
    print('with leaf x1e12',*[up(x*10**12,scale**2) for x in sums])
    print('total x1e12',up(sum(sums)*10**12,scale**2))
    print('unit cost x1e9',*[up(x*10**9,scale) for x in mass])
    for u,d in [(286000,372000),(290000,375000),(297000,379000),(301000,381000),(304000,383000)]:
        print('example',u,d,'L,U',D-2*(u+129000),threshold(u,d))
    return sums


def finite_leaf():
    """All eligible partitions on three fixed meshes. Includes nontrivial small cofactors."""
    from math import prod
    def parts(n,lo,hi):
        if n==0:
            yield ()
        for t in range(lo,min(hi,n)+1):
            for b in parts(n-t,t,hi):
                yield (t,)+b
    counts={}
    for s,U in [(83,36),(85,32),(87,30)]:
        # Exponents in units 1/200, all primes represented by even lattice points.
        L=200-2*s
        V=max(U,s-2*L)
        assert U+V+F(3*s,2)<200
        for total in range(100-(3*s-200)//4,101):
            for row in parts(total,L//2+1,s//2):
                p=tuple(2*t for t in row)
                tau=200-2*total
                d=[0]
                for a in p:d+=[x+a for x in d]
                if any(s<x<200-s or s<x+tau<200-s for x in d):continue
                j=len(p)
                if not 3<=j<=7:continue
                f=sum(x+y>s for x,y in combinations(p,2))
                C={3:0,4:6,5:36-6*f,6:90,7:330}[j]
                residue=0
                for i,b in enumerate(p):
                    if b>U:continue
                    others=p[:i]+p[i+1:]
                    for colors in product(range(3),repeat=j-1):
                        a=[sum(x for x,z in zip(others,colors) if z==c) for c in range(3)]
                        if min(a)<=b or max(a)>=s or not any(V<x<2*L for x in a):
                            continue
                        assert b+tau<=2*U-L
                        residue+=1
                assert 0<=residue<=C
                assert residue==0 or (j==4 and residue==6) or (j==5 and f==0 and residue==36)
                counts[j,residue!=0,tau>0]=counts.get((j,residue!=0,tau>0),0)+1
    assert all(counts[j,True,False]>0 for j in (4,5))
    print('finite star and clique census',sorted(counts.items()))

if __name__=='__main__':
    sums=measure()
    assert sum(sums)*10**12 <= 1589034014*scale**2
    finite_leaf()
