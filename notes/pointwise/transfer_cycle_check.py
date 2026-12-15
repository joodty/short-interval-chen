"""Integer and rational checks in transfer_cycle.md. No analytic theorem is tested."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

S=10**6
A4=[203950,29533,28574,27753,26402,22680,21674,21267,20479,20094,19944]
A6=[206330,29207,26323,25671,25064,23147,21971,21622,21549,21213,20603]
W4=[
    ((3,4,5,8,9),(5,8,9),()),
    ((3,4,5,7,11),(5,7,11),()),
    ((3,4,5,8,10),(4,8,10),()),
    ((2,4,5,10,11),(2,10,11),()),
    ((2,4,6,7,9),(2,6,9),()),
    ((2,5,8,10,11),(5,8,10,11),()),
    ((5,8,9,10,11),(5,8,9,11),()),
    ((4,5,9,11),(4,5,9,11),()),
    ((4,10,11),(4,10,11),(10,11)),
]
W6=[
    ((2,3,5,7,8),(5,7,8),()),
    ((2,3,5,7,9),(5,7,9),()),
    ((2,3,4,8,10),(3,8,10),()),
    ((2,3,4,9,10),(3,9,10),()),
    ((2,4,5,6,11),(4,6,11),()),
    ((2,3,5,9,11),(2,9,11),()),
    ((2,3,8,9,10),(2,3,8),()),
    ((5,7,8,9,10),(7,8,9,10),()),
    ((2,6,8,11),(2,6,8,11),()),
    ((3,9,11),(3,9,11),(9,11)),
]


def w2_test(A,W,t0):
    r=817000
    high=t0
    for Y,L,R in W:
        assert len(Y)==len(set(Y)) and set(L).union(R)<=set(Y)
        y=sum(A[i-1]+1 for i in Y)
        u=sum(A)+len(A)-y
        t=sum(A[i-1]+1 for i in L+R)
        tm=t-2*(len(L)+len(R))
        Q=2*y+t
        B0=u+2*y-r
        Z0=2*Q-S-tm+B0+max(S-r,S//2-Q)
        margin=15
        lo=u+margin
        hi=min(tm-B0-margin,(r-2*B0-margin)//3,
               -Z0-183000-margin,(r-Q-Z0-margin)//3)
        assert lo<=high<hi,(lo,high,hi)
        high=hi
        print('W2',lo,hi)
    assert high>=408500


def prefix(v,delta):
    assert len(v)%2 and all(a-b>2 for a,b in zip(v,v[1:]))
    assert v[1]+1<95000 and v[0]+1<346000
    assert v[0]-1>95000 or v[0]+1<95000
    pre=min(delta-sum(v[:i])-i-2*(v[i-1]+1) for i in range(2,len(v),2))
    end=sum(v)-len(v)+3*(v[-1]-1)-delta
    assert min(pre,end)>0
    return pre,end



def costs(d,s,x,sig,k):
    first=s-4*d+2*x-sig
    c=d-s
    cost=3*d+s-2*x+2*sig
    return dict(first=first,
                repeated=F((k-1)*sig,k)-cost,
                origin=F(c,2*k)-cost,
                generic=F(2*s-c,k)-cost,
                old_T3_boundary=-cost,
                positive_c=c,
                positive_v=s,
                EbelowQ=d-sig)


def verify(k,d,s,t,A,W):
    assert A[0]==s and sum(A)==d
    assert len(A)==11
    assert 3*t>817000 and 5*t<2*817000 and t+d+len(A)<817000
    w2_test(A,W,t)
    print('prefix',prefix(A,494500))
    sig0=F(3*t-817000,2)
    assert 7*(d-len(A))-4*817000+3*sig0>0
    if k==3:
        assert 14*(d-len(A))-8*817000+5*sig0>0
        print('fourth moment excluded by',14*(d-len(A))-8*817000+5*sig0)
    # Direct section 4.2 for the continuous subfamily.
    Q=4*d-2*t-817000+111
    diff=4*d-2*817000+111
    last=2*Q-S+max(183000,S//2-Q)+max(183000,diff)
    assert last<0 and 2*(2*d-817000+32)<408500
    print('continuous W2',Q,diff,last)
    for label,dbox,sradius in (
            ('actual',(d-len(A),d+len(A)),1),
            ('continuous',(408490,d),3)):
        bounds={}
        for dd,ss,x,w in product(dbox,(s-sradius,s+sradius),(817000,S),(0,1)):
            for a,b in costs(dd,ss,x,F(w*x*sig0,817000),k).items():
                if a=='old_T3_boundary': continue
                assert b>0,(dd,ss,x,w,a,b)
                bounds[a]=min(bounds.get(a,b),b)
        print(label,', '.join(a+'='+str(b) for a,b in bounds.items()))


def exact_cycles(k,size):
    # Count integer tuples with no singleton ratio on the labelled cycle.
    # Record the extra primes where a selected singleton can cease to be one.
    bad=0
    valid=0
    for row in product(range(1,size+1),repeat=2*k):
        m=row[:k]
        n=row[k:]
        edges=[(m[(j+l)%k],n[j]) for j in range(k) for l in range(2)]
        quot=[F(a,b) for a,b in edges]
        counts=Counter(quot)
        j=next((i for i,q in enumerate(quot) if counts[q]==1),None)
        if j is None:
            bad+=1
            assert len(counts)<=k
            continue
        x,y=edges[j]
        J=1
        for i,(a,b) in enumerate(edges):
            if i!=j: J*=x*b-y*a
        assert J!=0
        for p in (5,7,11,13,17):
            if p<=size: continue
            z=sum((x*b-y*a)%p==0 for a,b in edges)
            assert (z==1)==(J%p!=0)
            valid+=1
    print('cycles',2*k,'size',size,'no singleton',bad,'modular witnesses',valid)
    assert 0<bad<=(2*k)**(2*k)*size**(k+1)


if __name__=='__main__':
    verify(2,442350,203950,317900,A4,W4)
    verify(3,442700,206330,318560,A6,W6)
    exact_cycles(2,9)
    exact_cycles(3,6)
