"""Numerical and finite combinatorial checks for leaf_pair.md."""
from range_check import D,scale

def bound(u,stop):
    # Same three-column estimate as in positive_insertion, with its zero frequency improvement.
    w=stop+2; p=u+100; s=u+129000
    L=D-2*s; lam=128750
    sig=min(2*u+1484900-5*w,2*D-3*lam-3*w-p-130,
            (4*D-6*lam-3*p-240)//4-w,
            (4*D-7*lam-6*w-p-240)//3,s//2-100)
    if sig<=max(L+100,lam+1):return L
    U=(sig+L-50)//2
    assert L<U<2*L and 2*U-L<sig and 2*sig<s
    assert 4*U+3*s<2*D
    assert 3*(w-u+lam)+sig<D and 5*w+sig<2*u+1485000
    assert 3*w+p+sig<2*D-3*lam and 4*(w+sig)+6*lam+3*p<4*D
    assert 6*w+3*sig+p+7*lam<4*D
    assert (w+p+7500)*D<871250*(D-sig) and 2*w+10000+193125<D
    assert 9*s<4*D and 2*u-w>0 and u>sig and w>p
    assert s+w<871250
    return U

def volumes(k,g,a):
    # Twelve times the labelled three-leaf volume with minimum at most L+a.
    def change(t,n):return t**3-max(t-n*a,0)**3
    V=3*change(k,2)-2*change(k,3)
    G=12*change(g,1)-6*change(g,2)
    assert g%2==0
    b=g//2+5
    K=max(g-b,0)
    z=min(b,a)
    J=24*K*K*z-8*(K**3-max(K-z,0)**3)
    if a>b:J+=8*(K**3-max(g-a,0)**3)
    assert 0<=3*J<=2*G<=2*V
    return V-G+J

def saving(u,U):
    s=u+129000; L=D-2*s; k=5*s-2*D; g=max(k-L,0)
    if U==L:return 0
    last=ans=0
    # Lower bounds for the density over four successive strips.
    for i in range(1,5):
        a=(U-L)*i//4
        v=volumes(k,g,a)
        z=L+a
        assert v>=last and 2*z<D-s and 3*s<2*(D-z)
        ans+=4*D*scale*(v-last)//(12*z*s*s*(D-s-z))
        last=v
    # At least five sixths, with a sharper fourth-power bound on the deficit.
    assert 4*(U-L)<k and s//2-(U-L)>(3*s-D)//2+5
    ans+=3125*(9*(U-L)**4-max(U-L-(4*D-9*s),0)**4)*scale//(48*D**4)
    return ans

def test():
    # Positive lattice lengths, labelled prime factors in increasing order
    # (equal lengths are tie-broken by original position).
    from collections import Counter
    from itertools import combinations
    from fractions import Fraction as F
    def parts(total,n,a,maxi):
        if n==1:
            if a<=total<=maxi:yield (total,)
            return
        for i in range(max(a,total-(n-1)*maxi),min(maxi,total//n)+1):
            for b in parts(total-i,n-1,i,maxi):yield (i,)+b

    events=Counter()
    for T,R in ((163,70),(163,71),(164,72),(210,92)):
        s=F(2*R+1,2)
        assert 3*T<7*s and 9*s<4*T
        L=T-2*s; g=7*s-3*T
        cap=(2*T-3*s)/4
        tau=(3*s-T)/2
        for n in range(4,8):
            for v in parts(T,n,int(L)+1,R):
                if any(R<sum(t)<T-R for j in (2,3) for t in combinations(v,j)):continue
                faces=sum(x+y>R for x,y in combinations(v,2))
                tri=n==4 and v[0]+v[-1]<=R
                if n==4:idx=(0,) if tri else ()
                if n==5:idx=(0,1,2) if faces==1 else ()
                if n==6:idx=tuple(range(5))
                if n==7:idx=tuple(range(7))
                C={4:6,5:36-6*faces,6:90,7:330}[n]
                mult={4:2,5:2,6:6,7:30}[n]
                res=C-mult*sum(3-5*(v[i]-L)/g for i in idx)
                # One of the two short neighbours is a single prime a.
                debit=0
                for i,x in enumerate(v):
                    if x>=cap:break
                    for j in range(i+1,n):
                        a=v[j]
                        if a>=2*L or x+a>s:continue
                        rest=[h for h in range(n) if h not in (i,j)]
                        for k in (1,2,3):
                            for bset in combinations(rest,k):
                                if k==1 and bset[0]<=j:continue
                                b=sum(v[h] for h in bset)
                                if b<a or b+x>s:continue
                                c=T-x-a-b
                                if c>=s or c+x<=s:continue
                                debit+=6 if b<2*L else 4 if a>tau else 0
                assert 0<=debit<=res,(T,s,v,C,res,debit)
                if n==5 and faces==0 and v[0]<cap:assert debit>=30
                events[n,faces,tri]+=1
    print('finite shapes',sorted(events.items()),'cases',sum(events.values()))
    assert len(events)==7

if __name__=='__main__':test()
