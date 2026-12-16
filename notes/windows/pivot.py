"""Integer certificate for the 65-bin upper bound. Requires classical.py and pivot_weights.py."""
from pivot_weights import WT
from classical import parts, simplex, up
from collections import Counter
from itertools import combinations
from math import comb
assert __debug__
R,A,K=65,5,29
W,F=10**7,10**15
def test(k):
    # Independent disjoint test on all subsets, not the optimizer's bit masks.
    m=len(k); val=W
    for j in range(1,m+1):
        for v in combinations(k,j):
            a=sum(v); b=sum(k)-a
            if a>=30 and a+j<=35: return None
            if (a<=29)==(b<=29): return None
            if a<=K: val+=WT.get(v,0)
    return val

def certify():
    assert 65*4615<300000 and 65*(10000-4615)>350000
    assert 2*65*4615+5*10000 < 65*10000
    assert all(tuple(sorted(k))==k and k[0]>=A and sum(k)<=K for k in WT)
    fees=Counter(); cnt=Counter(); mz=W
    for t in range(1,R//A+1):
        for k in parts(R-t,A):
            m=len(k)
            if m<max(2,t):continue
            sc=test(k)
            if sc is None:continue
            assert sc>=0
            cnt[m]+=1; mz=min(mz,sc)
            if sc and m>t:
                u,v=simplex(k,t,6 if m<=4 else 3)
                fees[m]+=up(F*sc*u*R,W*v*68)
    print('rows',len(WT),'admissible',sum(cnt.values()),'min score units',mz)
    for m in sorted(cnt):
        print(m,cnt[m],fees[m]/F)
    net=sum(fees.values())
    print('upper', net, '/',F,net/F)
    assert net*1000<1054*F
    return net
if __name__=='__main__':certify()