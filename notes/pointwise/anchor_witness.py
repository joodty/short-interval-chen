"""Small explicit box outside the combined estimate in anchor.md."""
from fractions import Fraction as F
from margin_check import Q,logs
from math import prod

def lo(x):
    if x>5:
        return lo(x/3)+lo(F(3))
    return F(logs(x)[0],Q)
def hi(x):
    return F(logs(x)[1],Q)

if __name__=='__main__':
    assert lo(F(12))>sum(F(1,n) for n in range(1,7))
    ratios=(F(344,328),F(50,44),F(44,37))
    a,b=prod(map(lo,ratios)),prod(map(hi,ratios))
    assert F('.00105495')<a<b<F('.00105496')
    for name,delta,limit,count,floor,full in (
        ('near',49450,40849,7,F('.01850'),F('.1295')),
        ('far',49800,37124,5,F('.01778'),F('.0889'))):
        assert 32800+4400+3700==40900>limit
        assert 34400+3*5000<delta and delta-40900<3*3700
        assert 34400+5000+4400==43800
        assert 34400<limit and 5000+4400<limit
        assert (34400+5000<limit)==(count==7)
        w=3*a*100000/(2*(delta-40900))
        assert w>floor and count*w>full
        print(name,'harmonic lower x1e9',int(w*10**9),'absolute lower x1e9',int(count*w*10**9))

    # Signed estimate for the same box, near windows with h>=.866.
    h,T,s,d,p,gamma=8660,3441,832,4380,3440,940
    assert 5*T<2*h and h-2*T>s and 2*s>3*T-h and d+T<h
    assert 2*(d-200)<h and 370>200
    assert p<T and d+4000<h and 7*d+4*gamma<4*h
    assert p+440<4000 and 7*d+5*500<4*h and 3*d+5*500<2*h
    assert 4*d-2*h+max(2*s,s+gamma)-3280==-1308
    assert d-h+max(s,gamma)==-3340
    assert d+p+s-h==-8 and 7*3280+2*(440+370)-3*8170==70
    print('distinct-prime sufficient test: upper at h=.866 = -.0008, lower at h=.817 = .0035')
