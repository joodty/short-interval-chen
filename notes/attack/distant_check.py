"""Inward bounds for the six-shift proof in distant.md. Standard library."""
from fractions import Fraction as F


def verify(q,*where):
    if not q:
        raise ArithmeticError(where)


def check(k,d,theta,s0,s1,mu,r0,z0,z1):
    d,theta,s0,s1,mu,r0,z0,z1=map(F,(d,theta,s0,s1,mu,r0,z0,z1))
    h=F('.87125')
    lam=1-h
    sig=theta+(3*F('0.000000001') if k!=3 else 0)
    zero=4*(d+lam)-2+sig-s0
    nonzero=(3*(d+lam)+s1-2+2*sig)/2
    small=(3*d+s1+F('.125')-2*h)/2+sig
    verify(zero<0 and nonzero<mu and small<0 and mu<F('.001'),zero,nonzero,mu,small)
    R=2*h-1+s0-2*d-sig-F('.002')
    verify(R>r0,R,r0)
    verify(s0-F('.002')>z1)
    cap=[r0-F('.0001')-2**i*mu for i in range(1,7)]
    verify(min(cap)>0)
    if k<3:
        verify(sum(cap)-6*F('.00001')>d+s1-z0)
        verify(s1-s0==z1-z0==F('.00001'))
    else:
        P,p=(F('.023875'),F('.022336'))
        e=F('.0000002')
        verify(12*(P+e)+7*(p+e)==d)
        verify(s0==12*(P-e) and s1==12*(P+e))
        verify(z0*2==s0 and z1*2==s1)
        verify(d-p+e+2*(P+e)<F('.498'))
        verify(d-38*e+3*(p-e)>F('.498'))
        verify(d-38*e>F(4,7)-lam)
        groups=[5,5,4,4,4,3]
        verify(sum(groups)==31-6)
        for n,v in zip(groups,cap):
            verify(n*(P+e)<v,n,v)
    slope=lam+d+s1-z0+126*mu-6*r0
    last=min(r0-z1/2,z0/2)-64*mu
    verify(slope<0 and last>0,slope,last)
    print("case",k,"units 10^-9: D0, D1-mu, low, length slack, phase, final slack")
    print(*(u*10**9 for u in [zero,nonzero-mu,small,R-r0,slope,last]))


if __name__=='__main__':
    check(1,'.4429','0','.28665','.28666','.00085','.141','.135','.13501')
    check(2,'.43422','.020','.27192','.27193','.00047','.1239','.165','.16501')
    check(3,'.4428558','0','.2864976','.2865024','.00075','.141','.1432488','.1432512')
