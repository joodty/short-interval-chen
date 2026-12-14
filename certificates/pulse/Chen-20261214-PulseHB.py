"""Common reflected level by regrouping all axes after Heath-Brown.
Run with Python 3.10+ and enabled assertions. No analytic bound is checked.
"""
from fractions import Fraction as F
import sys
M=10**6
def geometry(h,d0,t,mid):
    assert h>=817000 and 5*t<2*M and M-2*t>200000
    assert t<mid<448000 and 0<d0<h//2
    dmin=h-500010
    assert d0>dmin and dmin>(3*t-M)/2
    I=III=M
    II={6:M,1:M,0:M}
    for nu in (F(h),F(h+M,2),F(M)):
        D=d0*min(M,2*nu-h)/h
        z=M-nu
        r=2*nu-M
        I=min(I,nu-t-D)
        assert 2*D/3<r/2-200 and t-z>D/3+100
        S=F(3*t-M,2)
        for lam in (0,z):
            for d in (dmin,D):
                lower=max(0,4*(d+lam)-2*M+S)
                upper=min(d,2*M-2*S-3*(d+lam))
                III=min(III,upper-lower-(D-d))
        for method,lo,hi in ((6,t,mid),(1,mid,448000),(0,448000,M//2)):
            for j in (lo,hi):
                u,b=j-z,nu-j
                C=b-u
                Y,E,K=D-u+40,2*D-r+40,M-h
                assert 2*E<b-100 and 7*2*Y<64*K
                if method==6:
                    assert 3*D<r+b-100 and C>2*D/5+50
                    T,T2=2*Y/3,Y/3
                elif method==1:
                    assert D<b-100
                    T,T2=Y,0
                else:
                    T,T2=2*Y,Y
                Q=2*Y+T
                J=K+Y+T2
                cost=2*Q-M-T+E+max(K,M//2-Q)+max(K,J-C)
                II[method]=min(II[method],-cost)
    print("certified margins in millionths",I,II,III,flush=True)
    assert min(I,*II.values(),III)>=100
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
def mod(n):
    s=spec_from_file_location(n,Path(__file__).with_name('Chen-20261214-Pulse'+n+'.py'))
    m=module_from_spec(s)
    s.loader.exec_module(m)
    return m
def main(h,d,t,mid=402000,factor=1,*,augment=False):
    print("setup",h,d,t,mid,flush=True)
    geometry(h,d,t,mid)
    if augment:
        p=mod('ArithmeticAugment')
        w=p.w
    else:
        p=mod('Arithmetic860')
        w=p.window
    p.install()
    a=w.a
    v=w.v
    b=v.b
    sw=v.sw
    floor_d=sw.price(h,t,d)
    print("floor",floor_d,flush=True)
    a.BIN=512*factor
    a.choose.cache_clear()
    gain=w.direct(h,160000*factor)
    b.H=sw.base.H=h
    b.D4=sw.base.D4=h-500200
    old,_=b.levels()
    first,_=sw.adjust(h,old)
    new,used=v.refine(h,first)
    # Keep the previous grouping for multiple terms unless the common floor wins.
    prev=sw.base.group
    def high(row,j,tab):
        return max(floor_d,prev(row,j,tab))
    sw.base.group=high
    values=[max(floor_d,u) for u in new]
    print("new profile",min(values),max(values),sum(i>j for i,j in zip(values,new)),flush=True)
    try:
        debit=sw.loss(h,old,values,1536*factor)
    finally:
        sw.base.group=prev
    net=gain-sum(debit.values())
    print("cost",debit,sum(debit.values()),flush=True)
    print("net",net,a.W,flush=True)
    return net

if __name__=='__main__':
    rho=int(sys.argv[1]) if len(sys.argv)>1 else 858
    k=int(sys.argv[2]) if len(sys.argv)>2 else (4 if rho==858 else 1)
    assert __debug__
    if rho==858:
        assert k==4
        net=main(858000,390400,393700,402500,k,augment=True)
        assert net==101679907239
    else:
        assert rho==859 and k in (1,2)
        net=main(859000,391400,393700,402000,k)
        assert net==(431963980159 if k==1 else 767862776079)
    assert 1000*net>10**14
