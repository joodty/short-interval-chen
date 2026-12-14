from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
import sys
spec=spec_from_file_location("p",Path(__file__).with_name("Chen-20261214-PulseArithmetic860.py"))
p=module_from_spec(spec)
spec.loader.exec_module(p)
p.install()
w=p.window
a=w.a
M=10**6
m0=88236

CUT=341000
def fee(h,d,c,mu,kind):
    if kind!=2:
        return w.fee(h,d,c,mu,kind)
    K=M-h
    K2=K-(mu-h)//2
    E=2*d-h+40
    Y=d-c+40
    V=max(0,(2*E+20-Y+1)//2)
    def f(y,t,t2,e):
        Q=2*y+t
        first=max(K,M//2-Q)
        cost=2*Q-M-t+e+first+K2
        extra=y+t2+(7*max(0,y+t-2*K2)+63)//64
        return max(cost,extra-h+2*c)
    return max(f(Y,max(m0,(2*Y+2)//3),0,E),f(Y+V,E+10+V,V,E+V))


@lru_cache(None)
def first(h,d,mu):
    if fee(h,d,h-d-10,h,1)>-200 or fee(h,d,CUT,h,0)>-200:
        return M
    l,u=285000,CUT
    while l+1<u:
        c=(l+u)//2
        if fee(h,d,c,mu,2)<=-200:u=c
        else:l=c
    return u if fee(h,d,u,mu,2)<=-200 and fee(h,d,CUT,mu,2)<=-200 else M
def cut(h,d):
    return CUT

@lru_cache(None)
def limits(h,d,u,v1):
    low=h//2-10
    assert d>low and 2*(2*d-h+40)<low-100
    assert CUT<h-d-10 and d>h//2
    assert (2*d-h+50)<low-323540
    assert fee(h,d,h-d-10,h,1)<=-200 and fee(h,d,cut(h,d),h,0)<=-200
    bottom=left=M
    for mu,c in [(h,u),(M,v1)]:
        assert c<=CUT and fee(h,d,c,mu,2)<=-200 and fee(h,d,CUT,mu,2)<=-200
        tau=c+(mu-h)//2
        assert 5*tau<2*mu and mu-2*tau>200000
        assert d+tau<h-2000
        S4=6*c+mu-3*h
        for k in (low,d):
            for lam in (0,(mu-h)//2):
                assert S4<4*k
                lo=max(0,(16*(k+lam)-8*mu+S4+3)//4)+100
                hi=min(k,(8*mu-2*S4-12*(k+lam))//4)-100
                if hi-lo<d-k+10:
                    return -1,-1
                bottom=min(bottom,k-lo)
                left=min(left,hi)
    return bottom,left



def install():
    w.cut=cut
    w.first=first
    w.limits=limits

if __name__=='__main__':
    install()
    w.direct(858000)
