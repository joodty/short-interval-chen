"""Direct interpolation with two endpoint thresholds and one movable mark.
Requires the strengthened real-phase estimate in the accompanying note.
"""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
import sys
M=10**6
spec=spec_from_file_location("v",Path(__file__).with_name("Chen-20261214-PulseArithmeticVoronoi.py"))
v=module_from_spec(spec)
spec.loader.exec_module(v)
a=v.a
m0=88236
counts=Counter()


def fee(h,d,c,mu,kind):
    K=M-h
    K2=K-(mu-h)//2
    Y=d-c+40
    E=2*d-h+40
    if kind==0:
        t=Y
        t2=0
    if kind==1:
        t=2*Y
        t2=Y
    if kind==2:
        t=max((Y+E+11)//2,m0)
        t2=0
    Q=2*Y+t
    J=K2+Y+t2+(7*max(0,Y+t-2*K2)+63)//64
    if kind!=2:
        J=min(Q,J)
    return 2*Q-M-t+E+max(K,M//2-Q)+max(K2,J-(h-2*c))


def cut(h,d):
    return h-d-58850


@lru_cache(None)
def first(h,d,mu):
    l,u=275000,cut(h,d)
    if fee(h,d,h-d-10,h,1)>-200 or fee(h,d,u,h,0)>-200:
        return M
    while l+1<u:
        c=(l+u)//2
        if fee(h,d,c,mu,2)<=-200:u=c
        else:l=c
    return u if fee(h,d,u,mu,2)<=-200 else M


def third(h,d,mu):
    return min((22*h-28*d-(mu-h)-2800)//18,(h-200400)//2)


def top(h):
    return max(d for d in range(h//2+400,h*56//100,100)
               if all(first(h,d,mu)<=third(h,d,mu) for mu in (h,M)))


@lru_cache(None)
def limits(h,d,u,v1):
    low=h//2-10
    assert d>low and 2*(2*d-h+40)<low-100
    assert (h-d-cut(h,d)-10)*17>=M
    assert fee(h,d,h-d-10,h,1)<=-200 and fee(h,d,cut(h,d),h,0)<=-200
    bottom=left=M
    for mu,c in [(h,u),(M,v1)]:
        assert c<=cut(h,d) and fee(h,d,c,mu,2)<=-200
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


@lru_cache(None)
def ok(h,d,p,total):
    u=max(total+120,first(h,d,h))
    v1=max(total+120,first(h,d,M))
    if u>min(cut(h,d),third(h,d,h)) or v1>min(cut(h,d),third(h,d,M)):
        return False
    rest,upper=limits(h,d,u,v1)
    if total<=rest:
        return True
    for mask in range(1,1<<len(p)):
        sel=sum((k+1)*M for i,k in enumerate(p) if (mask>>i)&1)
        uns=sum((k+1)*M for i,k in enumerate(p) if not (mask>>i)&1)
        lower=sel-mask.bit_count()*M
        if sel<=upper*68 and min(uns,total*68-lower)<=rest*68:
            return True
    return False


def direct(h,ns=160000):
    a.H=h
    a.D=top(h)
    a.okay=ok
    a.D4=h-500200
    a.PATHS.clear()
    gain=a.direct(ns,a.BIN)
    print('H D',h,a.D,'direct',gain,sum(gain),dict(a.PATHS),flush=True)
    return sum(gain)
def run(h,fine=1536,ns=160000):
    assert __debug__ and 817000<=h<=865000 and h%2==0
    gain=direct(h,ns)
    v.b.H=v.sw.base.H=h
    v.b.D4=v.sw.base.D4=h-500200
    old,_=v.b.levels()
    first,_=v.sw.adjust(h,old)
    new,used=v.refine(h,first)
    print("levels",min(new),max(new),dict(used),flush=True)
    costs=v.sw.loss(h,old,new,fine)
    print("debit",costs,sum(costs.values()),flush=True)
    net=gain-sum(costs.values())
    print("net",net,a.W,flush=True)
    return net


if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 862000,
        int(sys.argv[2]) if len(sys.argv)>2 else 1536)
