"""Finite prices and geometry under the additional transformed spectral estimate.
No assertions are made here about the validity of that analytic input.
"""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
import sys
M=10**6
def item(name):
    spec=spec_from_file_location(name,Path(__file__).with_name('Chen-20261214-Pulse'+name+'.py'))
    p=module_from_spec(spec)
    spec.loader.exec_module(p)
    return p
a=item("Adaptive")
b=item("Arithmetic885")
sw=item("ArithmeticSwitch")
from math import floor

def rough(h,d,a,mode):
    # Twice (V2), with a=min(actual short exponent,h/2).
    # The last term uses t as an upper bound for the first release.
    K=M-h
    Y=d-a+40
    E=2*d-h+40
    if mode==0:
        t=min(Y,max(2*(E+10),88236))
        t2=0
    elif mode==1:
        t=2*Y
        t2=Y
    elif mode==2:
        t=(2*Y+2)//3
        t2=(Y+2)//3
    else:
        raise ValueError('unsupported release')
    Q=2*Y+t
    J=min(Q,K+Y+t2+(7*max(0,Y+t-2*K)+63)//64)
    return 2*Q-M-t+E+max(K,M//2-Q)+max(K,J-(h-2*a))
@lru_cache(None)
def acap(h,d,mode=0):
    if rough(h,d,h-d-10,1)>-200:return 1000000
    l,u=270000,h-d-10
    assert l<u
    while l+1<u:
        a=(l+u)//2
        if rough(h,d,a,mode)<-200:u=a
        else:l=a
    return u
def a3(h,d):
    return min((22*h-28*d-(M-h)-2800)//18,(h-200400)//2)
def cut(h,d):
    return min(2*h-3*d-100,h//2-88236-100)
@lru_cache(None)
def bestmin(h,d):
    x=acap(h,d,0)
    if x<=cut(h,d):
        return min(x,acap(h,d,2))
    return x
def dmax(h):
    return max(d for d in range(h//2+400,h*56//100,100) if bestmin(h,d)<=a3(h,d))
@lru_cache(None)
def verify_layer(h,d,m):
    lo=h//2-10
    assert h%2==0 and lo>323540 and d>lo
    assert 0<m<h//2-250 and d+m<h-5000
    E=2*d-h+40
    assert 2*E<lo
    assert rough(h,d,h-d-10,1)<=-200
    assert h-d-10>m and 2*E<h//2-100
    if rough(h,d,m,0)>-200:
        assert rough(h,d,m,2)<=-200 and m<=cut(h,d)
        assert rough(h,d,cut(h,d),0)<=-200
    B3=(10*h-12*d-(M-h)-6*m-800)//4
    U3=3*h-3*d-3*m-200
    for mu in [h,M]:
        tau=m+(mu-h)//2
        assert 5*tau<2*mu and mu-2*tau>200000
        s=F(3*tau-mu,2)
        for lam in [0,(mu-h)//2]:
            for k in [lo,d]:
                assert s<k-100
                L=max(0,4*(k+lam)-2*mu+s)
                U=min(k,2*mu-2*s-3*(k+lam))
                assert U-L-(d-k)>=250
                assert B3+L<=k-100 and U3<=U-100
    return True
@lru_cache(None)
def avenues(h,d):
    c=bestmin(h,d)
    mx=a3(h,d)
    if c>mx:return None
    return c,mx
def rows7(a,b,K):
    Y=(1,40-a)
    two=(4,100-2*a-2*b)
    T=(1,20-b)
    O=(0,0)
    def f(c,q):return (q[0]*c,q[1]*c)
    def g(u,v):return(u[0]+v[0],u[1]+v[1])
    def bound(y,t,t2):
        best=M
        for i in range(2):
            for j in range(2):
                A,B=5-2*i+j,1-i
                rhs=M+b-(F(M,2) if i else K)-K+j*(b-a)
                z=g(f(A,y),g(f(B,t),f(j,t2)))
                best=min(best,(rhs-z[1])/(1+z[0]))
        return best
    half=f(F(1,2),Y)
    k2=f(F(2,3),Y)
    k1=f(F(1,3),Y)
    s3=(F(1,3),0)
    s5=(F(1,5),0)
    return [
        [bound(Y,f(2,Y),Y)],
        [bound(Y,Y,O),b],
        [bound(Y,Y,O),bound(g(Y,T),g(Y,f(2,T)),T)],
        [bound(Y,two,O),bound(Y,s3,O),b],
        [bound(Y,two,O),bound(Y,s5,O),b],
        [bound(Y,two,O),bound(Y,half,O),5*b/6],
        [bound(Y,k2,k1),(a+2*b)/3,5*(b-a)/2,b],
        [bound(Y,k2,O),(a+2*b)/3,5*b/6]]
def refl_check(h,i,level,j):
    for x,z,scale in sw.vertices(h,i):
        D=scale*level
        r=x+z
        K=M-h
        Y=D-x+40
        E=2*D-r+40
        t2=0
        if j==0:
            t,t2=2*Y,Y
        elif j==1:
            assert z>D+100
            t=Y
        elif j==2:
            T=max(0,D-z+20)
            t,t2=Y+2*T,T
            Y+=T
            E+=T
        elif j in [3,4,5]:
            assert z>D+100
            m=D/3 if j==3 else D/5
            if j==5:
                assert z>D+m+40
                m=Y/2
            t=max(2*(E+10),m)
        else:
            assert 3*D<r+z-100
            t=2*Y/3
            if j==6:
                assert z-x>2*D/5+50
                t2=Y/3
            else:
                assert z>6*D/5+40
        if j>=4:
            assert 2*D/3<r/2-200
            assert x>D/3+100
        Q=2*Y+t
        J=K+Y+t2
        assert 7*2*Y<64*K
        assert 2*E<z-100
        twice=2*Q-M-t+E+max(K,M//2-Q)+max(K,J-(z-x))
        assert twice<-100


def refine(h,old):
    new,used=[],Counter()
    for n,prev in enumerate(old):
        i=333000+500*n
        opts=[]
        for x,z,scale in sw.vertices(h,i):
            opts.append([min(row)/scale for row in rows7(x,z,M-h)])
        best,jj=prev,-1
        for j,values in enumerate(zip(*opts)):
            upper=min(values)
            assert isinstance(upper,F)
            raw=floor(upper)-160
            if raw<=best:
                continue
            rate=sw.price(h,i,raw) if j>=4 else raw
            if rate<=best:
                continue
            refl_check(h,i,raw,j)
            best,jj=rate,j
        new.append(best)
        used[jj]+=1
    return new,used
def run(h,fine=1536):
    assert __debug__ and 817000<=h<=870000 and h%2==0 and fine>=512
    a.H=b.H=sw.base.H=h
    a.D=dmax(h)
    a.D4=b.D4=sw.base.D4=h-500200
    a.avenues=avenues
    a.verify_layer=verify_layer
    a.PATHS.clear()
    assert a.WEIGHT==b.WEIGHT==sw.base.WEIGHT and a.BIN==512
    print("h D",h,a.D,flush=True)
    old,_=b.levels()
    first,methods=sw.adjust(h,old)
    new,used=refine(h,first)
    print("levels",min(new),max(new),dict(used),flush=True)
    gain=a.direct(160000,a.BIN)
    print("direct",gain,sum(gain),dict(a.PATHS),flush=True)
    costs=sw.loss(h,old,new,fine)
    print("debit",costs,sum(costs.values()),flush=True)
    print("net",sum(gain)-sum(costs.values()),a.W,flush=True)
    net=sum(gain)-sum(costs.values())
    if h==865000 and fine==1536:
        assert 25*net>a.W
    return net

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 865000,
        int(sys.argv[2]) if len(sys.argv)>2 else 1536)
