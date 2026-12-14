"""Independent endpoint and actual-subset checks for PulseArithmeticVoronoi.
Run with Python 3.10+, without -O. Units are millionths of log_N.
Only the chosen direct layers and the candidate reflection slopes are read.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path
from sys import argv

M=10**6
H=int(argv[1]) if len(argv)>1 else 865000
K=M-H
delta,sig=40,10
m0=88236
V=run_path(str(Path(__file__).with_name("Chen-20261214-PulseArithmeticVoronoi.py")))
a,b,sw=V['a'],V['b'],V['sw']
D=V['dmax'](H)
a.H=b.H=sw.base.H=H
a.D=D
a.D4=b.D4=sw.base.D4=H-500200
a.avenues=V['avenues']
a.verify_layer=V['verify_layer']
assert a.R==68 and a.BIN==512 and M==a.M
counts=Counter()
margins={}
def keep(key,x):
    assert x>0,(key,x)
    margins[key]=min(margins.get(key,x),x)

def ceil(x,d):
    return (x+d-1)//d

def branch(D,x,kind):
    # Exact upper envelope for 2*V2 without taking min(Q,J).
    # Integer expressions in 192 times the units above.
    y=3*(D-x+delta)
    assert y>0
    e=2*D-H+delta
    if kind==0:
        t=min(y,max(3*m0,6*(e+sig)))
        v=0
    elif kind==1:
        t=2*y
        v=y
    else:
        t=2*y//3
        v=y//3
    Q=2*y+t
    j=64*(3*K+y+v)+7*max(0,y+t-6*K)
    first=max(3*K,3*M//2-Q)
    last=max(192*K,min(64*Q,j)-192*(H-2*x))
    return 64*(2*Q-3*M-t+3*e+first)+last

@lru_cache(None)
def direct_min(D):
    turn=H-D-10
    cutoff=min(2*H-3*D-100,H//2-m0-100)
    keep("mode 1",-F(branch(D,turn,1),192))
    keep("mode 0 transition",-F(branch(D,turn,0),192))
    def valid(x):
        if branch(D,x,0)<=-188*192:
            return True
        return x<=cutoff<=turn and branch(D,x,2)<=-188*192 and branch(D,cutoff,0)<=-188*192
    lo,hi=260000,turn
    assert not valid(lo) and valid(hi)
    while hi-lo>1:
        mid=(lo+hi)//2
        if valid(mid):
            hi=mid
        else:
            lo=mid
    return hi

@lru_cache(None)
def cert(D,A):
    if A>=H//2-300 or 2*A>=H-200000:
        return None
    if D<=H//2 or D+A+(M-H)//2>=H-1000:
        return None
    assert A<H-D-10
    E=2*D-H+40
    keep("2 E below b",H//2-2*E)
    p0=branch(D,A,0)
    if p0> -188*192:
        cutoff=min(2*H-3*D-100,H//2-m0-100)
        assert A<=cutoff
        keep("mode 2 to 0",-F(branch(D,cutoff,0),192))
        keep("mode 2",-F(branch(D,A,2),192))
    else:
        keep("mode 0",-F(p0,192))
    # 4 times sigma, L and U to avoid rounding.
    left,right=M,M
    for mu in [H,M]:
        tau=A+(mu-H)//2
        assert 5*tau<2*mu and mu-2*tau>200000
        keep("type I",H-D-tau)
        s=6*A+mu-3*H
        for d in [H//2-sig,D]:
            for lam in [0,(mu-H)//2]:
                assert s<4*d and d+lam>tau
                L=max(0,16*(d+lam)-8*mu+s)+400
                U=min(4*d,8*mu-2*s-12*(d+lam))-400
                if L+4*(D-d)>U-4:
                    return None
                keep("triple width",F(U-L,4)-(D-d))
                left=min(left,(4*d-L)//4)
                right=min(right,U//4)
    return left,right

def choices(p,total,d):
    for moved in (0,1):
        if moved:
            if not p or (p[0]+1)*M>m0*68 or (p[0]+1)*M>(d-total)*68:
                continue
        labels=p[moved:]
        T=min(total,ceil(sum(k+1 for k in labels)*M,68))
        A=max(T+95,direct_min(d))
        if geom:=cert(d,A):
            left,right=geom
            for mask in range(1<<len(labels)):
                sel=sum(k*M for i,k in enumerate(labels) if mask>>i&1)
                sn=mask.bit_count()
                lo=min((sum(labels)+len(labels)-sn)*M-sel,68*T-sel)
                hi=min(68*T,sel+sn*M)
                if lo<=68*left and hi<=68*right:
                    keep("X space",A-delta-T)
                    return moved,sn
    raise AssertionError((p,total,d))

def check_direct():
    for p in a.WEIGHT:
        for off in range(len(p)*511+1):
            top=sum(p)*512+off+len(p)
            total=ceil(top*M,68*512)
            d=a.choose(H,D,p,top)
            keep("residual sieve",d-total-ceil(4*M,68))
            if d==H//2-10:
                counts["low"]+=1
                continue
            assert H//2<d<=D
            moved,sn=choices(p,total,d)
            counts["high"]+=1
            counts["move"]+=moved
            counts["split"]+=sn>0

def old_candidate(i,d0,mode):
    margins0=[]
    for u,v,scale in vertices(i):
        d=d0*scale
        y,e=d-u+40,2*d-u-v+40
        z=(M-u-v)/2
        alpha=u+z
        m=d/5 if mode in (12,14) else d/3
        if mode in (1,3):
            if mode==1:
                t=max(2*(e+10),m)
                margins0.append(v-d-10)
            else:
                t=max(2*(e+10),y/2)
                margins0.append(v-d-m-20)
            V=max(0,8*e-2*alpha+z+d+10)
            margins0.extend([min(alpha,d)-8*e,2*alpha-8*e-10,alpha-y-t-4*e-V])
            continue
        if mode in (12,14):
            margins0.append(u-2*d/3-40)
        if mode in (8,9,10):
            if mode==8:
                t=2*y
            elif mode==9:
                t=y
                margins0.append(v-d)
            else:
                extra=max(0,d-v+20)
                t=y+2*extra
                y+=extra
                e+=extra
        elif mode in (11,12):
            t=max(2*(e+10),m)
            margins0.append(v-d-10)
        else:
            assert mode in (13,14)
            t=max(2*(e+10),y/2)
            margins0.append(v-d-m-20)
        q=2*y+t
        phi=2*q-M-t+e+max(K,F(M,2)-q)+max(K,q+u-v)
        margins0.extend([-phi,v-2*e])
    return min(margins0)

def pair_candidate(i,base,price0):
    for mode in (0,1):
        method=(4,6)[mode]
        raw=int(min(sw.cap(u,v,K,mode)/s for u,v,s in vertices(i)))-160
        if raw<=base or price(i,raw,method)!=price0:
            continue
        tests=[]
        for u,v,scale in vertices(i):
            d=raw*scale
            y,t,t2=descriptor(d,u,v,method)
            e=d+y-v
            q=2*y+t
            costs=2*q-M-t+e+max(K,F(M,2)-q)+max(K,q+u-v)
            tests.extend([v-d-10,(u+v)/2-10-2*d/3,u-d/3-40,v-2*e,-costs])
            if mode==1:
                tests.extend([u+2*v-3*d-40,v-u-2*d/5+40])
        if min(tests)>0:
            keep("old pair",min(tests))
            return mode
    raise AssertionError((i,base,price0))

def old_audit(old,prev,out):
    required=Counter()
    num=Counter()
    for n,base in enumerate(old):
        i=333000+500*n
        for u,v,z in vertices(i):
            keep("low layer absolute",(u+v)/2-10-(H-500200)*z)
        best,m=max((old_candidate(i,base,m),m) for m in (8,9,10,11,12,13,14,1,3))
        keep("old candidates",best)
        required[m]+=1
        if prev[n]!=base:
            pm=pair_candidate(i,base,prev[n])
        if out[n]==prev[n]:
            num[("base",m) if prev[n]==base else ("pair",pm)]+=1
    print("Old base adequate",dict(required))
    print("Old branch among final",dict(num))

def vertices(i):
    for nu in (H,F(H+M,2),M):
        for alpha in (i,i+500):
            a=F(alpha+nu-M)
            b=F(nu-alpha)
            yield a,b,F(min(2*nu-H,M),H)

def descriptor(level,u,v,mode):
    y=level-u+40
    e=level+y-v
    if mode==0:
        return y,2*y,y
    if mode==1:
        return y,y,0
    if mode==2:
        extra=max(0,level-v+20)
        return y+extra,y+2*extra,extra
    if mode in (3,4,5):
        upper={3:level/3,4:level/5,5:y/2}[mode]
        return y,max(upper,2*(e+10)),0
    if mode in (6,7):
        return y,2*y/3,y/3 if mode==6 else 0
    raise AssertionError(mode)

def signed_bound(level,u,v,mode):
    y,t,v2=descriptor(level,u,v,mode)
    q=2*y+t
    e=level+y-v
    return 2*q-M-t+e+max(K,F(M,2)-q)+max(K,K+y+v2-(v-u))

def other_tests(level,u,v,mode,eps):
    if mode in (1,3,4,5,6):
        assert v-level>=eps
    if mode in (5,7):
        assert v-F(6,5)*level>=eps
    if mode in (6,7):
        assert u+2*v-3*level>=eps
    if mode==6:
        assert v-u-2*level/5>=eps

def price(i,d,method):
    if method<4 or d<=H-500010:
        return d
    lam=F(H-500010,d)
    assert 3*lam>2
    s=F(i+H-M-40,d)
    excess=27*(1-lam)*max(0,F(2,3)-s)**2/(4*(lam-F(2,3)))
    return int(d/(1+excess))

def check_reflection():
    old,_=b.levels()
    prev,_=sw.adjust(H,old)
    out,methods=V['refine'](H,prev)
    old_audit(old,prev,out)
    used=Counter()
    for i,prior,after in zip(range(333000,500000,500),prev,out):
        values=[[] for _ in range(8)]
        for u,v,scale in vertices(i):
            rows=V['rows7'](u,v,K)
            for mode,row in enumerate(rows):
                # Verify the exact top and that each actual rounded
                # choice is smaller. Zero extra on the unrounded bound.
                cap=min(row)
                assert isinstance(cap,F)
                assert signed_bound(cap,u,v,mode)<=0
                other_tests(cap,u,v,mode,0)
                values[mode].append(cap/scale)
        chosen=(-1,None)
        result=prior
        for mode,data in enumerate(values):
            raw=int(min(data))-160
            if raw<=result:
                continue
            proposal=price(i,raw,mode)
            if proposal>result:
                result=proposal
                chosen=(mode,raw)
        assert result==after
        mode,raw=chosen
        used[mode]+=1
        if mode<0:
            continue
        for u,v,scale in vertices(i):
            d=scale*raw
            y,t,v2=descriptor(d,u,v,mode)
            e=d+y-v
            other_tests(d,u,v,mode,40)
            if mode>=4:
                keep("Buchstab residual",(u+v)/2-10-2*d/3)
                keep("first factor",u-40-d/3)
            keep("theta branch",K-7*(2*y)/64)
            keep("2E reflection",v-2*e)
            keep("V2 reflection",-signed_bound(d,u,v,mode))
    assert used==methods
    print("Reflection",min(out),max(out),dict(used),flush=True)

if __name__=="__main__":
    assert __debug__
    print("H,D",H,D,flush=True)
    check_reflection()
    check_direct()
    print("Direct",dict(counts))
    print("Minimum margins in millionths")
    for key,value in margins.items():
        print(key,value,float(value))
