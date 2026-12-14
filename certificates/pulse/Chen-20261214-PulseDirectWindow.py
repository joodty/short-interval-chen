"""Exact endpoint coverage for PulseArithmeticWindow at .862, .860, .859, and .858.
Use the same interpretation of exponents as PulseDirectVoronoi.py.
No optimiser is needed, Python 3.10+ without -O.
"""
from pathlib import Path
from runpy import run_path
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from sys import argv

M=10**6
H=int(argv[1]) if len(argv)>1 else 860000
assert H in [858000,859000,860000,862000]
W=run_path(str(Path(__file__).with_name("Chen-20261214-PulseArithmetic860.py")))

if H==858000:
    aug=run_path(str(Path(__file__).with_name("Chen-20261214-PulseArithmeticAugment.py")))
    aug["install"]()
    w=aug["w"]
else:
    w=W["window"]
a,b,sw=w.a,w.v.b,w.v.sw
V=vars(w.v)
K=M-H
delta,sig=40,10
m0=88236
D=w.top(H)
a.H=b.H=sw.base.H=H
a.D=D
a.D4=b.D4=sw.base.D4=H-500200
a.okay=w.ok
factor=int(argv[2]) if len(argv)>2 else 1
assert factor in (1,2,4)
a.BIN=512*factor
if H in [858000,859000,860000]:
    a.WEIGHT=b.WEIGHT=sw.base.WEIGHT=W["WEIGHT"]
counts=Counter()
margins={}

def keep(key,x):
    assert x>0,(key,x)
    margins[key]=min(margins.get(key,x),x)

def ceil(x,d):
    return (x+d-1)//d

def fee(D,x,mu,mode):
    # 2*W2 in units of 1/128 millionth. Exact without endpoint rounding.
    R=K-(mu-H)//2
    y=D-x+40
    E=2*D-H+40
    if mode==2:
        t=max(y+E+10,2*m0)
        t2=0
    else:
        t=(2+2*mode)*y
        t2=mode*y
    q=4*y+t
    j=128*(y+t2+R)+7*max(0,2*y+t-4*R)
    if mode!=2:
        j=min(64*q,j)
    return 64*(2*q-2*M-t+2*E+max(2*K,M-q))+max(128*R,j-128*(H-2*x))

@lru_cache(None)
def amin(d,mu):
    lo=245000
    hi=H-d-58850
    keep("mode 0",-F(fee(d,hi,H,0),128))
    keep("mode 1",-F(fee(d,H-d-10,H,1),128))
    keep("ordinary",H-d-hi-10-F(M,17))
    assert fee(d,hi,mu,2)<=-128*180
    while hi-lo>1:
        mid=(lo+hi)//2
        if fee(d,mid,mu,2)<=-128*180:
            hi=mid
        else:
            lo=mid
    return hi


@lru_cache(None)
def aug_components(d,c,mu):
    # 6*64 times the units. Deliberately use the old W1
    # rather than the improvement P3 in the review note.
    y=6*(d-c+40)
    e=6*(2*d-H+40)
    k=6*(K-(mu-H)//2)
    v=max(0,e+60-y//2)
    def f(y,t,t2,e):
        q=2*y+t
        cost=2*q-6*M-t+e+max(6*K,3*M-q)+k
        extra=64*(y+t2-6*(H-2*c))+7*max(0,y+t-2*k)
        return 64*cost,extra
    return (*f(y,max(6*m0,2*y//3),0,e),*f(y+v,e+60+v,v,e+v))

@lru_cache(None)
def aug_min(d,mu):
    z=341000
    keep("mode 0",-F(fee(d,z,H,0),128))
    keep("mode 1",-F(fee(d,H-d-10,H,1),128))
    keep("shift availability",H//2-10-323540-(2*d-H+50))
    v=max(0,F(2*d-H+50)-F(d-z+40,2))
    keep("shifted 2E",H//2-2*(2*d-H+40+v))
    lo,hi=250000,z
    assert max(aug_components(d,z,mu))<=-180*384
    while hi-lo>1:
        mid=(lo+hi)//2
        if max(aug_components(d,mid,mu))<=-180*384:
            hi=mid
        else:
            lo=mid
    return hi

@lru_cache(None)
def cert(D,T):
    left,right=M,M
    for mu in [H,M]:
        if H==858000:
            A=max(T+95,aug_min(D,mu))
            if A>341000 or T>323540:
                return None
            for c in (A,341000):
                for key,cost in zip(("single","single J","shift","shift J"),aug_components(D,c,mu)):
                    keep(key,-F(cost,384))
        else:
            A=max(T+95,amin(D,mu))
            if A>H-D-58850:
                return None
            keep("mode 2",-F(fee(D,A,mu,2),128))
        tau=A+(mu-H)//2
        if 5*tau>=2*mu or mu-2*tau<=200000:
            return None
        keep("2E",H//2-2*(2*D-H+40))
        keep("type I",H+(mu-H)//2-D-tau)
        keep("mark slack",A-T-40)
        s=6*A+mu-3*H
        for d in [H//2-10,D]:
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
        if geom:=cert(d,T):
            left,right=geom
            for mask in range(1<<len(labels)):
                sel=sum(k*M for i,k in enumerate(labels) if mask>>i&1)
                sn=mask.bit_count()
                lo=min((sum(labels)+len(labels)-sn)*M-sel,68*T-sel)
                hi=min(68*T,sel+sn*M)
                if lo<=68*left and hi<=68*right:
                    return moved,sn
    raise AssertionError((p,total,d))

def tablecheck():
    from collections import Counter
    assert len(a.WEIGHT)==148 and a.WEIGHT[()]==M
    assert all(len(p)<=4 and all(j>=4 for j in p) and tuple(sorted(p))==p
               and sum(p)+len(p)<=25 and 0<value<=M for p,value in a.WEIGHT.items())
    def multinomial(p):
        # Exact alternating sum, equal labels counted at each position.
        # Skip terms once the sum cannot occur in the table.
        table=a.WEIGHT
        def extend(pos,key,mass):
            value=table.get(key,0)
            if len(key)<4:
                for i in range(pos,len(p)):
                    if mass+p[i]+1>25:
                        break
                    value-=extend(i+1,key+(p[i],),mass+p[i]+1)
            return value
        return extend(0,(),0)
    for i in range(4,68):
        assert multinomial((i,))<=M
        for j in range(i,68-i):
            assert multinomial((i,j))<=M
    def patterns(m,s,lo=4):
        if m==1:
            if s>=lo:
                yield (s,)
            return
        for i in range(lo,s//m+1):
            for tail in patterns(m-1,s-i,i):
                yield (i,)+tail
    maximum=0
    ct=Counter()
    for m in range(3,17):
        for t in range(1,m+1):
            for p in patterns(m,68-t):
                if multinomial(p)>0:
                    ct["edge" if t==m else "interior"]+=1
                    maximum=max(maximum,p[-1])
    assert ct==Counter(interior=34993,edge=3367) and maximum==44
    print("Table",len(a.WEIGHT),dict(ct),maximum,flush=True)

def check_direct():
    for p in a.WEIGHT:
        for off in range(len(p)*(a.BIN-1)+1):
            top=sum(p)*a.BIN+off+len(p)
            total=ceil(top*M,68*a.BIN)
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
    if H in [858000,859000,860000]:
        tablecheck()
    check_reflection()
    check_direct()
    print("Direct",dict(counts))
    print("Minimum margins in millionths")
    for key,value in margins.items():
        print(key,value,float(value))
