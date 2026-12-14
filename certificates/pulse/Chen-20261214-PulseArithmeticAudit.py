"""Independent tests of all layers selected by PulseAdaptive.
Only import the marker table and layer labels. All geometric inequalities
and the surviving mark partition are checked independently.
"""
from collections import Counter
from functools import lru_cache
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path

spec=spec_from_file_location("base",Path(__file__).with_name("Chen-20261214-PulseAdaptive.py"))
base=module_from_spec(spec)
spec.loader.exec_module(base)
R,B=68,512
M=10**6
H,D=870000,463900
assert base.H==H and base.D==D and base.BIN==B
assert base.R==R and base.M==M
counts=Counter()
minima={}
def keep(key,value):
    assert value>0,(key,value)
    minima[key]=min(minima.get(key,M),value)

def peak(d,a):
    Y=d-a+40
    E=2*d-H+40
    t=max(88236,2*E+20)
    Q=2*Y+t
    return 2*Q-M-t+E+max(M-H,M//2-Q)+max(M-H,Q-H+2*a)

@lru_cache(None)
def min_short(d):
    # Find the smallest lower endpoint with room for the direct spectral bound.
    lo,hi=0,H//2
    while hi-lo>1:
        m=(lo+hi)//2
        if peak(d,m)<=-150:
            hi=m
        else:
            lo=m
    return hi

def ceil(a,b):
    return (a+b-1)//b

@lru_cache(None)
def check_bounds(d,a):
    # All coordinates here are millionths, sigma and endpoints scaled by 4.
    keep("D1 doubled",-peak(d,a))
    keep("2E",H//2-2*(2*d-H+40))
    keep("selection",H//2-10-(H//2-40))
    top=M
    bottom=M
    for mu in (H,M):
        tau=a+(mu-H)//2
        keep("split",2*mu-5*tau)
        keep("mobius",mu-2*tau-M//5)
        keep("type I",H-d-tau)
        sig4=6*a+mu-3*H
        for k in (H//2-10,d):
            for lam in (0,(mu-H)//2):
                l4=16*(k+lam)-8*mu+sig4
                u4=8*mu-2*sig4-12*(k+lam)
                keep("T3 sigma",k-ceil(sig4,4))
                keep("T3 smooth lengths",k+lam-tau)
                lo=max(0,ceil(l4,4))+100
                hi=min(k,u4//4)-100
                keep("T3 width after padding",hi-lo-(d-k))
                bottom=min(bottom,k-lo)
                top=min(top,hi)
    return top,bottom

@lru_cache(None)
def check_row(p,total,d):
    for mov in (0,1):
        if mov:
            if not p:
                continue
            e=ceil((p[0]+1)*M,R)
            if e>88236 or total+e>d:
                continue
        labels=p[mov:]
        leftover=ceil(sum(k+1 for k in labels)*M,R)
        T=min(total,leftover)
        a=max(min_short(d),T+100)
        if 2*a+M//5>=H:
            continue
        # Skip impossible candidate subdivisions. A smaller a improves T3.
        sig4=6*a+M-3*H
        if 28*(d+(M-H)//2)-16*M+3*sig4>=-1000:
            continue
        # Reject an impossible packing before the full geometry check.
        top,bottom=check_bounds(d,a)
        for sel in range(1<<len(labels)):
            u=sum((k+1)*M for i,k in enumerate(labels) if (sel>>i)&1)
            v=sum((k+1)*M for i,k in enumerate(labels) if not (sel>>i)&1)
            low=sum(k*M for i,k in enumerate(labels) if (sel>>i)&1)
            yes=min(T,ceil(u,R))
            no=min(ceil(v,R),T-low//R)
            if yes<=top and no<=bottom:
                keep("mark allowance",a-T-40)
                return mov,bool(sel)
    raise AssertionError((p,total,d))

def main():
    assert __debug__
    for p in base.WEIGHT:
        j=len(p)
        for r in range(j*(B-1)+1):
            h=B*sum(p)+r+j
            d=base.choose(H,D,p,h)
            assert H//2-10<=d<=D
            T=ceil(h*M,R*B)
            keep("sieve residual",d-T-ceil(4*M,R))
            if d<=H//2:
                assert d==H//2-10
                counts["low"]+=1
            else:
                moved,split=check_row(p,T,d)
                counts["high"]+=1
                counts["moved"]+=moved
                counts["subset selected"]+=split
    print(dict(counts))
    print(dict(minima))

if __name__=="__main__":
    main()
