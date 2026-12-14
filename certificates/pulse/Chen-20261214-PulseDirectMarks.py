"""Exact affine and support checks for the four-marker direct estimate.
The reference marker dictionary is read as data. Nothing is submitted.
"""
import ast
from fractions import Fraction as Q
from pathlib import Path

def table():
    file=Path(__file__).with_name("Chen-20261214-SoloArithmetic900.py")
    tree=ast.parse(file.read_text(encoding="utf-8-sig"))
    for line in tree.body:
        if isinstance(line,ast.Assign) and any(isinstance(x,ast.Name) and x.id=="WEIGHT" for x in line.targets):
            return {ast.literal_eval(k): (10**6 if isinstance(v,ast.Name) and v.id=="M" else ast.literal_eval(v))
                    for k,v in zip(line.value.keys,line.value.values)}
    raise AssertionError("no four-marker table")

beta=Q("0.3239")
A=Q(1,17)
Z=Q(6,68)
H=Q("0.817")
D=Q("0.473")

def support(grid=256):
    cnt=[0,0,0,0,0]
    kept=lost=0
    high=Q(0)
    for row,value in table().items():
        assert tuple(sorted(row))==row and all(x>=4 for x in row)
        j=len(row)
        assert 1<=value<=10**6 and j<=4
        cnt[j]+=1
        upper=Q(sum(row)+j,68)
        first=Q(row[0]+1,68) if row else Q(0)
        other=upper-first
        if j%2:
            assert D-upper>A
            if upper>beta:
                assert first<=Z and other<=beta and upper+first<=D
                high=max(high,upper+first)
        else:
            for shift in range(j*(grid-1)+1):
                top=Q(sum(row)*grid+shift+j,68*grid)
                if D-top<2*A or (top>beta and first>Q(".091")):
                    lost+=1
                    continue
                if top>beta:
                    assert first<=Z and other<=beta and top+first<=D
                    high=max(high,upper+first)
                kept+=1
    print("marker rows, positive aggregate cells kept/skipped, max(smax+first)",cnt,kept,lost,high)
    assert high<=Q(31,68)

def check(d0,delta,shift,eta):
    exponent=2*d0-H
    end=(1+2*D-exponent)/2
    assert 2*d0<end and 1-2*d0<exponent
    assert H<2*d0-Z and D-d0<A
    assert 2*delta<A and d0-beta-exponent>delta
    print("d0, exponent, final switch",d0,exponent,end)
    for large in (False,True):
        alpha=Z if large else A
        first=2*d0-Z if large else H
        costs=[]
        for h in [first,2*d0,end]:
            rho=max(0,2*d0-h)
            assert h-rho>D
            assert h-Q(3,4)-rho/4>0
            assert rho+min(h-H,1-h)<=exponent
            for k in [d0,D]:
                a=k-rho-alpha
                assert a>shift+alpha+2*eta
                z=max(0,1-h+shift+alpha-a)
                kap=k+D-h-rho
                margins=(eta,(delta-kap)/2-eta,shift/4-kap-eta,(a-z)/8-kap-7*eta/4)
                assert min(margins)>0,(h,k,margins)
                costs.append(margins)
        print("marker b" if large else "ordinary b",*(min(z) for z in zip(*costs)))
    assert 1-end+max(0,2*D-end)<=exponent

if __name__=="__main__":
    assert __debug__
    support()
    check(Q(".4595"),Q(".028"),Q(".109"),Q(".0001"))
    check(Q(".4591"),Q(".029"),Q(".1114"),Q(".00001"))
