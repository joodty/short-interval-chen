"""Exact exponent checks in transfer_hankel.md. No sheaf-theoretic claim tested."""
from fractions import Fraction as F
from itertools import product

S=10**6
A1=[210100,27423,26673,26517,26329,24229,22763,20609,20536,20344,17627]
W1=[
    ((2,3,4,7,10),(4,7,10),()),
    ((2,4,5,7,8),(5,7,8),()),
    ((2,4,5,7,10),(2,7,10),()),
    ((3,4,5,7,8),(3,7,8),()),
    ((2,3,5,6,11),(2,3,11),()),
    ((4,5,6,7,10),(4,5,6),()),
    ((4,5,7,10,11),(5,7,10,11),()),
    ((3,4,6,9),(3,4,6,9),()),
    ((2,5,7),(2,5,7),(2,)),
    ((2,3),(2,3),(2,3)),
]
A=[209850,27248,26926,26726,25678,24723,24156,23324,18663,18034,17882]
W=[
    ((2,3,4,7,9),(4,7,9),()),
    ((2,3,4,6,10),(3,6,10),()),
    ((2,3,4,6,11),(2,6,11),()),
    ((2,3,5,6,9),(2,6,9),()),
    ((2,3,5,6,11),(2,3,11),()),
    ((2,4,6,8,11),(2,4,8),()),
    ((4,5,8,9,10),(4,8,9,10),()),
    ((2,4,8,9),(2,4,8,9),()),
    ((2,5,9),(2,5,9),(5,9)),
    ((9,10,11),(9,10,11),(9,10,11)),
]


def w2_test(A,W,t0):
    r=817000
    high=t0
    for Y,L,R in W:
        assert len(Y)==len(set(Y)) and set(L).union(R)<=set(Y)
        y=sum(A[i-1]+1 for i in Y)
        u=sum(A)+len(A)-y
        t=sum(A[i-1]+1 for i in L+R)
        tm=t-2*(len(L)+len(R))
        Q=2*y+t
        B0=u+2*y-r
        Z0=2*Q-S-tm+B0+max(S-r,S//2-Q)
        margin=15
        lo=u+margin
        hi=min(tm-B0-margin,(r-2*B0-margin)//3,
               -Z0-183000-margin,(r-Q-Z0-margin)//3)
        assert lo<=high<hi,(lo,high,hi)
        high=hi
        print('W2',lo,hi)
    assert high>=408500


def prefix(v,delta):
    assert len(v)%2 and all(a-b>2 for a,b in zip(v,v[1:]))
    assert v[1]+1<95000 and v[0]+1<346000
    assert v[0]-1>95000 or v[0]+1<95000
    pre=min(delta-sum(v[:i])-i-2*(v[i-1]+1) for i in range(2,len(v),2))
    end=sum(v)-len(v)+3*(v[-1]-1)-delta
    assert min(pre,end)>0
    return pre,end




def test(d,s,p1,p2,pmin,x,sig,maximum,single):
    # Either group can cost 3*(p_i - sigma)_+ in completing six variables.
    D=3*d+s-2*x+2*sig
    c=d-s
    r=x-sig-2*d+s
    loss=3*max(0,p1-sig)+3*max(0,p2-sig)
    first=s-4*d+2*x-sig
    out=dict(EbelowQ=d-sig,positiveC=c,positiveV=s,r=r,first=first,
             collision=F(2*sig,3)-D,
             origin=F(c,6)+F(p1+p2,12)-F(loss,3)-D,
             generic=F(min(c,2*s-c),3)-D,
             nonzero=F(F(c,2)+r-max(0,c-s),3)-D,
             repeated=3*pmin-D,
             p1=maximum-p1,p2=maximum-p2)
    if pmin==0:
        del out['repeated']
    if single:
        out['single']=F(F(c+p1+p2,2)-loss-2*max(0,c-s),3)-D
    assert min(out.values())>0,(d,s,p1,p2,pmin,x,sig,out)
    return out


def main(A,W,t,single):
    d=sum(A)
    s=A[0]
    assert 3*t>817000 and 5*t<2*817000 and t+d+len(A)<817000
    print('prefix',prefix(A,494500))
    w2_test(A,W,t)
    sig0=F(3*t-817000,2)
    p1=sum(A[i-1] for i in (2,7,10))
    p2=sum(A[i-1] for i in ((3,5,11) if single else (3,8,11)))
    print('E top',sig0,'C1',p1,'C2',p2)
    print('old origin cap excluded by',45*(d-11)+19*sig0-26*817000)
    assert 45*(d-11)+19*sig0-26*817000>0
    out={}
    n=0
    for dd,ss,q1,q2,x,h in product((d-11,d+11),(s-1,s+1),(p1-3,p1+3),(p2-3,p2+3),
                                  (817000,S),(0,1)):
        vals=test(dd,ss,q1,q2,A[-1]-1,x,F(h*x*sig0,817000),F(x*sig0,817000),single)
        n+=1
        for k,v in vals.items():
            out[k]=min(out.get(k,v),v)
    print(n,'vertices',', '.join(k+'='+str(v) for k,v in out.items()))


def smooth(d,s,p1,p2,t,single):
    Q=4*d-2*t-817000+111
    diff=4*d-2*817000+111
    last=2*Q-S+max(183000,S//2-Q)+max(183000,diff)
    assert last<0 and 2*(2*d-817000+32)<408500
    assert s+p1+p2+12<408490
    sig0=F(3*t-817000,2)
    out={}
    for dd,ss,q1,q2,x,h in product((408490,d),(s-3,s+3),(p1-3,p1+3),(p2-3,p2+3),
                                  (817000,S),(0,1)):
        vals=test(dd,ss,q1,q2,0,x,F(h*x*sig0,817000),F(x*sig0,817000),single)
        for k,v in vals.items():
            out[k]=min(out.get(k,v),v)
    print('continuous Q and last',Q,last,', '.join(k+'='+str(v) for k,v in out.items()))


if __name__=='__main__':
    main(A1,W1,319460,True)
    main(A,W,319550,False)
    smooth(443150,210100,70530,70629,319460,True)
    smooth(443210,209850,69438,68132,319550,False)
