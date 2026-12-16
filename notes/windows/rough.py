"""Independent exact certificate for the complementary divisor sieve."""
from math import comb, prod, factorial
from collections import Counter
from classical import parts, up, mult
from rough_weights import WT
assert __debug__
R,A=67,4
W,F=10**8,10**15

def test(k):
    z,m=sum(k),len(k)
    a=[set() for j in range(m+1)]
    a[0].add(0)
    for v in k:
        for j in range(m,0,-1):
            a[j].update(b+v for b in a[j-1])
    for j,S in enumerate(a):
        for b in S:
            left=(b<=31 and z-b+m-j>=36)
            right=(z-b<=31 and b+j>=36)
            if not(left or right):return False
    return True

def price(k):
    v=W
    def walk(c,j,row,a,weight):
        nonlocal v
        for i in range(j,len(c)):
            r,n=c[i]
            if a+r>31: break
            for h in range(1,n+1):
                p=row+(r,)*h
                if a+h*r>31 or a+h*r+len(p)>35:break
                w=weight*comb(n,h)
                v+=WT.get(p,0)*w
                walk(c,i+1,p,a+h*r,w)
    walk(sorted(Counter(k).items()),0,(),0,1)
    return v

def jensen(k,t):
    m=len(k); a=[1]+[0]*m
    for r in k:
        for j in range(m,-1,-1):
            a[j]=a[j]*(r+1)+(r*a[j-1] if j else 0)
    volume=sum((-1)**i*comb(m,i)*(t-i)**(m-1) for i in range(t))
    top=R*a[t]*volume
    bot=comb(m,t)*prod(r*(r+1) for r in k)*mult(k)*factorial(m-1)
    return top,bot

def certify():
    assert R*47<3200 and R*53>3500 and 2*R*47+100*A<100*R
    assert all(k==tuple(sorted(k)) and k[0]>=A and sum(k)<=31 and sum(k)+len(k)<=35 for k in WT)
    fees=Counter();cnt=Counter();mz=W
    for t in range(1,R//A+1):
        for k in parts(R-t,A):
            m=len(k)
            if m<max(2,t) or not test(k):continue
            sc=price(k)
            assert sc>=0
            cnt[m]+=1;mz=min(mz,sc)
            if m>t:
                u,v=jensen(k,t)
                fees[m]+=up(F*sc*u,W*v)
    print('rows',len(WT),'retained',sum(cnt.values()),'min',mz)
    for m in sorted(cnt):print(m,cnt[m],fees[m]/F)
    net=sum(fees.values())
    print('upper',net,'/',F,net/F)
    assert net*1000<1510*F
    return net
if __name__=='__main__':certify()