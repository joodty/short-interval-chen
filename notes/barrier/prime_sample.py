"""Exact prime counts for two test intervals in central.md. No estimates of F."""
from bisect import bisect_right
from math import isqrt
from fractions import Fraction as F
R=2**36
top=2**21
sieve=bytearray([1])*top
sieve[:2]=b'\x00\x00'
for p in range(2,isqrt(top)+1):
    if sieve[p]:
        sieve[p*p:top:p]=b'\x00'*((top-1-p*p)//p+1)
primes=[p for p in range(top) if sieve[p]]
small=[p for p in primes if R<p**5 and 4*p<=4096]
assert min(small)**5>R
for lo,hi,l in [(F('.480'),F('.520'),R//2),(F('.444'),F('.556'),R-R//32)]:
    def floorpower(x):
        k=0
        for j in reversed(range(37)):
            if (k+2**j)**x.denominator < R**x.numerator:
                k+=2**j
        assert k**x.denominator < R**x.numerator < (k+1)**x.denominator
        return k
    low, upper=floorpower(lo),floorpower(hi)
    count=pairs=0
    for idx,p in enumerate(small):
        for q in small[idx+1:]:
            a=p*q
            if not low<a<=upper:
                continue
            lower=l//a
            end=R//a
            assert end<top
            n=bisect_right(primes,end)-bisect_right(primes,lower)
            if not n:continue
            pairs+=1
            count+=n
            # r is the only variable. Uniform bounds at both ends certify all r in (lower,end].
            assert lower>q and min(a,lower)>2048
            assert max(4*p,4*q)<=4096
            # H_phi=1-1-1=-1, only nontrivial split is pq | r, and K_*=2.
            # Check (2) of uniform.md independently at the other cutoff.
            assert (4*max(p,q))**5<R**2 and (2*min(a,lower))**5>R**2
    print('R',R,'l',l,'p,q both <=1024, t in',lo,hi,'prime pairs',pairs,'valid pqr count',count)
    assert (pairs,count)==((4314,47602233) if lo==F(".480") else (8985,6880051))
