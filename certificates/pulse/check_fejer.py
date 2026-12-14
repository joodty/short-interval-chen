"""Finite tests only, see notes/pulse/Fejer.md."""
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
from random import Random
from itertools import product
rng=Random(238812)
tests=0
for n in range(2,9):
 for q in range(2,6):
  for rep in range(6):
    vals={(i,j):rng.randrange(-4,5) for i,j in product(range(n), repeat=2)}
    def a(i,j):return vals.get((i,j),0)
    def c(h,g):return sum(a(i,j)*a(i+g,j)*a(i,j+h)*a(i+g,j+h) for i,j in vals)
    r=[q]+[2*(q-t) for t in range(1,q)]
    z=sum(r[h]*r[g]*c(h,g) for h,g in product(range(q),repeat=2))
    w=sum(r[h]*r[g]*c(h,g) for h,g in product(range(1,q),repeat=2))
    total=0
    f2=0
    for u,v in product(range(1-q,n),repeat=2):
        block=[[a(u+i,v+j) for j in range(q)] for i in range(q)]
        f2+=sum(x*x for row in block for x in row)
        total+=sum(sum(x*y for x,y in zip(A,B))**2 for A in block for B in block)
    assert f2==q*q*sum(x*x for x in vals.values())
    assert w<=z==total
    tests+=1
print("Fejer expansion incl diagonal and Frobenius overlap",tests)
