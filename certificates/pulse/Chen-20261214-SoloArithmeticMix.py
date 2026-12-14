"""Conditional price budget for a multi-marker extension of the exceptional-set method.

Analytic applicability of the direct estimates is not certified.
"""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
spec=spec_from_file_location('solo900',Path(__file__).with_name('Chen-20261214-SoloArithmetic900.py'))
base=module_from_spec(spec)
spec.loader.exec_module(base)
assert __debug__
base.WIDTH=9
base.H,base.D4=817000,375700
for t in range(1,17):
    for p in base.partitions(68-t,4):
        if len(p)>=3 and t<len(p) and p[-1]>=46:
            assert base.score(p)<=0
prices={}
for d in (477000,475000,474000,473000,472000):
    base.D=d
    prices[d]=sum(base.direct(ns=90000,nb=256))
    print("D",d,"direct lower",prices[d],flush=True)
cost=sum(base.loss([base.D4]*334,768).values())
print("base debit",cost,"scale",base.W)
for s in (375700,370500,370000,368000):
    debit=base.up(cost*base.D4,s)
    print("s",s,"debit",debit,"conditional net",[(d,v-debit) for d,v in prices.items()])
