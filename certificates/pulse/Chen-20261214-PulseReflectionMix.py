"""Exact checks for the multiprime reflection at h=0.817.

The only input from the four-marker study is the literal integer coefficient
table. All partitions include the boundary sum(k_i+1)=68. This checks
finite statements, not analytic estimates.
"""
from ast import parse, Assign, literal_eval, Name, Constant, NodeTransformer
from pathlib import Path
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F


class Normalize(NodeTransformer):
    def visit_Name(self, node):
        assert node.id == "M"
        return Constant(10**6)


def weights():
    path = Path(__file__).with_name('Chen-20261214-SoloArithmetic900.py')
    tree = parse(path.read_text(encoding='utf-8-sig'))
    body = [stmt.value for stmt in tree.body if isinstance(stmt, Assign)
            and any(isinstance(x, Name) and x.id == 'WEIGHT' for x in stmt.targets)]
    assert len(body)==1
    return literal_eval(Normalize().visit(body[0]))


W = weights()
assert W[()] == 10**6
A, R = 4, 68
h0 = F(817,1000)
E = F(102,1000)
s655 = {4:F('0.356900'), 5:F('0.364250'), 6:F('0.368000')}


def bins(m, lo=A, lower=None, upper=R-1):
    if lower is None:
        lower = R-m
    if m == 1:
        for v in range(max(lo,lower), upper+1):
            yield v,
    else:
        for v in range(lo,upper//m+1):
            for tail in bins(m-1,v,lower-v,upper-v):
                yield (v,)+tail


def score(p):
    return sum((-1)**j * W.get(c,0) for j in range(5) for c in combinations(p,j))


def census():
    all_bins = Counter()
    hits = Counter()
    largest, edge = 0, 0
    for m in range(3,17):
        for p in bins(m):
            t = R-sum(p)
            assert 1<=t<=m
            all_bins[m]+=1
            if score(p)<=0:
                continue
            hits[(m,t==m)]+=1
            largest=max(largest,p[-1])
            if t==m:
                edge=max(edge,p[-1])
            assert p[-1]<=45
            assert p[0]<=R//m
    print("all cells =",sum(all_bins.values()), "active cells by number and boundary =",sorted(hits.items()))
    print("interior positives =",sum(v for (m,b),v in hits.items() if not b),
          "boundary positives =",sum(v for (m,b),v in hits.items() if b))
    print("max positive index =", largest, "boundary maximum =", edge)


def powers():
    for a,s in s655.items():
        # All four upper envelopes and their differences with d are affine on a trapezoid.
        vals = []
        for h in [h0,F(1)]:
            for d in [F(8,100),s*(2*h-h0)/h0]:
                vals.append([1-h-2*d, 1-2*h+F(46,68),
                             2-3*h+2*d-F(a,68), 2-4*h+4*d, d])
        ub=[max(row[i] for row in vals) for i in range(4)]
        margin=[max(row[i]-row[-1] for row in vals) for i in range(4)]
        print("k",a,"s",s,"upper",ub,"E-d",margin,"e",float(max(ub)/2))
        assert max(ub)<=2*E
        assert max(margin)<=-F(3,100)
        assert s<=min(F(317,1000)+E/2,F(2255,10000)+E+F(a,136))
    assert F(1,2) < F(46,68)
    assert F(1)-F(46,68)>F(1,4)
    assert F(1)-h0 < F(19,100)
    assert (F(1)-F(46,100))/2 > F(19,100)
    assert F(1)-(1-h0)/F(46,100)>F(3,5)>F(7,12)
    assert F(1,4)>1-h0
    assert F(8,100)<h0-F(1,2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    powers()
    census()
