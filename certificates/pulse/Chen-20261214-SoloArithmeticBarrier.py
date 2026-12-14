"""Reverse bounds for one fixed four-marker certificate and method.

This checks only numerical comparisons, not an obstruction to the theorem.
Use Python 3.10+ without -O and with the two companion files in this folder.
"""
from array import array
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from ChenAster9145 import up, log_bounds, S as LOG_SCALE

spec=spec_from_file_location('solo900',Path(__file__).with_name('Chen-20261214-SoloArithmetic900.py'))
base=module_from_spec(spec)
spec.loader.exec_module(base)
M,A,R,W=base.M,base.A,base.R,base.W
MARKERS,WEIGHT=base.MARKERS,base.WEIGHT
convolution,row_factorial=base.convolution,base.row_factorial
partitions,score=base.partitions,base.score
WIDTH=9


def sieve_grid(n):
    # Return the upper s*g(s) and lower s*h(s), rounded in units 1/W.
    size = WIDTH*n+1
    G = array('Q',[0])*size
    U = array('Q',[4*W])*size
    gl, uh = array('Q',[0])*size, array('Q',[4*W])*size
    for i in range(2*n+1,size):
        j = i-n
        G[i] = G[i-1]+uh[j-1]//j
        gl[i] = gl[i-1]+up(U[j],j-1)
        if i>3*n:
            uh[i] = uh[i-1]+G[j-1]//j
            U[i] = U[i-1]+up(gl[j],j-1)
    return gl,uh


def direct_upper(D,ns=120000,nb=384):
    # Each exponent bin is subdivided into nb cells. The product d t_i/t_i
    # masses are grouped by the sum of the lower grid coordinates.
    G,U = sieve_grid(ns)
    spectrum = {}
    price = [0]*(MARKERS+1)
    for p,w in WEIGHT.items():
        j = len(p)
        assert tuple(sorted(p)) == p and all(i>=A for i in p)
        assert 0 < w <= M and (sum(p)+j)*M < D*R and j<=MARKERS
        do_upper = j%2
        vector = [1]
        for i in p:
            if (i,do_upper) not in spectrum:
                vals = []
                for k in range(i*nb,(i+1)*nb):
                    l,u = log_bounds(k+1,k)
                    vals.append(l*W//LOG_SCALE if do_upper else up(u*W,LOG_SCALE))
                spectrum[i,do_upper] = vals
            vector = convolution(vector,spectrum[i,do_upper])
        for k,v in enumerate(vector):
            dh = D*R*nb - M*(sum(p)*nb+k)
            dl = dh-j*M
            assert dl>0
            s0 = ns*dl//(A*M*nb)
            s1 = up(ns*dh,A*M*nb)
            assert 0 < s0 <= s1 <= ns*WIDTH
            f = row_factorial(p)
            if do_upper:
                price[j] -= w*U[s0]*R*nb*v//(dh*W**j*f)
            else:
                price[j] += up(w*G[s1]*R*nb*v,dl*W**j*f)
    return price


def triple_lower(p,weight,fine=768):
    # x<=y<=w, y=1-w-x. w ranges over cells [l,r]/V.
    i,j,k=p
    V=R*fine
    total=0
    for l in range(max(k*fine,up(V,3)),(k+1)*fine):
        r=l+1
        small,large=2*(V-r),2*(V-l)
        x=max(2*i*fine,2*V-4*l,large-2*(j+1)*fine)
        y=min(2*(i+1)*fine,V-r,small-2*j*fine)
        if y<=x:
            continue
        assert 0<x<y<small
        c=log_bounds(y*(large-x),x*(large-y))[0]
        total+=weight*V*c*W//(M*r*(V-l)*LOG_SCALE)
    return total


def run():
    assert __debug__
    mu=F(817,1000)
    r=2*mu-1
    direct_cap=89*mu/172
    switch_cap=13*r/24
    assert direct_cap==F(42275,100000) and direct_cap<F(423000,M)
    assert 8*r/15<switch_cap and 4*mu/switch_cap>F(19,2)
    T=sum(triple_lower(p,score(p)) for t in (1,2) for p in partitions(R-t,A)
          if len(p)==3 and score(p)>0)
    loss=19*T//2
    print('scale',W,'mass >=',T,'triple debit >=',loss)
    for D in (423000,478000):
        gain=sum(direct_upper(D))
        print('layer',D,'ideal direct <=',gain,'net <=',gain-loss)
        assert gain<loss
        if D==423000:
            assert gain-loss < -176*W//100
            assert gain*1000 < 5754*T
            assert 4*mu*T/gain>F(567,1000)
        else:
            assert gain-loss < -W//100


if __name__=='__main__':
    run()
