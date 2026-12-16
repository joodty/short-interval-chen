"""Integer certificate for the pointwise window estimate. Python 3.10+, no -O.
Input weights by Jood / GPT from short-interval-chen, pulse/Arithmetic895.
No project spectral estimates, numerical optimizer or float inequalities.
"""
from math import prod, comb, factorial as fac
from itertools import combinations
from collections import Counter
from array import array
from functools import lru_cache
assert __debug__
W, M, R, A = 10**14, 10**6, 68, 4
H, D, E = 930000, 464999, 429999
def up(a,b): return -(-a//b)
def fmt(a): return f"{a/W:.10f}"
def mult(p): return prod(fac(c) for c in Counter(p).values())
def parts(n,b=A):
    for k in range(b,n//2+1):
        for q in parts(n-k,k):
            yield (k,)+q
    if n>=b: yield (n,)
def scalar(p):
    # mark multiplicities are for labelled subsets, including repeated cells
    c=Counter(p)
    ans=M
    def dfs(b,j,start,v):
        nonlocal ans
        for i in range(start,len(b)):
            k=b[i]
            if sum(j)+k>MAXKEY: break
            for f in range(1,min(DEG-len(j),c[k])+1):
                jt=j+(k,)*f
                if sum(jt)>MAXKEY: break
                z=v*comb(c[k],f)
                ans+=z*WT.get(jt,0)
                if len(jt)<DEG: dfs(b,jt,i+1,z)
    dfs(sorted(c),(),0,1)
    return ans

def sieve(ns):
    # directed bounds for normalized s f(s), s F(s), multiplying by 4
    n=up(D*R,A*M)*ns+2
    lo,hi=array('Q',[0])*n,array('Q',[0])*n
    ul,uh=array('Q',[4*W])*n,array('Q',[4*W])*n
    for i in range(2*ns+1,n):
        j=i-ns
        lo[i]=lo[i-1]+ul[j-1]//j
        hi[i]=hi[i-1]+up(uh[j],j-1)
        if i>3*ns:
            ul[i]=ul[i-1]+lo[j-1]//j
            uh[i]=uh[i-1]+up(hi[j],j-1)
    return lo,uh
def conv(a,b):
    if len(a)==1: return [a[0]*w for w in b]
    width=up(max(max(a),max(b),max(a)*max(b)*min(len(a),len(b))).bit_length(),8)
    def pack(c):
        return int.from_bytes(b''.join(v.to_bytes(width,'little') for v in c),'little')
    raw=(pack(a)*pack(b)).to_bytes(width*(len(a)+len(b)-1),'little')
    return [int.from_bytes(raw[k:k+width],'little') for k in range(0,len(raw),width)]
def logmass(i,neg):
    # log((i+1)/i)=2*atanh(1/(2*i+1)). Tail times W below one.
    r=2*i+1
    assert r**7>4*W
    x=2*W*(15*r**4+5*r*r+3)//(15*r**5)
    return x+2 if neg else x
def directs(ns=180000,nb=768):
    lo,uh=sieve(ns)
    @lru_cache(None)
    def mass(i,neg):
        return [logmass(k,neg) for k in range(i*nb,(i+1)*nb)]
    @lru_cache(100)
    def measures(p,neg):
        return conv(measures(p[:-1],neg),mass(p[-1],neg)) if p else [1]
    out=Counter()
    for p,w in sorted(WT.items()):
        j=len(p)
        assert tuple(sorted(p))==p and all(k>=A for k in p)
        assert D*R>(sum(p)+j)*M
        neg=w<0
        v=mult(p)*W**j
        for k,vol in enumerate(measures(p,neg)):
            dh=D*R*nb-M*(sum(p)*nb+k)
            dl=dh-M*j
            assert dl>0
            if neg:
                s=up(ns*dh,A*M*nb)
                out[j]+=w*vol*uh[s]*R*nb//(dl*v)
            else:
                s=ns*dl//(A*M*nb)
                out[j]+=w*vol*lo[s]*R*nb//(dh*v)
    return out

WT={
    (): 1000000,
    (4,): -809725,
    (5,): -769979,
    (6,): -693305,
    (7,): -653348,
    (4, 4): 619450,
    (8,): -613390,
    (4, 5): 579704,
    (9,): -595983,
    (4, 6): 503030,
    (5, 5): 539958,
    (10,): -563425,
    (4, 7): 463073,
    (5, 6): 463284,
    (11,): -530885,
    (4, 4, 4): -435105,
    (4, 8): 423115,
    (5, 7): 423326,
    (6, 6): 386610,
    (12,): -500000,
    (4, 4, 5): -403383,
    (4, 9): 405708,
    (5, 8): 383369,
    (6, 7): 346652,
    (13,): -469115,
    (4, 4, 6): -316141,
    (4, 5, 5): -389210,
    (4, 10): 373150,
    (5, 9): 365962,
    (6, 8): 306695,
    (7, 7): 306695,
    (14,): -436575,
    (4, 4, 7): -296265,
    (4, 5, 6): -286561,
    (4, 11): 340610,
    (5, 5, 5): -355403,
    (5, 10): 333404,
    (6, 9): 289288,
    (7, 8): 266737,
    (15,): -404017,
    (4, 4, 4, 4): 241035,
    (4, 4, 8): -256307,
    (4, 5, 7): -251655,
    (4, 6, 6): -259760,
    (4, 12): 309725,
    (5, 5, 6): -254366,
    (5, 11): 300864,
    (6, 10): 256730,
    (7, 9): 249330,
    (8, 8): 226780,
    (16,): -404017,
    (4, 4, 4, 5): 223261,
    (4, 4, 9): -238900,
    (4, 5, 8): -227942,
    (4, 6, 7): -219803,
    (4, 13): 278840,
    (5, 5, 7): -231870,
    (5, 6, 6): -233263,
    (5, 12): 269979,
    (6, 11): 224190,
    (7, 10): 216772,
    (8, 9): 209373,
    (17,): -386610,
    (4, 4, 4, 6): 128475,
    (4, 4, 5, 5): 206648,
    (4, 4, 10): -207544,
    (4, 5, 9): -211663,
    (4, 6, 8): -179845,
    (4, 7, 7): -179845,
    (4, 14): 246300,
    (5, 5, 8): -213069,
    (5, 6, 7): -193305,
    (5, 13): 239094,
    (6, 6, 6): -190275,
    (6, 12): 193305,
    (7, 11): 184232,
    (8, 10): 176815,
    (9, 9): 191966,
    (18,): -346652,
    (4, 4, 4, 7): 78266,
    (4, 4, 5, 6): 63841,
    (4, 4, 11): -178152,
    (4, 5, 5, 5): 145927,
    (4, 5, 10): -186679,
    (4, 6, 9): -162438,
    (4, 7, 8): -139887,
    (4, 15): 213742,
    (5, 5, 9): -173541,
    (5, 6, 8): -153348,
    (5, 7, 7): -153348,
    (5, 14): 206554,
    (6, 6, 7): -189265,
    (6, 13): 162420,
    (7, 12): 153348,
    (8, 11): 144275,
    (9, 10): 159408,
    (19,): -306695,
    (4, 4, 4, 8): 18134,
    (4, 4, 6, 6): 47943,
    (4, 4, 12): -147267,
    (4, 5, 11): -153692,
    (4, 6, 10): -129880,
    (4, 7, 9): -122480,
    (4, 8, 8): -99930,
    (4, 16): 213742,
    (5, 5, 10): -152198,
    (5, 6, 9): -135940,
    (5, 7, 8): -113390,
    (5, 15): 173996,
    (6, 14): 129880,
    (7, 13): 122463,
    (8, 12): 113390,
    (9, 11): 126868,
    (10, 10): 126850,
    (20,): -230021,
    (4, 4, 13): -120492,
    (4, 5, 12): -114104,
    (4, 6, 11): -97340,
    (4, 7, 10): -89922,
    (4, 8, 9): -82523,
    (4, 17): 193305,
    (5, 5, 11): -116324,
    (5, 6, 10): -102111,
    (5, 7, 9): -95983,
    (5, 8, 8): -73432,
    (5, 16): 173996,
    (6, 15): 97322,
    (7, 14): 62032,
    (8, 13): 55394,
    (9, 12): 47780,
    (10, 11): 52486,
    (21,): -190275,
    (4, 4, 14): -94590,
    (4, 5, 13): -96607,
    (4, 6, 12): -71961,
    (4, 7, 11): -60180,
    (4, 8, 10): -53418,
    (4, 9, 9): -65151,
    (4, 18): 156378,
    (5, 5, 12): -81948,
    (5, 6, 11): -70194,
    (5, 7, 10): -64696,
    (5, 8, 9): -56025,
    (5, 17): 144026,
}

MAXKEY=max(map(sum,WT))
DEG=max(map(len,WT))

@lru_cache(None)
def poly(k,J):
    b=[k*(k+1)**(J-1-j) for j in range(J)]+[1]
    m=[b[j]*fac(j) for j in range(J+1)]
    n=[-fac(j)*sum(comb(l,j)*b[l] for l in range(j,J+1)) for j in range(J+1)]
    return (m,n),k*(k+1)**J
@lru_cache(4096)
def coeffs(p,J):
    if not p: return [[1]],1
    P,d=coeffs(p[:-1],J)
    A,b=poly(p[-1],J)
    T=[[0]*(len(p)*J+1) for i in range(len(p)+1)]
    for i,U in enumerate(P):
        for s,B in enumerate(A):
            v=T[i+s]
            for j,x in enumerate(B):
                for k,y in enumerate(U):
                    v[j+k]+=x*y
    return T,d*b
@lru_cache(None)
def mass_vector(m,t,J):
    f=fac(m-1+m*J)
    return [[(m-t-i)**(m-1+k)*(f//fac(m-1+k)) for k in range(m*J+1)] for i in range(m-t)],f
def simplex(p,t,J):
    c,b=coeffs(p,J)
    v,d=mass_vector(len(p),t,J)
    val=sum(sum(x*y for x,y in zip(row,kernel)) for row,kernel in zip(c,v))
    assert val>0
    return R*val,b*d*mult(p)

def reflect():
    fees=Counter(); counts=Counter(); totals=Counter(); small=Counter()
    for t in range(1,R//A+1):
        for p in parts(R-t):
            m=len(p)
            if m<3 or t>m: continue
            totals[m]+=1
            w=scalar(p)
            if w<=0: continue
            if m==3: assert p[1]*M>(M-H)*R
            if m==4: assert p[3]*M>(M-H)*R and 2*A*M>(M-H)*R
            if m>=5: assert 2*A*M>(M-H)*R
            if t==m:
                small[m]+=1; continue
            counts[m]+=1
            a,b=simplex(p,t,9 if m==3 else 3 if m<=7 else 2)
            fees[m]+=up(4*H*w*W*a,E*M*b)
    for m in sorted(totals):
        print('Omega',m,totals[m],counts[m],small[m],fmt(fees[m]))
    return sum(fees.values())

if __name__=='__main__':
    assert 2*D<H and E+500000<H and WT[()]==M
    assert all(v<=0 for k,v in WT.items() if len(k)==1)
    assert all(sum(k)+len(k)<R/2 for k in WT)
    # Two actual marks cannot occur on n ~ N with Omega(n)=2, since
    # each mark is below the square root by a fixed margin.
    deb=reflect()
    print('switch',fmt(deb))
    dr=directs()
    print('direct',[(m,fmt(dr[m])) for m in sorted(dr)])
    net=sum(dr.values())-deb
    print('sum',fmt(sum(dr.values())),'net',fmt(net),net)

    assert net*10000 > 56*W
