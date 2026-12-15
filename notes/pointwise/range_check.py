from positive_insertion_check import top as ins, shapes
from positive_extension_check import top as ext
from leaf_check import threshold, rebate, old_top, D,delta,F,scale,up

def grid():
    for u in range(271000,315500,100):
        s=u+129000
        p=u+100
        L=D-2*s
        sig=(3*s-D)//2+50
        # unified conditions for the three free variables, taking the sharper Gamma.
        geom=min((1549300+2*u)*2//11,(2*u+1484900-sig)//5,(2000000-3*128750-sig-p-110)//3,
                (4000000-6*128750-4*sig-3*p-220)//4,(4000000-7*128750-3*sig-p-max(0,128750-sig)-220)//6)
        old=max(old_top(u) if u<299400 else 0,ext(u) if 290000<=u<307500 else 0,ins(u) if u>=307500 else 0)
        yield u,s,L,sig,geom,old


def geometry(u,s,L,sig,cap):
    # Accompany the three-prime modulus by all smooth factors up to truncation.
    p=u+100; W=cap+2; lam=128750
    assert W<=388452 and s-p>lam+2 and 9*s<4*D
    assert s+W<871250
    assert delta-W>9*12000 and delta-u<3*76000
    assert W+p+2<700000 and W+350000<742500
    assert 11*cap-4*u+14<2*1549355 and 21*W+5*(delta-u)<6*1549355
    assert 371100+2<371240 and 12000>2
    assert 3*(W-u+lam)-D+sig<0 and sig<u and W-u<u
    assert W+p+7500+sig<D and 2*W+10000+193125<D
    assert 5*W+sig<2*u+1485000
    assert 3*W+p+sig < 2*D-3*lam
    assert 4*(W+sig-D)+6*lam+3*p < 0
    assert 6*W+3*sig+p+7*lam+max(0,lam-sig)<4*D
    assert (W+p+7500)*D<871250*(D-sig)
    assert W+p<871250
    assert L>111000 and 2*L>128750

def logbound(m,n):
    # scale times log(m/n), upper rounded.
    assert m>=n>0
    v=up(scale*(m-n),m+n)
    w=up(v*v,scale)
    z=v
    a=0
    for k in range(5):
        a+=up(2*z,2*k+1)
        z=up(z*w,scale)
    return a+up(2*z*scale,11*(scale-w))

def integral(y,H,A,B,f,g):
    # y,H,A,B are integral in units 1/(120*10^6).
    # scale times integral of (f/r+g/H) / [r(y-r)] divided by 400.
    if B<=A:return 0
    assert 0<A<B<y
    logQ=logbound(B*(y-A),A*(y-B))
    m=120*D
    return up(m*m*((f*H+g*y)*A*B*logQ+scale*f*(B-A)*y*H),400*y*y*H*A*B)

def price(y,Y,H,a,z10):
    # y<=d-p<=Y, H<=.498-d. z10=10 times maximum ratio.
    # Sufficient lower bound for r, with the bound enlarged outwards.
    h=120*H
    low=max(a,h*10//z10)
    hi=60*Y
    if low>=hi:return 0
    t=120*y
    return (integral(t,h,low,min(hi,h//4),115,0)+
            integral(t,h,max(low,h//4),min(hi,h//3),60,220)+
            integral(t,h,max(low,h//3),hi,0,400))

def proof():
    levels=(30,40,43,45,50,90)
    stats=[[0]*len(levels) for _ in range(4)]
    cnt=0
    for u,s,L,sig,g,o in grid():
        assert g>=o
        geometry(u,s,L,sig,g)
        c=sum(shapes(F(s,D))[1])
        # the cell prices (including both corrections) are at most 1
        assert c<scale
        i=(u>=290000)+(u>=300000)+(u>=307500)
        for d in range(371240,g,50):
            e=min(d+50,g)
            y=d-u-100; Y=e-u
            H=delta-e
            U=threshold(u,e) if u<307500 else L
            C=c-rebate(u,U)
            assert 0<=C<=c
            A=max(120*y-40*(delta-u),120*(d-371100))
            for j,z in enumerate(levels):
                bound=price(y,Y,H,A,z)
                charge=up(2*100*(e-d)*bound,u*D)
                stats[i][j]+=C*charge
            cnt+=1
    sc=scale**2
    print('grid cells',cnt,'columns',levels,'units 1e-12')
    for row in stats:
        print(*[up(v*10**12,sc) for v in row])
    assert up(sum(r[2] for r in stats)*10**12,sc)<=15209308337
    assert up(sum(r[1] for r in stats)*10**12,sc)<=10806503284
    assert up(sum(r[0] for r in stats)*10**12,sc)<=1478147147
    assert up(sum(r[-1] for r in stats)*10**12,sc)<=70697612381
    assert up((stats[0][5]+stats[1][4]+stats[2][2]+stats[3][1])*10**12,sc)<=15107245242
    print('total',*[up(sum(vals)*10**12,sc) for vals in zip(*stats)])
    for a,b,c,d in ((90,50,40,40),(90,43,43,43),(90,50,43,40)):
        price1=sum(stats[i][levels.index(z)] for i,z in enumerate((a,b,c,d)))
        print('piecewise',a,b,c,d,up(price1*10**12,sc))

if __name__=='__main__':
    from margin_check import Q, logs, trap
    def j(t):
        l,u=logs(t-2)
        return l//(t-1), -((-u)//(t-1))
    assert trap(j,F(3),F(4),5,1024)[1] < F('.15')
    assert F(logs(F(3))[1],Q)+F(1,3) < F('1.4375')
    proof()
