from range_check import grid, geometry, shapes, rebate, threshold, D, delta, F, scale, up, integral

def price(y,Y,H,a,z10):
    # y<=d-p<=Y, H<=.498-d. z10=10 times maximum ratio.
    # Sufficient lower bound for r, with the bound enlarged outwards.
    h=120*H
    low=max(a,h*10//z10)
    hi=60*Y
    if low>=hi:return 0
    t=120*y
    low,hi=t-hi,t-low
    return (integral(t,h,low,min(hi,h//4),115,0)+
            integral(t,h,max(low,h//4),min(hi,h//3),60,220)+
            integral(t,h,max(low,h//3),hi,0,400))

def proof():
    levels=(30,40,43,45,50,55,60,70,80,90)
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
    print('total',*[up(sum(vals)*10**12,sc) for vals in zip(*stats)])
    for a,b,c,d in ((90,50,40,40),(90,43,43,43),(90,50,43,40)):
        price1=sum(stats[i][levels.index(z)] for i,z in enumerate((a,b,c,d)))
        print('piecewise',a,b,c,d,up(price1*10**12,sc))

if __name__=='__main__':
    proof()
