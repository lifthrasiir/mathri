"""Third round, no second log and no exp but for the low rows: far x = r^2 + R(r, a) with r = sqrt(-log Q) (a < 1: sqrt(-log(Q/a)));
mean x/a - 1 = N(e,v)/D(e,v), N(0,0)=0; z(r); lgamma(a+1)/a by row."""
from starts3 import *
def farr(a0,a1,x0,x1,ratio=False,ymax=750):
    a=np.maximum(cheb(a0,a1),1e-7); x=np.exp(cheb(np.log(x0),np.log(x1))); x=x*a if ratio else x; x=np.minimum(x,900.); lv=logQ(a,x); y=-lv+(np.log(a) if a1<=1 else 0); ok=(y>.3)&(lv>-ymax); a,x,lv,y=(t[ok] for t in (a,x,lv,y))
    return fit(f'farr a {a0}..{a1} x{"/a" if ratio else ""} {x0}..{x1}',np.sqrt(y),a,x-y,scale(a,x,lv,1)/x)
def meanx(v0,v1,l0,l1,zm=39.):
    n=3*N; v=np.maximum(cheb(v0,v1,n),1/3000.); a=1/v; ph=lambda lam: np.sign(lam-1)*np.sqrt(2*np.maximum(lam-1-np.log(lam),0))
    e0,e1=(np.clip(ph(np.array(q)),-zm*np.sqrt(v),zm*np.sqrt(v)) for q in (l0,l1)); e=(e0+e1)/2-(e1-e0)/2*np.cos(np.pi*rng.uniform(0,1,n)); e=np.clip(np.where(rng.uniform(0,1,n)<.4,rng.uniform(-3,3,n)*np.sqrt(v),e),e0,e1)
    lo,hi=np.full(n,l0*.5),np.full(n,l1*1.5)
    for _ in range(60): m=np.sqrt(lo*hi); b=ph(m)>e; lo,hi=np.where(b,lo,m),np.where(b,m,hi)
    x=a*np.sqrt(lo*hi); up=x>a; lv=np.where(up,logQ(a,np.maximum(x,a)),logP(a,np.minimum(x,a))); z=-S.ndtri_exp(lv)*np.where(up,1,-1); e=z/np.sqrt(a); lam=x/a; g=np.where(up,scale(a,x,lv,1),scale(a,x,lv,0))/lam
    ok=np.isfinite(e+g); e,v,lam,g=(q[ok] for q in (e,v,lam,g)); o=[]; se,sv=np.abs(e).max(),v.max()
    for (n0,n1),(d0,d1) in SH:
        A=[(i,j) for i in range(n0+1) for j in range(n1+1) if i+j and i/n0+j/(n1+1)<=1.4]; B=[(i,j) for i in range(d0+1) for j in range(d1+1) if i+j and i/d0+j/(d1+1)<=1.4]
        m,c=lsq(np.array([(e/se)**i*(v/sv)**j for i,j in A]).T,np.array([(e/se)**i*(v/sv)**j for i,j in B]).T,lam-1,g); o.append(f'{len(A)+len(B)}:2^{np.log2(m):.1f}')
    return f'meanx 1/a {v0:.3g}..{v1:.3g} x/a {l0:.3g}..{l1:.3g} e [{e.min():.2f},{e.max():.2f}] '+'  '.join(o)
def zr(r0,r1):
    z=np.concatenate([cheb(0,39,4*N),cheb(0,3,N)]); r=np.sqrt(-S.log_ndtr(-z)); k=(r>=r0)&(r<=r1); z,r=z[k],r[k]; o=[]
    for n,d in ((3,2),(4,2),(3,3),(4,3),(4,4),(5,4),(5,5)):
        m,c=lsq(np.array([(r/r1)**i for i in range(n+1)]).T,np.array([(r/r1)**i for i in range(1,d+1)]).T,z,np.maximum(1,z)); o.append(f'{n}/{d}:2^{np.log2(m):.1f}')
    return f'z(r) r {r0}..{r1} '+' '.join(o)
def lg(a0,a1,inv):
    t=cheb(a0,a1); a=1/t if inv else np.maximum(t,1e-6); y=S.gammaln(a+1)/a-(np.log(a) if inv else 0); w=np.ones(N) if not inv else np.maximum(1,a)**.5; o=[]
    for d in (4,5,6,7,8,9):
        T=np.polynomial.chebyshev.chebvander((2*t-a0-a1)/(a1-a0),d); W=w.copy()
        for _ in range(30): c=np.linalg.lstsq(T*W[:,None],y*W,rcond=None)[0]; e=abs(T@c-y)*w; W=W*(e/e.max()+.02)**.5
        o.append(f'd{d}:2^{np.log2(e.max()):.1f}')
    return f'lgamma(a+1)/a{" - log a in 1/a" if inv else ""} {a0:.3g}..{a1:.3g} '+' '.join(o)
J=[(farr,(0,1,1.,8.)),(farr,(0,1,6.,760.)),(farr,(1,4,5,750,True)),(farr,(1,4,7,750,True)),(farr,(4,16,5,200,True)),(farr,(4,16,7,200,True)),(farr,(16,75,8,60,True)),(farr,(16,40,8,60,True)),
 (meanx,(1/16,1,.4,8)),(meanx,(1/16,1,.45,6)),(meanx,(1/16,1/4,.4,8)),(meanx,(1/4,1,.4,8)),(meanx,(0,1/16,.33,2.7)),(meanx,(0,1/16,2,9)),(meanx,(0,1/16,2.5,12)),(meanx,(0,1/16,8,60)),(meanx,(0,1/16,2.5,60)),
 (zr,(.83,27.3)),(zr,(.83,5)),(zr,(4.5,27.3)),(lg,(0,1,0)),(lg,(1,4,0)),(lg,(4,16,0)),(lg,(1/1900,1/16,1)),(lg,(1/300,1/16,1))]
if __name__=='__main__':
    with Pool(8) as p:
        for l in p.imap(go,J): print(l,flush=True)
