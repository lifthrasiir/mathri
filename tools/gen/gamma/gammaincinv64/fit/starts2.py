"""The part near the mean and z(t): l = log(x/a) = N(e,v)/D(e,v), N(0,0)=0, e = z/sqrt(a), v = 1/a; z = t R(t), t = sqrt(-log(4pq))."""
from starts import *
SH=(((3,2),(2,1)),((4,2),(2,1)),((4,3),(3,2)),((5,3),(3,2)),((6,4),(4,3)))
def mean2(v0,v1,l0,l1,zm=39.):        # l0 <= x/a <= l1, |z| <= zm
    n=3*N; v=np.maximum(cheb(v0,v1,n),1/3000.); a=1/v
    ph=lambda lam: np.sign(lam-1)*np.sqrt(2*np.maximum(lam-1-np.log(lam),0))
    e0,e1=(np.clip(ph(np.array(q)),-zm*np.sqrt(v),zm*np.sqrt(v)) for q in (l0,l1))
    e=(e0+e1)/2-(e1-e0)/2*np.cos(np.pi*rng.uniform(0,1,n)); c=np.where(rng.uniform(0,1,n)<.4,rng.uniform(-3,3,n)*np.sqrt(v),e); e=np.clip(c,e0,e1)
    lo,hi=np.full(n,l0*.5),np.full(n,l1*1.5)
    for _ in range(60): m=np.sqrt(lo*hi); b=ph(m)>e; lo,hi=np.where(b,lo,m),np.where(b,m,hi)
    x=a*np.sqrt(lo*hi); up=x>a; lv=np.where(up,logQ(a,np.maximum(x,a)),logP(a,np.minimum(x,a)))
    z=-S.ndtri_exp(lv)*np.where(up,1,-1); e=z/np.sqrt(a); l=np.log(x/a); g=np.where(up,scale(a,x,lv,1),scale(a,x,lv,0))
    ok=np.isfinite(e+g); e,v,l,g=(q[ok] for q in (e,v,l,g)); o=[]; se,sv=np.abs(e).max(),v.max()
    for (n0,n1),(d0,d1) in SH:
        A=[(i,j) for i in range(n0+1) for j in range(n1+1) if i+j and i/n0+j/(n1+1)<=1.4]; B=[(i,j) for i in range(d0+1) for j in range(d1+1) if i+j and i/d0+j/(d1+1)<=1.4]
        m,c=lsq(np.array([(e/se)**i*(v/sv)**j for i,j in A]).T,np.array([(e/se)**i*(v/sv)**j for i,j in B]).T,l,g); o.append(f'{len(A)+len(B)}:2^{np.log2(m):.1f}')
    return f'mean 1/a {v0:.3g}..{v1:.3g} x/a {l0:.3g}..{l1:.3g} e [{e.min():.2f},{e.max():.2f}] '+'  '.join(o)
def zt(t0,t1):
    z=np.concatenate([cheb(0,39,4*N),cheb(0,3,N)]).clip(1e-3); lq=S.log_ndtr(-z); t=np.sqrt(-(np.log(4)+lq+np.log1p(-np.exp(lq)))); k=(t>=t0)&(t<=t1); z,t=z[k],t[k]; o=[]
    for n,d in ((2,2),(3,2),(3,3),(4,3),(4,4),(5,5)):
        m,c=lsq(np.array([(t/t1)**i for i in range(n+1)]).T,np.array([(t/t1)**i for i in range(1,d+1)]).T,z/t,t*np.maximum(1,z)); o.append(f'{n}/{d}:2^{np.log2(m):.1f}')
    return f'z(t) t {t0}..{t1} '+' '.join(o)
J=[(zt,(0,27.3)),(zt,(0,6)),(zt,(5,27.3))]+[(mean2,q) for q in ((1/4,1,.4,8),(1/4,1,.4,5),(1/16,1/4,.4,4),(1/16,1/4,.4,8),(1/16,1/2,.4,5),(0,1/16,.4,4),(0,1/16,.3,3),(0,1/16,.25,2),(0,1/16,1.8,60),(0,1/16,3,60),(0,1/16,1e-18,.45),(0,1/16,.02,.5))]
if __name__=='__main__':
    with Pool(8) as p:
        for l in p.imap(go,J): print(l,flush=True)
