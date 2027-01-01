"""Starts of binary64 gamma_p_inv/gamma_q_inv: least squares, points drawn in x. starts.py ROW...  error = |d log x| * local scale."""
import numpy as np, sys, itertools, json, warnings
from scipy import special as S
from multiprocessing import Pool
warnings.filterwarnings('ignore')
rng=np.random.default_rng(5); N=6000
def cheb(lo,hi,n=N): return (lo+hi)/2-(hi-lo)/2*np.cos(np.pi*rng.uniform(0,1,n))
def logS(a,x):                       # P = x^a e^-x/Gamma(a+1) S
    s=np.ones_like(x); t=np.ones_like(x)
    for k in range(1,6000):
        t=t*x/(a+k); s+=t
        if (t<1e-17*s).all(): break
    return np.log(s)
def logP(a,x): return a*np.log(x)-x-S.gammaln(a+1)+logS(a,x)
def logQ(a,x):                       # x > a: the fraction by Lentz
    b=x+1-a; c=np.full_like(x,1e300); d=1/b; h=d.copy()
    for i in range(1,6000):
        an=-i*(i-a); b=b+2; d=an*d+b; d=np.where(abs(d)<1e-300,1e-300,d); c=b+an/c; c=np.where(abs(c)<1e-300,1e-300,c); d=1/d; e=d*c; h*=e
        if (abs(e-1)<1e-16).all(): break
    return a*np.log(x)-x-S.gammaln(a)+np.log(h)
def scale(a,x,lv,up): G=np.exp(a*np.log(x)-x-S.gammaln(a)-lv); h=a-x-(-G if up else G); return np.maximum(np.maximum(G,abs(h)),np.maximum(np.sqrt(x),1.))
def lsq(A,B,y,w,it=40,reg=1e-9):
    n=A.shape[1]; q=np.ones_like(y); W=w.copy(); best=(9e9,None)
    for _ in range(it):
        M=np.hstack([A,-B*y[:,None]])*(W/q)[:,None]; sc=np.abs(M).max(0)+1e-300; c=np.linalg.lstsq(np.vstack([M/sc,reg*np.eye(M.shape[1])]),np.concatenate([y*W/q,np.zeros(M.shape[1])]),rcond=None)[0]/sc
        q=1+B@c[n:]; q=np.where(q<1e-3,1e-3,q); e=np.abs(w*((A@c[:n])/q-y))
        if e.max()<best[0] and q.min()>.01: best=(e.max(),c)
        W=W*(np.minimum(e/np.percentile(e,99.9),3)+.02)**.5; W/=np.max(W/w)
    return best
def fit(tag,e,v,y,w):
    X,V=[(2*t-t.min()-t.max())/(t.max()-t.min()) for t in (e,v)]; o=[]
    for (n0,n1),(d0,d1) in (((3,2),(2,1)),((4,3),(3,2)),((5,3),(3,2)),((6,4),(4,3))):
        A=[(i,j) for i in range(n0+1) for j in range(n1+1) if i/n0+j/(n1+1)<=1.4]; B=[(i,j) for i in range(d0+1) for j in range(d1+1) if i+j and i/d0+j/(d1+1)<=1.4]
        m,c=lsq(np.array([X**i*V**j for i,j in A]).T,np.array([X**i*V**j for i,j in B]).T,y,w); o.append(f'{len(A)+len(B)}:2^{np.log2(m):.1f}')
    return f'{tag:26s} arg [{e.min():.3g},{e.max():.3g}] {"  ".join(o)}'
def low(a0,a1,f):                    # x = u R(u/(a+1), a)
    a=np.maximum(cheb(a0,a1),1e-7); x=f*(a+1)*np.maximum(cheb(0,1),1e-9); r=(x-logS(a,x))/a
    if a0==0: g=np.zeros(N); t=np.ones(N);
    if a0==0:
        for k in range(1,90): t=t*-x/k; g+=t/(a+k)
        r=-np.log1p(a*g)/a
    lv=a*(np.log(x)-r)-S.gammaln(a+1); u=x*np.exp(-r); return fit(f'low a {a0}..{a1} x<{f}(a+1)',u/(a+1),a,x/u,scale(a,x,lv,0)*u/x)
def far(a0,a1,y0,y1):                # x = y + (a-1) log y + R(log y, a), y = -log(Q Gamma(a))
    a=np.maximum(cheb(a0,a1),1e-7); x=np.exp(cheb(np.log(y0),np.log(y1))); lv=logQ(a,x); y=-(lv+S.gammaln(a)); ok=y>.9*y0; a,x,lv,y=(t[ok] for t in (a,x,lv,y)); L=np.log(y)
    return fit(f'far a {a0}..{a1} x {y0}..{y1}',L,a,x-y-(a-1)*L,scale(a,x,lv,1)/x)
def mean(v0,v1,up,zm,em):            # x = a exp(e R(e, 1/a)), e = z/sqrt(a)
    v=np.maximum(cheb(v0,v1,3*N),1/3000.); a=1/v; m=np.minimum(zm/np.sqrt(a),em); t=np.concatenate([np.maximum(rng.uniform(0,1,3*N//2),1e-3),cheb(0,1,3*N-3*N//2).clip(1e-3)])*m
    # x with (x-a-a log(x/a)) = z^2/2 about
    lam=np.ones(3*N); lo,hi=(np.full(3*N,1.),np.full(3*N,200.)) if up else (np.full(3*N,1e-40),np.full(3*N,1.))
    for _ in range(60):
        c=np.sqrt(lo*hi); b=c-1-np.log(c)>t*t/2; lo,hi=(np.where(b,lo,c),np.where(b,c,hi)) if up else (np.where(b,c,lo),np.where(b,hi,c))
    x=a*np.sqrt(lo*hi); lv=logQ(a,x) if up else logP(a,x); z=-S.ndtri_exp(lv)*(1 if up else -1); e=z/np.sqrt(a); l=np.log(x/a); ok=np.isfinite(e)&(abs(e)>1e-4); e,v,l,a,x,lv=(q[ok] for q in (e,v,l,a,x,lv))
    return fit(f'mean 1/a {v0:.3g}..{v1:.3g} {"up" if up else "low"}',e,v,l/e,abs(e)*scale(a,x,lv,up))
J=[(low,(0,1,.6)),(low,(1,2,.5)),(low,(2,4,.5)),(low,(4,8,.5)),(low,(8,16,.5)),(low,(8,16,.35)),(far,(0,1,1.,8.)),(far,(0,1,6.,760.)),(far,(1,4,4.,40.)),(far,(1,4,30.,800.)),(far,(4,16,20.,100.)),(far,(4,16,60.,1000.)),
 (mean,(.25,1,1,8,9)),(mean,(1/16,.25,1,10,9)),(mean,(0,1/16,1,39,10)),(mean,(0,1/16,1,39,3)),(mean,(0,1/16,0,39,10)),(mean,(0,1/16,0,39,2)),(mean,(1/16,.25,0,5,1.5)),(mean,(0,.25,0,8,2))]
def go(j): return j[0](*j[1])
if __name__=='__main__':
    with Pool(8) as p:
        for l in p.imap(go,J): print(l,flush=True)
