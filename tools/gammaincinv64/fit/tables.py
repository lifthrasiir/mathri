"""tables.h: the 12 rows of the start (27 coefficients of (4,3)/(3,2) and the 4 of the arguments, as floats), z(r), lgamma(a+1)/a, and
the constants 1/Gamma*(a), 1/Gamma(a+1) of the density (doubles, in 1/a or a)."""
from pathlib import Path
import starts4 as T, starts3, starts2, starts, numpy as np, sys
from starts import *
from mpmath import mp, mpf
A17=[(i,j) for i in range(5) for j in range(4) if i+j<=5]; B10=[(i,j) for i in range(4) for j in range(3) if 0<i+j<=4]
def one(name,e,v,y,w,mean):
    if mean: s=(1/abs(e).max(),0.,1/v.max(),0.)
    else: s=(2/(e.max()-e.min()),-(e.max()+e.min())/(e.max()-e.min()),2/(v.max()-v.min()),-(v.max()+v.min())/(v.max()-v.min()))
    s=[float(np.float32(q)) for q in s]; X,V=e*s[0]+s[1],v*s[2]+s[3]; A=[t for t in A17 if not mean or t!=(0,0)]
    m,c=lsq(np.array([X**i*V**j for i,j in A]).T,np.array([X**i*V**j for i,j in B10]).T,y,w,60); c=list(c)
    if mean: c=[0.]+c
    return name,m,s+c
def grab(f,args,mean):
    g=[]
    if mean:
        o=(T.np,); src=T.meanx; keep=T.lsq
        def cap(A,B,y,w,*k): return keep(A,B,y,w)
        import inspect; code=inspect.getsource(T.meanx).replace('o=[]; se,sv','return (e,v,lam-1,g); se,sv'); ns=dict(vars(T)); exec(code,ns); return ns['meanx'](*args)
    import inspect; ns=dict(vars(T)); ns['fit']=lambda tag,e,v,y,w:(e,v,y,w); exec(inspect.getsource(f),ns); return ns[f.__name__](*args)
R=[('low 0..1',starts.low,(0,1,.62),0),('low 1..4',starts.low,(1,4,.52),0),('low 4..16',starts.low,(4,16,.5),0),('low 16..',T.low2,(1/1900,1/16,.38),0),
 ('far 0..1 a',T.farr,(0,1,.95,8.5),0),('far 0..1 b',T.farr,(0,1,7.,760.),0),('far 1..4',T.farr,(1,4,6,750,True),0),('far 4..16',T.farr,(4,16,6,200,True),0),
 ('mean 1..16',T.meanx,(1/16,1,.42,7.5),1),('mean 16.. a',T.meanx,(0,1/16,.32,2.8),1),('mean 16.. b',T.meanx,(0,1/16,2.3,9.5),1),('mean 16.. c',T.meanx,(0,1/16,8,62),1)]
def go(k): n,f,a,m=R[k]; return one(n,*grab(f,a,m),m)
def poly(f,lo,hi,d,w=None):
    n=4*d+20; x=(lo+hi)/2-(hi-lo)/2*np.cos(np.pi*(np.arange(n)+.5)/n); c=np.polynomial.chebyshev.Chebyshev.fit(x,np.array([float(f(t)) for t in x]),d,domain=[lo,hi]).convert(kind=np.polynomial.Polynomial).coef; return c
if __name__=='__main__':
    with Pool(8) as p: rows=p.map(go,range(12),1)
    for n,m,c in rows: print(f'{n:14s} 2^{np.log2(m):.1f}  max coef {max(map(abs,c)):.3g}')
    z=np.concatenate([cheb(0,39,40000),cheb(0,3,8000)]); r=np.sqrt(-S.log_ndtr(-z)); s=27.4; m,cz=lsq(np.array([(r/s)**i for i in range(6)]).T,np.array([(r/s)**i for i in range(1,5)]).T,z,np.maximum(1,z)); print('z(r) 5/4',np.log2(m))
    mp.prec=100; lgs=[]
    for lo,hi,d in ((0,1,8),(1,4,8),(4,16,8)):
        g=lambda t: mp.loggamma(mpf(t)+1)/mpf(t); c=poly(g,lo,hi,d); t=np.linspace(max(lo,1e-6),hi,200); print('lg',lo,np.log2(max(abs(np.polyval(c[::-1],q)-float(g(q))) for q in t))); lgs.append(c)
    g=lambda w:(mp.loggamma(1/mpf(w)**2+1)*mpf(w)**2+2*mp.log(mpf(w))); xx=cheb(1/43.6,1/4,3000); yy=np.array([float(g(q)) for q in xx]); VM=np.polynomial.chebyshev.chebvander((2*xx-1/43.6-1/4)/(1/4-1/43.6),8); W=xx**-2.; W0=W.copy()
    for _ in range(60): cc=np.linalg.lstsq(VM*W[:,None],yy*W,rcond=None)[0]; ee=abs(VM@cc-yy)*W0; W=W*(ee/ee.max()+.02)**.5
    c=np.polynomial.chebyshev.Chebyshev(cc,domain=[1/43.6,1/4]).convert(kind=np.polynomial.Polynomial).coef; t=np.linspace(1/43.6,1/4,200); print('lg inf',np.log2(max(abs(np.polyval(c[::-1],q)-float(g(q)))/q**2 for q in t))); lgs.append(c)
    D=[]; st=lambda v: mp.sqrt(2*mp.pi)*mp.exp((1/mpf(v)-mpf(1)/2)*mp.log(1/mpf(v))-1/mpf(v))/mp.gamma(1/mpf(v)); ND=11
    for k,(f,lo,hi) in enumerate([(lambda a:1/mp.gamma(mpf(a)+1),0,1),(st,.5,1),(st,.25,.5),(st,.125,.25),(st,1/16,.125),(lambda v: st(v) if v>1e-6 else 1-mpf(v)/12,0,1/16)]):
        c=poly(f,lo,hi,ND); t=np.linspace(lo+1e-9,hi,100); print('dens',k,np.log2(max(abs(np.polyval(c[::-1],q)/float(f(q))-1) for q in t)),max(abs(c))); D.append(c)
    F=lambda c:'{'+','.join(float.hex(float(np.float32(q)))+'f' for q in c)+'}'; H=lambda c:'{'+','.join(float.hex(float(q)) for q in c)+'}'
    open(str(Path(__file__).resolve().parent.parent/'tables.h'),'w').write('static const float gs_row[12][31]={'+',\n'.join(F(c) for _,_,c in rows)+'};\nstatic const float gs_z[9]='+F(list(cz[:6])+list(cz[7:]))+';\n#define gs_zd1 '+repr(float(cz[6]))+'\n\n#define ZS %r\nstatic const float gs_lg[4][9]={'%(1/s)+','.join(map(F,lgs))+'};\nstatic const double gs_dens[6][12]={'+',\n'.join(map(H,D))+'};\n')
