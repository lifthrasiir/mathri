# all certificate polynomials for a >= 1, cached; their residuals
import sys, json, os, time
S0=sys.argv[1]; sys.path.insert(0,S0)
from e1 import *
from d1 import S as Sf
q=86; cut=mp.mpf(2)**-78
mp.mp.prec=360
cells=[(6,3),(6,4),(6,5),(6,6),(2,6)]
def aof(A,i): return lambda s: 2**i/(A+2*s) if A+2*s!=0 else mp.inf
def cached(name,f):
    p=f'{S0}/cache_{name}.json'
    if os.path.exists(p): return json.load(open(p))
    t=time.time(); r=f(); json.dump(r,open(p,'w')); print(name,'computed',round(time.time()-t),'s',flush=True); return r
G=lambda a:mp.gamma(a+1)*mp.exp(a)*a**-a/mp.sqrt(2*mp.pi*a)
def g(w):
    l=(1+w)/(1-w); return mp.mpf(1) if abs(w)<1e-30 else abs(l-1)/mp.sqrt(2*(l-1-mp.log(l)))
def J(k,a):
    y=mp.sqrt(k*a); return mp.sqrt(2*mp.pi*a)/2*(mp.exp(y*y)*mp.erfc(y) if y<20 else mp.nsum(lambda n:(-1)**int(n)*mp.fac2(2*n-1)/(2*y*y)**n,[0,40])/(y*mp.sqrt(mp.pi)))
which=sys.argv[2:] if len(sys.argv)>2 else []
