# gs_dens in gi64_tab.h: row 0 (1/Gamma(1+a), a in [0,1]) refitted with 14 coefficients by Remez (relative error), the others padded with zeros

from mpmath import *
import re
mp.prec=250; N=14
f=lambda a:rgamma(1+a)
def remez():
    x=[(1-cos(pi*i/N))/2 for i in range(N+1)]
    for _ in range(12):
        M=matrix(N+1,N+1); b=matrix(N+1,1)
        for i,t in enumerate(x):
            for j in range(N): M[i,j]=t**j
            M[i,N]=(-1)**i*f(t); b[i]=f(t)
        c=lu_solve(M,b); p=[c[j] for j in range(N)]
        e=lambda t:polyval(p[::-1],t)/f(t)-1
        g=[(1-cos(pi*mpf(i)/600))/2 for i in range(601)]; v=[e(t) for t in g]; ex=[]
        for i in range(601):
            if all(abs(v[i])>=abs(v[k]) for k in (i-1,i+1) if 0<=k<601):
                if ex and sign(v[ex[-1]])==sign(v[i]):
                    if abs(v[i])>abs(v[ex[-1]]): ex[-1]=i
                else: ex.append(i)
        if len(ex)<N+1: break
        x=[g[i] for i in ex[:N+1]]
    return p
p=[float(c) for c in remez()]
h=lambda y:re.sub(r'p',lambda m:'p',float(y).hex())
s=open('tools/gen/gamma/gammaincinv64/tables.h').read()
i=s.index('static const double gs_dens'); j=s.index('};',i)+2
rows=re.findall(r'\{([^{}]*)\}',s[i:j])
out=[p]+[[float.fromhex(q) for q in r.split(',')][:12]+[0.0,0.0] for r in rows[1:]]
s=s[:i]+'static const double gs_dens[6][14]={'+',\n'.join('{'+','.join(h(y) for y in r)+'}' for r in out)+'};'+s[j:]
open('tools/gen/gamma/gammaincinv64/tables.h','w',newline='\n').write(s)
print(p)
