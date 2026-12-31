"""Second round: the far rows as functions of (e, v), the low row of a >= 16 in 1/a, wider rows of a."""
from starts2 import *
def low2(v0,v1,f):                    # x = u R(u v, v), v = 1/a, u = (P Gamma(a+1))^(1/a)
    v=np.maximum(cheb(v0,v1),1/1500.); a=1/v; x=f*a*np.maximum(cheb(0,1),1e-9); r=(x-logS(a,x))/a; lv=a*(np.log(x)-r)-S.gammaln(a+1); u=x*np.exp(-r)
    return fit(f'low2 1/a {v0:.3g}..{v1:.3g} x<{f}a',u/a,v,x/u,scale(a,x,lv,0)*u/x)
def fary(a0,a1,r0,r1,ymax=750):       # x = y + (a-1) log y + R(log y, a) for r0 a <= x <= r1 a
    a=cheb(a0,a1); x=np.minimum(a*np.exp(cheb(np.log(r0),np.log(r1))),900.); lv=logQ(a,x); y=-(lv+S.gammaln(a)); ok=(y>1)&(lv>-ymax); a,x,lv,y=(t[ok] for t in (a,x,lv,y)); L=np.log(y)
    return fit(f'fary a {a0}..{a1} x/a {r0}..{r1}',L,a,x-y-(a-1)*L,scale(a,x,lv,1)/x)
J=[(low,(1,4,.5)),(low,(4,16,.5)),(low,(4,16,.4)),(low2,(0,1/16,.4)),(low2,(0,1/16,.35)),(low2,(1/16,1/4,.45)),(low2,(1/4,1,.45)),
 (mean2,(1/16,1/4,6,190)),(mean2,(1/4,1,6,750)),(mean2,(0,1/16,2,8)),(mean2,(0,1/16,2.5,12)),(mean2,(0,1/16,6,60)),(mean2,(0,1/16,2.5,60)),(mean2,(0,1/16,.33,2.7)),
 (fary,(1,4,6,750)),(fary,(4,16,6,200)),(fary,(1,2,5,750)),(fary,(2,4,5,400)),(fary,(4,8,5,200)),(fary,(8,16,5,100))]
if __name__=='__main__':
    with Pool(8) as p:
        for l in p.imap(go,J): print(l,flush=True)
