# binary64: certificate polynomials of one C cell and one Temme cell, integers over 2^q in z = 2y, t = 2s; residual in the basis 1, 2T_k
import sys
S0=sys.argv[1]
sys.path.insert(0,S0)
import mpmath as mp
mp.mp.prec=300
from d2 import ser,D,C
def fit(f,n,m):
    xs=[mp.cos(mp.pi*(2*i+1)/(2*n)) for i in range(n)]; ys=[mp.cos(mp.pi*(2*j+1)/(2*m)) for j in range(m)]
    v=[[f(x,y) for y in ys] for x in xs]
    Tn=[[mp.cos(mp.pi*k*(2*i+1)/(2*n)) for i in range(n)] for k in range(n)]
    Tm=[[mp.cos(mp.pi*k*(2*j+1)/(2*m)) for j in range(m)] for k in range(m)]
    c=[[mp.fdot(v[i],Tm[l]) for l in range(m)] for i in range(n)]
    return [[mp.fsum(c[i][l]*Tn[k][i] for i in range(n))/(n*m) for l in range(m)] for k in range(n)]  # in e_k e_l (e_0 = 1)
E=[[1],[0,1]]
for k in range(2,90):
    a=[0]+E[-1]; b=E[-2] if k>2 else [2]
    E.append([x-(b[i] if i<len(b) else 0) for i,x in enumerate(a)])
def mono(c,cut,q):
    c=[[int(mp.nint(x*2**q)) if abs(x)>cut else 0 for x in r] for r in c]
    cnt=sum(1 for r in c for x in r if x)
    R=max(k for k,r in enumerate(c) if any(r))+1; L=max(l for r in c for l,x in enumerate(r) if x)+1
    out=[[0]*L for _ in range(R)]
    for k in range(R):
        for l in range(L):
            if c[k][l]:
                for i,x in enumerate(E[k]):
                    for j,y in enumerate(E[l]): out[i][j]+=c[k][l]*x*y
    for r in out:
        while r and r[-1]==0: r.pop()
    return out,cnt
def add(*ps):
    n=max(map(len,ps)); o=[]
    for i in range(n):
        rs=[p[i] for p in ps if i<len(p)]; m=max(map(len,rs)); o.append([sum(r[j] for r in rs if j<len(r)) for j in range(m)])
    return o
sc=lambda c,p:[[c*x for x in r] for r in p]
zl=lambda a,b,p:[[ (a*r[j] if j<len(r) else 0)+(b*r[j-1] if j else 0) for j in range(len(r)+1)] for r in p]
tl=lambda a,b,p:add(sc(a,p),[[]]+sc(b,p))
dz=lambda p:[[j*x for j,x in enumerate(r)][1:] for r in p]
def toE(r):
    acc=[]
    for c in reversed(r):
        n=[0]*(len(acc)+1)
        for k,x in enumerate(acc):
            n[k+1]+=x
            if k==1: n[0]+=2*x
            elif k>1: n[k-1]+=x
        n[0]+=c; acc=n
    return acc
def bound(p):
    p=[toE(r) for r in p]; L=max(map(len,p)); tot=0
    for l in range(L):
        c=toE([r[l] if l<len(r) else 0 for r in p]); tot+=(1 if l==0 else 2)*sum(abs(x)*(1 if k==0 else 2) for k,x in enumerate(c))
    return tot
def cres(p,q):  # 128 R
    a=sc(-1,tl(6,1,zl(2,1,p))); b=sc(-1,tl(6,1,zl(2,1,zl(2,1,dz(p)))))
    return add([[128<<q]],sc(-128,p),sc(16,zl(2,1,p)),a,b)
def tres(p,g,h,q): # w = z/6, u = (6+t)/16
    # (1-w) g + 2w S - (1-w)(1-w^2)/2 u S_w - (1-w) h;  S_w = 6 S_z ; times 6*36*32/6... = 216*16*2
    K=216*32
    t1=sc(K//6,zl(6,-1,g)); t2=sc(K//3,zl(0,1,p)); t4=sc(-(K//6),zl(6,-1,h))
    d=dz(p); d=zl(6,-1,d); d=add(sc(36,d),[[0,0]+[-x for x in r] for r in d]); t3=sc(-6,tl(6,1,d))
    return add(t1,t2,t3,t4),K
def fmt(p): return '[['+'],\n   ['.join(', '.join(map(str,r)) for r in p)+']]'
if __name__=='__main__':
    q=76
    f=lambda s,y:C(1/((6+2*s)/16),1/((6+2*s)/16)/((2+2*y)/8)) if y>-1 else 1
    for n,m in ((14,48),):
        c=fit(f,n,m); p,cnt=mono(c,mp.mpf(2)**-70,q); print('C',cnt,len(p),len(p[0]),mp.nstr(mp.log(mp.mpf(bound(cres(p,q)))/2**(q+7),2),5),mp.nstr(mp.log(max(abs(x) for r in p for x in r),2),4),flush=True)
    from d1 import S as Sf
