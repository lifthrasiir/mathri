# degrees of F (P = D F, l = x/a in [0, l1]) and C (Q = D a/x C, m = a/x in [0, m1]) on cells of a, in Chebyshev coefficients above 2^-59 of the value
import mpmath as mp, sys
mp.mp.prec=300
def ser(a,x):
    t=s=mp.mpf(1);k=0
    while t>mp.mpf(2)**-290*s: k+=1; t=t*x/(a+k); s+=t
    return s
def D(a,x): return mp.exp(a*mp.log(x)-x-mp.loggamma(a+1))
def C(a,x):
    if x>100+a:   # asymptotic
        t=s=mp.mpf(1);k=1
        while k<100 and abs(t)>mp.mpf(2)**-100: t=t*(a-k)/x; s+=t; k+=1
        return s
    d=D(a,x); return (1-d*ser(a,x))/d*x/a
def cheb2(f,n,m):
    xs=[mp.cos(mp.pi*(2*i+1)/(2*n)) for i in range(n)]; ys=[mp.cos(mp.pi*(2*j+1)/(2*m)) for j in range(m)]
    v=[[f(x,y) for y in ys] for x in xs]
    Tn=[[mp.cos(mp.pi*k*(2*i+1)/(2*n)) for i in range(n)] for k in range(n)]
    Tm=[[mp.cos(mp.pi*k*(2*j+1)/(2*m)) for j in range(m)] for k in range(m)]
    c=[[mp.fdot(v[i],Tm[l]) for l in range(m)] for i in range(n)]
    return [[mp.fsum(c[i][l]*Tn[k][i] for i in range(n))*(2-(k==0))*(2-(l==0))/(n*m) for l in range(m)] for k in range(n)]
def go(name,f,a0,a1,l0,l1,n=16,m=44,inv=True):
    lo,hi=(mp.mpf(0) if a1 is None else mp.mpf(1)/a1,mp.mpf(1)/a0) if inv else (mp.mpf(a0),mp.mpf(a1))
    g=lambda s,y:f((1/(lo+(hi-lo)*(1+s)/2)) if inv else lo+(hi-lo)*(1+s)/2, l0+(l1-l0)*(1+y)/2)
    c=cheb2(g,n,m); deg=[max([l for l in range(m) if abs(c[k][l])>mp.mpf(2)**-59]+[-1]) for k in range(n)]
    print(name,a0,a1,[mp.nstr(mp.mpf(z),3) for z in(l0,l1)],deg,sum(d+1 for d in deg),flush=True)
F=lambda a,l:ser(a,a*l)
G=lambda a,m:C(a,a/m)
h=mp.mpf(1)/2
w=sys.argv[1] if len(sys.argv)>1 and __name__=='__main__' else ''
if w=='P':
    for a0,a1 in ((1,2),(2,4),(4,8),(8,16)): go('F',F,a0,a1,0,1)
    go('F',F,8,None,0,h)
if w=='Q':
    for a0,a1 in ((1,2),(2,4),(4,8),(8,16)): go('C',G,a0,a1,mp.mpf(1)/1000,1)
    go('C',G,8,200,mp.mpf(1)/1000,h)
if w=='0':
    go('F0',lambda a,x:ser(a,x),0.001,1,0,1,inv=False); go('F0',lambda a,x:ser(a,x),0.001,1,0,2,inv=False)
    for x0,x1 in ((1,2),(2,4),(4,8),(8,64)): go('C0',lambda a,y:C(a,1/y),0.001,1,mp.mpf(1)/x1,mp.mpf(1)/x0,inv=False)
