# certificate polynomials of one cell of a in the new variables, cached, with their bounds
import sys; S0=sys.argv[1]; sys.path.insert(0,S0)
from g2 import *
import concurrent.futures as cf
from fractions import Fraction as Fr
q=86; cut=mp.mpf(2)**-78
def S2f(a,w):
    l=(1+w)/(1-w); x=a*l; E=x-a-a*mp.log(l)
    with mp.workprec(520 if E>250 else int(420+1.5*E)):
        a=+a; w=+w; l=(1+w)/(1-w); x=a*l; E=x-a-a*mp.log(l); r=mp.sqrt(2*mp.pi*a)*mp.exp(E); j=mp.erfc(mp.sqrt(E))/2*r if E>0 else r/2
        if w<0:
            t=s=mp.mpf(1);k=0;lim=mp.mpf(2)**(-mp.mp.prec)
            while t>lim*s: k+=1;t=t*x/(a+k);s+=t
            return j-s/G(a)
        if E<=250:
            t=s=mp.mpf(1);k=0;lim=mp.mpf(2)**(-mp.mp.prec)
            while t>lim*s: k+=1;t=t*x/(a+k);s+=t
            return r-s/G(a)-j
        # Lentz for Q*r = x^a e^-x/Gamma(a) r * 1/(x+1-a-...)
        b=x+1-a; c=mp.mpf(10)**200; d=1/b; h=d; i=0
        while True:
            i+=1; an=-i*(i-a); b+=2; d=1/(an*d+b); c=b+an/c; e=c*d; h*=e
            if abs(e-1)<mp.mpf(2)**-500: break
        return a*h/G(a)-j
# u = (A + B t)/2^i ; w = (al + be z)/N ; F: H, r1, r2 ; C: H, r1, r2 ; l0, L
AC={0:dict(A=6,B=1,i=3,w=(4,7,30),F=(2,4,5),C=(4,3,2),l=Fr(1,2),L=4),
    1:dict(A=6,B=1,i=4,w=(4,7,30),F=(2,4,5),C=(4,1,1),l=Fr(1,2),L=4),
    2:dict(A=10,B=3,i=6,w=(4,7,30),F=(2,4,5),C=(4,9,10),l=Fr(1,2),L=4),
    3:dict(A=2,B=1,i=6,w=(0,3,10),F=(4,3,4),C=(4,4,5),l=Fr(1,4),L=4),
    4:dict(A=6,B=1,i=5,w=(4,7,30),F=(2,4,5),C=(4,9,10),l=Fr(1,2),L=4),
    5:dict(A=6,B=1,i=6,w=(4,7,30),F=(2,4,5),C=(4,9,10),l=Fr(1,2),L=4)}
aof=lambda K:(lambda s:(lambda n:mp.mpf(2)**K['i']/n if n else mp.inf)(K['A']+K['B']*2*s))
lamz=lambda z,H,r1,r2:r2*(2+z)/(H*(2*(r1+r2)+(r2-r1)*z))
SZ={0:((32,46),(34,60),(30,56)),1:((26,46),(30,56),(24,54)),2:((28,48),(32,54),(26,54)),3:((26,46),(28,50),(24,60)),4:((24,48),(26,54),(22,54)),5:((22,50),(24,54),(20,54))}
def cj(a):
    k,c=a; K=AC[c]; ao=aof(K)
    def f():
        if k=='h': return mono(fit(lambda s,y:1/G(ao(s)),40,1),cut,q)
        if k in('JR','JL','JM'):
            lm=mp.mpf(1)/2 if k=='JM' else mp.mpf(K['L'] if k=='JR' else K['l'].numerator)/(1 if k=='JR' else K['l'].denominator)
            return mono(fit(lambda s,y:J(lm-1-mp.log(lm),ao(s)),60,1),mp.mpf(2)**-90,q)
        if k=='F': return mono(fit(lambda s,y:ser(ao(s),ao(s)*lamz(2*y,*K['F']))/G(ao(s)),*SZ[c][0]),cut,q)
        if k=='C': return mono(fit(lambda s,y:C(ao(s),ao(s)/lamz(2*y,*K['C']))/G(ao(s)),*SZ[c][1]),cut,q)
        if k=='S':
            al,be,N=K['w']; return mono(fit(lambda s,y:(S2f if c==3 else S2)(ao(s),(al+be*2*y)/mp.mpf(N)),*SZ[c][2]),cut,q)
        if k=='s0':
            al,be,N=K['w']; return mono(fit(lambda s,y:(lambda w:-mp.mpf(1)/3 if abs(w)<mp.mpf(10)**-30 else (1-g(w))*(1-w)/(2*w))((al+be*2*y)/mp.mpf(N)),1,90),cut,q)
    return cached('n_%s_%d'%a,f)
# --- the residuals as in Lean
pz=zl; pt=tl
row=lambda p:[r[0] if r else 0 for r in p]
lift=lambda h:[[x] for x in h]
dm=lambda r1,r2,p:pz(2*(r1+r2),r2-r1,p)
def radd(*ps):
    n=max(map(len,ps)); return [sum(p[i] for p in ps if i<len(p)) for i in range(n)]
rsc=lambda c,p:[c*x for x in p]
def rprod(p,r):
    if not p or not r: return []
    o=[0]*(len(p)+len(r)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(r): o[i+j]+=a*b
    return o
rder=lambda p:[i*x for i,x in enumerate(p)][1:]
rmag=lambda p:sum(abs(x)*(1 if i==0 else 2) for i,x in enumerate(toE(p)))
rlow=lambda p:(lambda e:e[0]-sum(2*abs(x) for x in e[1:]))(toE(p))
rat=lambda k,r:sum(x*k**i for i,x in enumerate(r))
pat=lambda k,p:[rat(k,r) for r in p]
def fres(K,h,p):
    H,r1,r2=K['F']; A,B,i=K['A'],K['B'],K['i']
    return add(sc(4*r1*2**i,add(sc(H,dm(r1,r2,lift(h))),sc(-H,dm(r1,r2,p)),sc(r2,pz(2,1,p)))),sc(-H,pt(A,B,pz(2,1,dm(r1,r2,dm(r1,r2,dz(p)))))))
def cres(K,h,p):
    H,r1,r2=K['C']; A,B,i=K['A'],K['B'],K['i']
    return add(sc(4*r1*2**i,add(sc(H,dm(r1,r2,lift(h))),sc(-H,dm(r1,r2,p)),sc(r2,pz(2,1,p)))),
      pt(-A,-B,add(sc(4*r1*r2,pz(2,1,p)),sc(r2,pz(2,1,pz(2,1,dm(r1,r2,dz(p))))))))
def sres(K,p,p0,h):
    al,be,N=K['w']; A,B,i=K['A'],K['B'],K['i']
    return add(sc(2*N*N*be*2**i,pz(N-al,-be,add([[2**q]],sc(-1,lift(h))))),sc(4*N*N*be*2**i,pz(al,be,add(p,sc(-1,[p0])))),
      sc(-N,pt(A,B,pz(N-al,-be,pz(N-al,-be,pz(N+al,be,dz(p)))))))
def jres(A,B,K,s,i,n,p): return radd(rsc(-2**(n+1),rprod(rprod([A,B],[A,B]),rder(p))),rsc(-B*2**n,rprod([A,B],p)),rsc(-B*2**(i+1)*K,p),[B*2**(i+1+q)*s])
def aR(al,be,N,k,n): return [] if n==0 else radd([(2**q//(2*k+3))*N**(2*n)],rprod([al,be],rprod([al,be],aR(al,be,N,k+1,n-1))))
def root(K,s,n):
    al,be,N=K['w']; M=[N-al,-be]
    hR=radd([2**q*N**(2*n+2)],rsc(-1,rprod(M,rprod([al,be],aR(al,be,N,0,n))))); qR=radd(rsc(2**q,M),rsc(-2,rprod([al,be],s)))
    rR=radd(rprod(qR,rprod(qR,hR)),rsc(-2**(3*q)*N**(2*n+3),M)); return hR,qR,rR
L2=lambda x:float(mp.log(mp.mpf(x)+mp.mpf(2)**-400,2))
if __name__=='__main__':
    c=int(sys.argv[2]); K=AC[c]; ks=[(k,c) for k in ('S','C','F','s0','h','JR','JL')]
    if len(sys.argv)>3: ks=[(k,c) for k in sys.argv[3].split(',')]
    with cf.ProcessPoolExecutor(7) as ex: R=dict(zip(ks,ex.map(cj,ks)))
    if len(sys.argv)>3: sys.exit()
    P={k:R[k,c][0] for k in ('S','C','F','s0','h','JR','JL')}; print('terms',{k:R[k,c][1] for k in P},flush=True)
    A,B,i=K['A'],K['B'],K['i']; h=row(P['h']); c0=rlow(h)/2**q; H,r1,r2=K['F']
    print('1/G >=',c0,'F eps',L2(bound(fres(K,h,P['F'])))-L2(16*min(r1,r2)*r1*H*2**i*c0)-q)
    H,r1,r2=K['C']; print('C eps',L2(bound(cres(K,h,P['C'])))-L2(16*min(r1,r2)*r1*H*2**i*c0)-q)
    al,be,N=K['w']; n=64; hR,qR,rR=root(K,P['s0'][0],n); d=mp.mpf(rmag(rR))/(2**(3*q)*N**(2*n+4)); p1=mp.mpf(rmag(qR))/(2**q*N); p0=mp.mpf(rlow(qR))/(2**q*N); h0=mp.mpf(rlow(hR))/(2**q*N**(2*n+2))
    r=mp.mpf(3)/5; e=2*(mp.mpf(n)/2**q+r**(2*n)/(1-r*r)); b0=(d+p1**2*e)/(h0*p0); print('root d',L2(d),'e',L2(e),'p0,p1,h0',float(p0),float(p1),float(h0),'b0',L2(b0))
    M=mp.mpf(bound(sres(K,P['S'],P['s0'][0],h)))/(2*N**3*be*2**(q+i)); print('S res',L2(M),'eps',L2((b0+M)/(mp.mpf(2)/5*c0)))
    n=100
    for nm,l in (('JR',mp.mpf(K['L'])),('JL',mp.mpf(K['l'].numerator)/K['l'].denominator)):
        k=l-1-mp.log(l); KK,ss=int(mp.nint(k*2**n)),int(mp.nint(mp.sqrt(k/2)*2**n)); rj=mp.mpf(rmag(jres(A,B,KK,ss,i,n,row(P[nm]))))/(B*mp.mpf(2)**(n+i+1+q)); print(nm,'res/kappa',L2(rj/k),'decay',float(mp.exp(-k*(2**i/(A-2*B)-2**i/(A+2*B)))) if A!=2*B else '')
    l=K['l']; ld=l.denominator
    print('ends R',L2(rmag(radd(rsc(K['L'],radd(row(P['JR']),pat(2,P['S']))),rsc(-1,pat(2,P['C'])))))-q,'L',L2(rmag(radd(row(P['JL']),rsc(-1,pat(-2,P['S'])),rsc(-1,pat(2,P['F'])))))-q)
