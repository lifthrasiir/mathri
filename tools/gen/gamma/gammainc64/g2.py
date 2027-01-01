from g1 import *
import concurrent.futures as cf
def Qr(a,x):  # Q e^E sqrt(2 pi a), and P the same, exactly enough
    E=x-a-a*mp.log(x/a)
    with mp.workprec(int(380+1.5*E)):
        a=+a; x=+x; t=s=mp.mpf(1); k=0; lim=mp.mpf(2)**(-mp.mp.prec)
        while t>lim*s: k+=1; t=t*x/(a+k); s+=t
        gi=1/G(a); E=x-a-a*mp.log(x/a); r=mp.sqrt(2*mp.pi*a)*mp.exp(E); p=gi*s   # P r = F/G
        return p,r-p,E,r
def S2(a,w):
    l=(1+w)/(1-w); x=a*l; p,qq,E,r=Qr(a,x)
    with mp.workprec(int(380+1.5*E)):
        j=mp.erfc(mp.sqrt(E))/2*r if E>0 else r/2
        return qq-j if w>=0 else j-p
def job(a):
    kind,A,i=a; ao=aof(A,i); last=A==2; j=3 if last else 2
    if kind=='F': return mono(fit(lambda s,y:ser(ao(s),ao(s)*(2+2*y)/2**j),*((50,50) if last else (32,48))),cut,q)
    if kind=='C': return mono(fit(lambda s,y:C(ao(s),ao(s)*2**j/(2+2*y)),*((50,50) if last else (36,70))),cut,q)
    if kind=='S': return mono(fit(lambda s,y:S2(ao(s),y/3),*((38,50) if last else (28,48))),cut,q)
def run(a): return cached('%s_%d_%d'%a,lambda:job(a))
if __name__=='__main__':
    todo=[(k,A,i) for A,i in cells for k in 'FCS']
    with cf.ProcessPoolExecutor(4) as ex:
        for a,r in zip(todo,ex.map(run,todo)): print(a,r[1],len(r[0]),max(map(len,r[0])),flush=True)
