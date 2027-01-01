# how fast S(1/a, w) = (Q - erfc(sqrt E)/2) sqrt(2 pi a) e^E is approximated on pieces of 1/a, |w| <= 1/3
import mpmath as mp, sys
mp.mp.prec=260
def P(a,x):
    t=s=mp.mpf(1);k=0
    while t>mp.mpf(2)**-250: k+=1; t=t*x/(a+k); s+=t
    return mp.exp(a*mp.log(x)-x-mp.loggamma(a+1))*s
def S(a,w):
    l=(1+w)/(1-w); x=a*l; E=a*(l-1-mp.log(l))
    r=mp.sqrt(2*mp.pi*a)*mp.exp(E)
    if w>=0: return (1-P(a,x)-mp.erfc(mp.sqrt(E))/2)*r
    return (mp.erfc(mp.sqrt(E))/2-P(a,x))*r
def cheb2(f,n,m):
    xs=[mp.cos(mp.pi*(2*i+1)/(2*n)) for i in range(n)]; ys=[mp.cos(mp.pi*(2*j+1)/(2*m)) for j in range(m)]
    v=[[f(x,y) for y in ys] for x in xs]
    Tn=[[mp.cos(mp.pi*k*(2*i+1)/(2*n)) for i in range(n)] for k in range(n)]
    Tm=[[mp.cos(mp.pi*k*(2*j+1)/(2*m)) for j in range(m)] for k in range(m)]
    c=[[sum(v[i][j]*Tm[l][j] for j in range(m)) for l in range(m)] for i in range(n)]
    return [[sum(c[i][l]*Tn[k][i] for i in range(n))*(2-(k==0))*(2-(l==0))/(n*m) for l in range(m)] for k in range(n)]
if __name__=="__main__":
  for a0,a1,wm in [(mp.mpf(1),2,mp.mpf(1)/3),(2,4,mp.mpf(1)/3),(4,8,mp.mpf(1)/3),(8,16,mp.mpf(1)/3),(8,40,mp.mpf(1)/3),(16,100,mp.mpf(1)/3)]:
      u0,u1=mp.mpf(1)/a1,mp.mpf(1)/a0
      f=lambda x,y:S(1/(u0+(u1-u0)*(1+x)/2),wm*y)
      c=cheb2(f,16,34)
      tot=0;deg=[]
      for k in range(16):
          d=-1
          for l in range(34):
              if abs(c[k][l])>mp.mpf(2)**-60: d=l
          deg.append(d); tot+=d+1
      print(mp.nstr(a0,3),a1,deg,tot,flush=True)
