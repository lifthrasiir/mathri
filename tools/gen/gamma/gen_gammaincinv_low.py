#!/usr/bin/env python3
"""The certificates of path L of the binary32 `gamma_p_inv` and `gamma_q_inv` (docs/gamma_p_inv.md): writes
Mathri/Special/GammaIncInv/Low/{Data,Cert,Row}*.lean. On each interval of `a`, a C1 spline of polynomials for x/u as a function of t = u/(a+1),
u = (P Gamma(a+1))^(1/a), made by collocation for its differential equation, with integer coefficients; and the halvings (`Cut`) with which the
kernel compares it with the program's rational, read from Mathri/Special/GammaIncInv/RatData.lean (tools/gen/gamma/gen_gammaincinv.py).
needs numpy and python-flint; usage: python -X utf8 tools/gen/gamma/gen_gammaincinv_low.py
"""
import math
import os
import re
import sys
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np
from flint import arb, arb_mat, ctx, fmpz_poly

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ctx.prec = 300
OUT = 'Mathri/Special/GammaIncInv/Low'
# interval of a, row of the program, degrees in t and a, end of t, target of |dPsi/dt|, d
ROWS = [(0, 1, 0, 13, 17, Fr(29, 64), 2.0e-10, 32), (1, 2, 1, 12, 9, Fr(43, 128), 1.7e-9, 29), (2, 4, 2, 12, 9, Fr(3, 8), 1.7e-9, 29),
        (4, 6, 3, 12, 8, Fr(99, 256), 1.7e-9, 29), (6, 8, 3, 12, 8, Fr(99, 256), 1.7e-9, 29), (8, 12, 4, 12, 8, Fr(99, 256), 1.7e-9, 29),
        (12, 16, 5, 12, 10, Fr(197, 512), 1.7e-9, 29)]
GAMMA = 48    # the program's rational within GAMMA/2^32 of the spline


def cn(m): return [-((2*i+1)*arb.pi()/(2*m)).cos() for i in range(m)]
def ev(p,x,e=0):
    s=arb(0)
    for i in range(len(p)-1,e-1,-1): s=s*x+p[i]*math.perm(i,e)
    return s
def A(q): return arb(q.numerator)/q.denominator
def piece(a,t0,t1,v,d,n):   # power coefficients in X in [-1,1]
    h=(t1-t0)/2; xs=cn(n-1); c=[v+d*h,d*h]+[arb(0)]*(n-1)
    for it in range(12):
        J=[];b=[]
        for x in xs:
            t=t0+(x+1)*h; R,R1,R2=ev(c,x),ev(c,x,1)/h,ev(c,x,2)/h/h; S=R+t*R1;S1=2*R1+t*R2
            r=(a-1)*R1/R-(a+1)*S+S1/S; e0=-(a-1)*R1/R**2-(a+1)-S1/S**2; e1=(a-1)/R-(a+1)*t+2/S-t*S1/S**2; e2=t/S
            # unknowns: coefficients of (X+1)^i, i=2..n
            y=x+1; J.append([e0*y**i+e1*i*y**(i-1)/h+e2*i*(i-1)*y**(i-2)/h/h for i in range(2,n+1)]); b.append([-r])
        s=arb_mat(J).mid().solve(arb_mat(b).mid()); mx=max(abs(float(s[i,0])) for i in range(n-1))
        for i in range(2,n+1):
            for j in range(i+1): c[j]+=s[i-2,0].mid()*math.comb(i,j)
        c=[x.mid() for x in c]
        if mx<1e-40: break
    return c
# exact check. polys as dict-free lists rows (t-degree) of fmpz_poly in w
fp=fmpz_poly
def pmul(p,q):
    r=[fp([0])]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]=r[i+j]+x*y
    return r
def padd(p,q): return [(p[i] if i<len(p) else fp([0]))+(q[i] if i<len(q) else fp([0])) for i in range(max(len(p),len(q)))]
def rE(r,add,zero,dbl):
    out=[]
    for c in reversed(r):
        q=[zero]*(len(out)+1)
        for i,x in enumerate(out):
            q[i+1]=add(q[i+1],x)
            if i>=1: q[i-1]=add(q[i-1],dbl(x) if i==1 else x)
        q[0]=add(q[0],c); out=q
    return out
def E(p):
    rows=[rE([int(x) for x in r.coeffs()] or [0],lambda a,b:a+b,0,lambda a:2*a) for r in p]; L=max(map(len,rows)); rows=[r+[0]*(L-len(r)) for r in rows]
    return rE(rows,lambda a,b:[x+y for x,y in zip(a,b)],[0]*L,lambda a:[2*x for x in a])
def mag(e): return sum((1 if i==0 else 2)*(1 if j==0 else 2)*abs(x) for i,r in enumerate(e) for j,x in enumerate(r))

def check(q,ks,a0,a1,lo,hi):
    q0=math.lcm(((a0+a1)/2).denominator,((a1-a0)/4).denominator); tm,th=int((a0+a1)/2*q0),int((a1-a0)/4*q0); q1=4*max(lo.denominator,hi.denominator); am,ah=int((lo+hi)/2*q1),int((hi-lo)/4*q1)
    R=[fp(r) for r in q]; Dz=lambda p:[i*p[i] for i in range(1,len(p))]
    t_=lambda p:padd([tm*x for x in p],[fp([0])]+[th*x for x in p])
    S=padd([th*x for x in R],t_(Dz(R))); R1,S1=Dz(R),Dz(S); am1,ap1=fp([am-q1,ah]),fp([am+q1,ah])
    T1=[am1*(q0<<ks)*x for x in pmul(R1,S)]; T2=[-ap1*x for x in pmul(pmul(S,S),R)]; T3=[fp([q1*q0<<ks])*x for x in pmul(S1,R)]
    N=padd(padd(T1,T2),T3); eR,eS=E(R),E(S); lR=2*eR[0][0]-mag(eR); lS=2*eS[0][0]-mag(eS); mN=mag(E(N))
    if lR<=0 or lS<=0: return 9e9,0,0,0
    return mN/(th*2**ks*q1*lR*lS),lR/2**ks,lS/th/2**ks,mag(eS)/th/2**ks
def ri(x): return int(((x+arb(0.5)).floor()).mid().unique_fmpz())
def spline(lo,hi,n,k,T,tgt,K=80):
    lo,hi=Fr(lo),Fr(hi)
    an=[A((lo+hi)/2)+A((hi-lo)/2)*x for x in cn(k+1)]; st=[(arb(1),arb(1)) for _ in an]; Vi=arb_mat([[x**j for j in range(k+1)] for x in cn(k+1)]).inv()
    Z=[]; a0=Fr(0); w=Fr(1,8)
    while a0<T:
        w=min(2*w,Fr(1,8))
        while w>T-a0: w/=2
        while True:
            if w<Fr(1,4096): raise Exception('stuck', float(a0), dl)
            a1=a0+w
            cs=[piece(a,A(a0),A(a1),*s_,n) for a,s_ in zip(an,st)]; M=(Vi*arb_mat(cs)).mid(); ks=K
            if Z:
                pq,pk,b0,b1=Z[-1]; ratio=w/(b1-b0); ks=pk+ratio.denominator.bit_length()-1
            q=[[ri(M[j,i]*arb(2)**(ks-i-j)) for j in range(k+1)] for i in range(n+1)]
            for j in range(k+1):
                if not Z: val=(1<<ks) if j==0 else 0; der=Fr(val)*w/4
                else: f=2**(ks-pk); val=f*sum(pq[i][j]*2**i for i in range(n+1)); der=f*ratio*sum(i*pq[i][j]*2**(i-1) for i in range(1,n+1))
                assert Fr(der).denominator==1; der=int(der)
                q[1][j]=der-sum(i*q[i][j]*(-2)**(i-1) for i in range(2,n+1)); q[0][j]=val-sum(q[i][j]*(-2)**i for i in range(1,n+1))
            dl,lR,lS,uS=check(q,ks,a0,a1,lo,hi)
            if dl<=tgt: break
            w/=2
        Z.append((q,ks,a0,a1)); a0=a1
        # restart the exact solution from the data actually used, at the a nodes
        st=[(sum(arb(sum(q[i][j]*2**i for i in range(n+1)))*(2*x)**j for j,_ in enumerate(q[0]))/arb(2)**ks, sum(arb(sum(i*q[i][j]*2**(i-1) for i in range(1,n+1)))*(2*x)**j for j,_ in enumerate(q[0]))/arb(2)**ks*4/A(w)) for x in cn(k+1)]; st=[(u.mid(),v.mid()) for u,v in st]
    return Z

def rst(q,ks,w0,ew,z0,ez):  # polynomial restricted to a box: list z of lists w, floats->Fractions
    import numpy as np
    n,m=len(q),len(q[0]); Q=np.array([[x/2.0**ks for x in r] for r in q])
    def mat(c,s,n): return np.array([[math.comb(i,j)*c**(i-j)*s**j if j<=i else 0 for j in range(n)] for i in range(n)],float)
    return mat(z0/2**ez,1/2**ez,n).T@Q@mat(w0/2**ew,1/2**ew,m)
def E1(n):   # power -> basis (1, z, z^2-2, ..) on [-2,2]
    T=np.zeros((n,n)); T[0,0]=1
    for i in range(1,n):
        for j in range(i):
            c=T[i-1,j]
            if j==0: T[i,1]+=c
            else:
                T[i,j-1]+=c*(2 if j==1 else 1);
                if j+1<n: T[i,j+1]+=c
    return T
wt=lambda n:np.array([1]+[2]*(n-1))
def cheb2(P):
    C=E1(P.shape[0]).T@P@E1(P.shape[1]); m=(np.abs(C)*wt(P.shape[0])[:,None]*wt(P.shape[1])).sum(); return m,2*C[0,0]-m
def pol(co,ix,one):
    T=np.zeros((8,6))
    for c,(i,j) in zip(co,ix): T[i,j]=c
    if one: T[0,0]=1
    return T
def comp(T,xa,xb,va,vb):
    n,m=T.shape; A=np.array([[math.comb(i,j)*xa**(i-j)*xb**j if j<=i else 0 for j in range(n)] for i in range(n)],float); B=np.array([[math.comb(i,j)*va**(i-j)*vb**j if j<=i else 0 for j in range(m)] for i in range(m)],float); return A.T@T@B
def conv(a,b):
    r=np.zeros((a.shape[0]+b.shape[0]-1,a.shape[1]+b.shape[1]-1))
    for i in range(a.shape[0]):
        for j in range(a.shape[1]): r[i:i+b.shape[0],j:j+b.shape[1]]+=a[i,j]*b
    return r
def cut(row,NT,DT,q,ks,a,b,lo,hi,g,w0=0,ew=0,z0=0,ez=0,dep=0):
    def tst(w0,ew,z0,ez):
        t0=(a+b)/2+(b-a)/4*z0/2**ez; t1=(b-a)/4/2**ez; a0=(lo+hi)/2+(hi-lo)/4*w0/2**ew; a1=(hi-lo)/4/2**ew
        n=comp(NT,row[0]*t0+row[1],row[0]*t1,row[2]*a0+row[3],row[2]*a1); d=comp(DT,row[0]*t0+row[1],row[0]*t1,row[2]*a0+row[3],row[2]*a1); Q=rst(q,ks,w0,ew,z0,ez)
        e=-conv(d,Q); e[:8,:6]+=n; m,_=cheb2(e); ld,ln=cheb2(d)[1],cheb2(n)[1]   # RatP.box: (2^32 + g)*|N - D*Q| <= g*N
        return ((1+g/2.0**32)*m/ln if ld>2.0**-14 and ln>0 else 1e9),cheb2(d)
    memo={}
    def best(w0,ew,z0,ez,lim):   # (count, tree)
        key=(w0,ew,z0,ez)
        if key in memo: return memo[key]
        if tst(*key)[0]<=g/2.0**32*.999: r=(1,'l')
        elif lim==0: r=(10**6,'x')
        else:
            r=(10**6,'x')
            for k,B in (('w',[(2*w0-2,ew+1,z0,ez),(2*w0+2,ew+1,z0,ez)]),('z',[(w0,ew,2*z0-2,ez+1),(w0,ew,2*z0+2,ez+1)])):
                c=[best(*x,lim-1) for x in B]; n=c[0][0]+c[1][0]
                if n<r[0]: r=(n,(k,c[0][1],c[1][1]))
        memo[key]=r; return r
    r=best(w0,ew,z0,ez,7)
    if r[0]>=10**6: raise Exception('no cut',a,b)
    return r[1]
cnt=lambda c:1 if c=='l' else cnt(c[1])+cnt(c[2])


def tab():
    """The program's rows as (C0, C1, E0, E1, h, s, N, D)."""
    s = open('Mathri/Special/GammaIncInv/RatData.lean', encoding='utf-8').read()
    return [eval('(' + m.group(1).replace('\n', ' ') + ')') for m in re.finditer(r'def F\d+ : RatP := ⟨(.*?)⟩', s, re.S)]


def lean_cut(c):
    return '.leaf' if c == 'l' else f'(.c{c[0]} {lean_cut(c[1])} {lean_cut(c[2])})'


def lit(p):
    return '[' + ',\n    '.join('[' + ', '.join(map(str, r)) + ']' for r in p) + ']'


HEAD = '/-\nGenerated by tools/gen/gamma/gen_gammaincinv_low.py. Do not edit.\n{}\n-/\n'


def write(name, text):
    with open(f'{OUT}/{name}.lean', 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))


def row(r):
    lo, hi, f, n, k, T, tgt, d = ROWS[r]
    C0, C1, E0, E1, h, s, J, N, D = tab()[f]
    m = n + 1
    Z = spline(lo, hi, n, k, T, tgt)
    big = lambda p: np.array([[x / 2.0 ** s for x in q] + [0] * (6 - len(q)) for q in p] + [[0] * 6] * (8 - len(p)))
    c = [C0 / 2.0 ** h, C1 / 2.0 ** h, E0 / 2.0 ** h, E1 / 2.0 ** h]
    q1 = 4
    o = [f'def I : AI := ⟨{(lo + hi) * 2}, {hi - lo}, {q1}⟩', '']
    cuts = []
    for i, (q, ks, a, b) in enumerate(Z):
        q0 = math.lcm(((a + b) / 2).denominator, ((b - a) / 4).denominator)
        o += [f'/-- t from {a} to {b}. -/', f'def P{i} : LP := ⟨{ks}, {int((a + b) / 2 * q0)}, {int((b - a) / 4 * q0)}, {q0},\n    {lit([[q[u][j] for u in range(len(q))] for j in range(len(q[0]))])}⟩', '']
        cuts.append(cut(c, big(N), big(D), q, ks, float(a), float(b), lo, hi, GAMMA))
    ns = f'Mathri.Special.GammaIncInv.Low.Data{r}'
    write(f'Data{r}', HEAD.format(f'The spline of path L for a from {lo} to {hi}: {len(Z)} pieces.') + f'import Mathri.Special.GammaIncInv.LowCell\n\nset_option maxRecDepth 100000\n\nnamespace {ns}\n\n' + '\n'.join(o) + f'\nend {ns}\n')
    for i, ct in enumerate(cuts):
        ns1 = f'Mathri.Special.GammaIncInv.Low.Cert{r}x{i}'
        t = [f'theorem ok : P{i}.ok I {d} {m} = true := by decide +kernel', '', f'theorem err : P{i}.err I {d} 29 = true := by decide +kernel', '']
        if i == 0:
            t += ['theorem first : P0.first = true := by decide +kernel', '']
        else:
            t += [f'theorem join : LP.join P{i - 1} P{i} {Z[i][1] - Z[i - 1][1]} = true := by decide +kernel', '']
        t += [f'theorem cmp : RatData.F{f}.cmp (P{i}.piece I {m}) {GAMMA} {lean_cut(ct)} = true := by decide +kernel', '']
        write(f'Cert{r}x{i}', HEAD.format(f'Piece {i} of path L for a from {lo} to {hi}.') + f'import Mathri.Special.GammaIncInv.LowRow\nimport Mathri.Special.GammaIncInv.RatData\nimport Mathri.Special.GammaIncInv.Low.Data{r}\n\nset_option maxRecDepth 100000\n\nnamespace {ns1}\n\nopen Mathri.Special.GammaIncInv {ns}\n\n' + '\n'.join(t) + f'\nend {ns1}\n')
    ns2 = f'Mathri.Special.GammaIncInv.Low.Row{r}'
    C = lambda i, x: f'Cert{r}x{i}.{x}'
    t = [f'private theorem u0 : LP.Upto I RatData.F{f} {d} P0 := LP.upto_first {C(0, "first")} {C(0, "ok")} {C(0, "err")} {C(0, "cmp")}']
    for i in range(1, len(Z)):
        t.append(f'private theorem u{i} : LP.Upto I RatData.F{f} {d} P{i} := u{i - 1}.next {C(i, "join")} {C(i, "ok")} {C(i, "err")} {C(i, "cmp")}')
    t += ['', f'theorem cov : LP.Cov I RatData.F{f} ({T.numerator} / {T.denominator}) := by',
          f'  have h := u{len(Z) - 1}.2.2', f'  have e : P{len(Z) - 1}.hi = {T.numerator} / {T.denominator} := by simp only [LP.hi, P{len(Z) - 1}]; norm_num', '  rwa [e] at h', '']
    write(f'Row{r}', HEAD.format(f'Path L for a from {lo} to {hi}.') + 'import Mathri.Special.GammaIncInv.LowRow\nimport Mathri.Special.GammaIncInv.RatData\n' + ''.join(f'import Mathri.Special.GammaIncInv.Low.Cert{r}x{i}\n' for i in range(len(Z))) + f'import Mathri.Special.GammaIncInv.Low.Data{r}\nimport Mathlib.Tactic\n\nnamespace {ns2}\n\nopen Mathri.Special.GammaIncInv {ns} Mathri.Special.GammaIncInv.Low\n\n' + '\n'.join(t) + f'\nend {ns2}\n')
    return r, len(Z)


if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    with Pool(4) as p:
        for r in p.imap_unordered(row, range(len(ROWS))):
            print(r, flush=True)
