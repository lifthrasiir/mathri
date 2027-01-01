# fker.py S celllean cell kind(F|C) row out E90|auto : Lean certificates of PF (series) or PC (fraction); ranges of y per kind
import sys,math,struct,re; S0,src,c,kind,row_i,out=sys.argv[1:7]; Eopt=sys.argv[7]; row_i=int(row_i); sys.argv=['x',S0,'0','0']; sys.path.insert(0,S0)
import ops; from fcb import *; from ps import body
ops.ANYORDER=True
from math import comb
RT=7359186146747302452
T={'F0':((1.8,-.5,-.2,.5),),'F1':((1.8,-.5,-.2,.5),),'F2':((1.8,-.5,-.2,.5),),'F3':((1.8,-.5,-.2,.5),),'F4':((1.75,-.25,-.25,.25),),
   'C0':((-.25,2.5,.25,.5),),'C1':((-.25,2.0,.25,0.0),),'C2':((-.25,1.9,.25,-.1),),'C3':((-.25,1.8,.25,-.2),)}
k={'F':185,'C':223}[kind]; nm='P'+kind; row=tab('T'+kind)[row_i]; co=row[:k]; qs=T[kind+str(row_i)][0]; sg,ta=Q(row[k+4]),Q(row[k+5])
A0,B0,i0=[(6,1,3),(6,1,4),(10,3,6),(2,1,6)][int(c)] if len(c)==1 else eval(c)
def lin(p,q):
    d=math.lcm(p.denominator,q.denominator); g=math.gcd(math.gcd(int(p*d),int(q*d)),d); return int(p*d)//g,int(q*d)//g,d//g
sg_=sg if sg not in(Q(row[k+4]),) or True else sg
As=lin(sg*Q(A0,2**i0)+ta,sg*Q(B0,2**i0)); Ay=(0,1,2)
# ---- polynomial of the program
class P2:
    def __init__(p,d): p.d={m:v for m,v in d.items() if v}
    def lift(x): return x if isinstance(x,P2) else P2({(0,0):Q(x)})
    def __add__(p,q):
        q=P2.lift(q); r=dict(p.d)
        for m,v in q.d.items(): r[m]=r.get(m,0)+v
        return P2(r)
    __radd__=__add__
    def __mul__(p,q):
        q=P2.lift(q); r={}
        for (a,b),v in p.d.items():
            for (e,f),w_ in q.d.items(): r[a+e,b+f]=r.get((a+e,b+f),0)+v*w_
        return P2(r)
    __rmul__=__mul__
    def __neg__(p): return P2({m:-v for m,v in p.d.items()})
def progpoly():
    env={'s':P2({(1,0):Q(1)}),'y':P2({(0,1):Q(1)}),'c':[P2({(0,0):Q(x)}) for x in co],'F':lambda a,b,c_:a*b+c_}
    for st in body(nm).split(';'):
        st=st.strip()
        if not st.startswith('D '): continue
        if 'v0,l0' in st: break
        for d in re.split(r',(?=[a-z]+\d*=)',st[2:]):
            v,e=d.split('=',1)
            if v in('u2','w2'): env[v]=P2({}); continue
            env[v]=eval(e,env)
    return env['c'][0]+env['u1']+env['w1']+env['t']+env['c'][k-1]
def cheb1(r):
    o=[0]*len(r)
    for n,a in enumerate(r):
        for j in range(n//2+1): o[n-2*j]+=a*comb(n,j)
    return o
def pmagE(d):   # {(i,j):coef} in t,z monomials, |t|,|z|<=2
    n=max(m[0] for m in d)+1; m_=max(m[1] for m in d)+1
    M=[[d.get((i,j),0) for j in range(m_)] for i in range(n)]; M=[cheb1(r) for r in M]
    tot=0
    for j in range(m_):
        col=cheb1([M[i][j] for i in range(n)])
        tot+=sum(abs(v)*(1 if i==0 else 2)*(1 if j==0 else 2) for i,v in enumerate(col))
    return tot
def subst(p,A,a):  # s=(A0+A1 t)/A2, y=(a0+a1 z)/a2
    r=P2({}); sv=P2({(0,0):Q(A[0],A[2]),(1,0):Q(A[1],A[2])}); yv=P2({(0,0):Q(a[0],a[2]),(0,1):Q(a[1],a[2])})
    sp=[P2({(0,0):Q(1)})]; yp=[P2({(0,0):Q(1)})]
    for _ in range(max(m[0] for m in p.d)): sp.append(sp[-1]*sv)
    for _ in range(max(m[1] for m in p.d)): yp.append(yp[-1]*yv)
    for (i,j),v in p.d.items(): r=r+sp[i]*yp[j]*v
    return r
q=open(S0+'/'+src,encoding='utf-8').read(); i=q.index('\n  '+kind.lower()+' := [['); cert=eval(q[i+7:q.index(']]',i)+2].strip().lstrip('=').strip())
pp=progpoly(); dev=subst(pp,As,Ay)+P2({(i,j):-Q(v*RT,2**150) for i,r in enumerate(cert) for j,v in enumerate(r)})
E90=int(pmagE(dev.d)*2**90)+2 if Eopt=='auto' else int(Eopt)
print(kind,row_i,'deviation',E90,'= %.4f units'%(E90/2**37),'degrees',max(m[0] for m in pp.d),max(m[1] for m in pp.d))
# ---- rounding, TwoSum as six steps for PF
def leanS(ops_): 
    f=lambda a:f'.{a[0]} {a[1]}'
    return '['+', '.join((f'.two ({f(o[1])}) ({f(o[2])})' if o[0]=='two' else '.one (.'+o[0]+' '+' '.join(f'({f(a)})' for a in o[1:])+')') for o in ops_)+']'
def two6(a,b): r=rof(a,b).push('two',a,b,outs=6); return r
_run=Abs.run
def run6(c_,ops_,av):
    av=list(av)
    for o in ops_:
        if o[0]!='two': av=_run(c_,[o],av); continue
        a,b=[cst(x[1]) if x[0]=='c' else av[x[1]] for x in o[1:]]; s=c_.addX(a,b); r=c_.rnd(s); J=A(2**1256,0,0,0,1074)
        av=[A(r.e,0,s.e,s.p,r.g),J,J,J,J,A(s.m+r.e,max(s.l-r.e,0),0,s.p,r.g)]+av
    return av
_push=Rec.push
def push(R,op,*a,outs=1):
    if outs<6: return _push(R,op,*a,outs=outs)
    R.ops.append((op,)+tuple(R.ref(x) for x in a)); s=R.cnt; R.cnt+=6; return V(R,s),V(R,s+5)
Rec.push=push
cl=lambda x:-(-x.numerator//x.denominator)
rng={'F':[(Q(1),'L',None)],'C':[(Q(1),'M',None)]}[kind]
split=kind=='F' and row_i in(1,2,3)
# units of y: kappa+3|y|max+1/100, in eighths of 2^-53
if kind=='F' and row_i<4: R_=([('K',Q(1),25)] if row_i==3 else [])+[('L',Q(1),38 if split else 50)]+([('M',Q(1),50)] if split else [])
elif kind=='F': R_=[('L',Q(1),44)]
else: R_=[('M',Q(1),{0:38,1:25,2:50,3:50}[row_i])]
up=lambda x:((x>>190)+1)<<190
n_='f' if kind=='F' else 'c'; tw=two6 if kind=='F' else two
o=[f'def {n_}co : List ℕ := [{", ".join(str(w(x)) for x in co)}]\n']; OPS=[]; ix={}; ce={}; hh={}; lo_=10**9; hi_=0
for form in (True,False):
    R,e=kernel(nm,co,form); c0=e['c'][0]; a,b=tw(c0,e['u1']); c1,d=tw(a,e['w1']); v,l=tw(c1,e['t']); lo=l+(b+d+e['u2']+e['w2'])+e['c'][k-1]
    f='F' if form else 'N'; ih,il=R.cnt-1-v.s,R.cnt-1-lo.s; ix[f]=(ih,il)
    OPS.append(f'def {n_}os{f} : List SL.Stp := {leanS(R.ops)}\n')
    o.append(f'theorem {n_}os{f}_poly : polyTOK {n_}os{f} [syS, syY] {n_}co {ih} {il} ⟨{As[0]}, {As[1]}, {As[2]}, 0, 1, 2, 40, 24⟩ 150 (Cheb.pmap (Cheb.rsc rt2pi) cell.{n_}) {E90} = true := by decide +kernel\n')
    for r_,Y,ff in R_:
        Yi=int(Y*U); avs=A(U+1,0,10*2**203,0,200); avy=A(Yi,0,ff*2**200,0,200)
        r=run6(Abs(2**256,0),R.ops,[avs,avy]+[cst(w(x)) for x in co]); h,l_=r[ih],r[il]
        e_=up(l_.e); hn=-(-(e_+E90*2**166+2**194)*10000//2**203); hh[r_]=max(hh.get(r_,0),hn); m_=up(l_.m+l_.e); mm=up(h.m); kk=h.l>>200<<200
        lo_=min(lo_,kk*10000//U-1); hi_=max(hi_,-(-(mm+m_)*10000//U)+1)
        print(f,r_,len(R.ops),'steps hi [%.4f,%.4f] rounding %.4f sum %.4f rel %.3f'%(h.l/U,h.m/U,l_.e/2**203,hn/1e4,hn/1e4/(h.l/U)))
        o.append(f'theorem {n_}os{f}_rnd{r_} : rndTOK ⟨2 ^ 256, 0⟩ {n_}os{f} [avSg, avY {Yi} {ff}] {n_}co {ih} {il} {mm} {kk} {m_} {e_} = true := by decide +kernel\n')
        ce[f,r_]=f'⟨{mm}, {kk}, {m_}, {e_}, {E90}, {n_}os{f}_rnd{r_}, {n_}os{f}_poly, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩'
print('l u',lo_,hi_,'h',hh)
W_=lambda x:f'SL.word {w(float(x))}'
o.append(f'def {n_}sb : Sb := ⟨{As[0]}, {As[1]}, {As[2]}, 0, 1, 2, 40, 24⟩\n')
o.append(f'def {n_}prog : FProg := ⟨fun b => if b then {n_}osF else {n_}osN, {n_}co, fun b => if b then {ix["F"][0]} else {ix["N"][0]}, fun b => if b then {ix["F"][1]} else {ix["N"][1]}, {W_(sg)}, {W_(ta)}, '+', '.join(W_(x) for x in qs)+'⟩\n')
for r_,Y,ff in R_:
    o.append(f'theorem {n_}cert{r_} (b : Bool) : FCert cell.{n_} ({n_}prog.os b) {n_}prog.co ({n_}prog.i b) ({n_}prog.j b) {n_}sb {int(Y*U)} {ff} {hh[r_]} {lo_} {hi_} := by\n  cases b\n  · exact ⟨{ce["N",r_]}, by decide⟩\n  · exact ⟨{ce["F",r_]}, by decide⟩\n')
open(out,'w',encoding='utf-8',newline='\n').write('\n'.join(o)); open(out+'.ops','w',encoding='utf-8',newline='\n').write('\n'.join(OPS))
