# gsm.py S CellS.lean OUT|- : Lean certificates of the rows for a < 1 (H = TF[5], K = TC[4], TC[5]) on their boxes
import sys,math,struct,re; S0,src,out=sys.argv[1:4]; sys.argv=['x',S0,'0','0']; sys.path.insert(0,S0)
import ops; from fcb import *; from ps import body
ops.ANYORDER=True
from math import comb
q=open(S0+'/'+src,encoding='utf-8').read()
def lst(nm):
    i=q.index('\n  '+nm+' := [')+len(nm)+7; d=0; j=i
    while True:
        d+=(q[j]=='[')-(q[j]==']'); j+=1
        if d==0: break
    return eval(q[i:j].strip().lstrip('=').strip())
h=lst('h'); g=lst('g'); c4=lst('c4'); c5=lst('c5')
hp=[[2*(r[j] if j<len(r) else 0)+(r[j-1] if j else 0) for j in range(len(r)+1)] for r in g]
hp+=[[0]]*(len(h)-len(hp)); hp=[[r[0]+(h[i] if i<len(h) else 0)]+list(r[1:]) for i,r in enumerate(hp)]
Q4=Q(1,4)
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
e8=2**200   # an eighth of 2^-53
JOBS=[('h','F',5,'hpoly sc',hp,(1,1,4),(-1,1,4),(1.,-.75,0.,1.),[('A1',Q4,1,3*Q4,4*e8,200),('A2',Q4,1,2*Q4,0,200),('A3',Q4,1,Q4,0,200),('B0',3*Q4,0,3*Q4,4*e8,200),('B1',3*Q4,0,5*Q(1,8),4*e8,200),
  ('B2',3*Q4,0,2*Q4,0,200),('B3',2*Q4,0,Q4,0,200),('B4',3*Q4,0,Q4,0,200),('BT',3*Q4,0,3*Q4,2**193,2)])]
JOBS+=[('k','C',4,'sc.c4',c4,(0,1,2),(0,1,2),(-8/3,31/6,1.,1.5),[('4',Q(1),4,Q(1),52*e8,200)]),('m','C',5,'sc.c5',c5,(0,1,2),(0,1,2),(-1.,11.,1.,3.),[('5',Q(1),4,Q(1),25*e8,200)])]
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
up=lambda x:((x>>190)+1)<<190
W_=lambda x:f'SL.word {w(float(x))}'
o=[]
for n_,kind,row_i,qn,cert,As,Ay,qs,R_ in JOBS:
    k={'F':185,'C':223}[kind]; nm='P'+kind; row=tab('T'+kind)[row_i]; co=row[:k]; sg,ta=Q(row[k+4]),Q(row[k+5])
    assert [float(x) for x in row[k:k+4]]==[float(x) for x in qs],(row[k:k+4],qs)
    pp=progpoly(); dev=subst(pp,As,Ay)+P2({(i,j):-Q(v,2**86) for i,r in enumerate(cert) for j,v in enumerate(r)})
    E90=int(pmagE(dev.d)*2**90)+2; print(n_,'deviation %.4f units'%(E90/2**37),'s = %g w0 %+g'%(sg,ta),'degrees',max(m[0] for m in pp.d),max(m[1] for m in pp.d))
    n1,m1=max(max(m[1] for m in pp.d),max(map(len,cert)))+2,max(m[0] for m in pp.d)+3
    sb=f'⟨{As[0]}, {As[1]}, {As[2]}, {Ay[0]}, {Ay[1]}, {Ay[2]}, 40, 24⟩'; tw=two6 if kind=='F' else two
    o.append(f'def {n_}co : List ℕ := [{", ".join(str(w(x)) for x in co)}]\n'); ix={}; ce={}; res={}
    for form in (True,False):
        R,e=kernel(nm,co,form); c0=e['c'][0]; a,b=tw(c0,e['u1']); c1,d=tw(a,e['w1']); v,l=tw(c1,e['t']); lo=l+(b+d+e['u2']+e['w2'])+e['c'][k-1]
        f='F' if form else 'N'; ih,il=R.cnt-1-v.s,R.cnt-1-lo.s; ix[f]=(ih,il)
        o.append(f'def {n_}os{f} : List SL.Stp := {leanS(R.ops)}\n')
        o.append(f'theorem {n_}os{f}_poly : polyTOK {n_}os{f} [syS, syY] {n_}co {ih} {il} {sb} 86 ({qn}) {E90} = true := by decide +kernel\n')
        for r_,M,fs,Y,ff,gg in R_:
            Mi,Yi=int(M*U),int(Y*U); r=run6(Abs(2**256,0),R.ops,[A(Mi,0,fs*2**200,0,200),A(Yi,0,ff,0,gg)]+[cst(w(x)) for x in co]); h_,l_=r[ih],r[il]
            e_=up(l_.e); hn=-(-(e_+E90*2**166)*10000//2**203); m_=up(l_.m+l_.e); mm=up(h_.m); kk=h_.l>>200<<200
            z=res.get(r_,(0,10**9,0,0)); res[r_]=(max(z[0],hn),min(z[1],kk*10000//U),max(z[2],-(-mm*10000//U)),max(z[3],-(-m_*2**49*10000//U)))
            print(' ',f,r_,'hi [%.4f,%.4f] rounding %.4f sum %.4f lo %.4f/2^49'%(h_.l/U,h_.m/U,l_.e/2**203,hn/1e4,m_*2**49/U))
            o.append(f'theorem {n_}os{f}_rnd{r_} : rndTOK ⟨2 ^ 256, 0⟩ {n_}os{f} [avY {Mi} {fs}, avG {Yi} {ff} {gg}] {n_}co {ih} {il} {mm} {kk} {m_} {e_} = true := by decide +kernel\n')
            ce[f,r_]=f'⟨{mm}, {kk}, {m_}, {e_}, {E90}, {n_}os{f}_rnd{r_}, {n_}os{f}_poly, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩'
    o.append(f'def {n_}prog : FProg := ⟨fun b => if b then {n_}osF else {n_}osN, {n_}co, fun b => if b then {ix["F"][0]} else {ix["N"][0]}, fun b => if b then {ix["F"][1]} else {ix["N"][1]}, {W_(sg)}, {W_(ta)}, '+', '.join(W_(x) for x in qs)+'⟩\n')
    for r_,M,fs,Y,ff,gg in R_:
        z=res[r_]; print('   ',r_,'h l u v',z)
        o.append(f'theorem {n_}cert{r_} (b : Bool) : SCert ({qn}) ({n_}prog.os b) {n_}prog.co ({n_}prog.i b) ({n_}prog.j b) {sb} {int(M*U)} {fs} {int(Y*U)} {ff} {gg} {z[0]} {z[1]} {z[2]} {z[3]} := by\n  cases b\n  · exact {ce["N",r_]}\n  · exact {ce["F",r_]}\n')
if out!='-': open(out,'w',encoding='utf-8',newline='\n').write('\n'.join(o))
if 'dev' in sys.argv or out=='-':
    n_,kind,row_i,qn,cert,As,Ay,qs,R_=JOBS[0]; k=185; row=tab('TF')[5]; co=row[:k]; nm='PF'; pp=progpoly(); dev=subst(pp,As,Ay)+P2({(i,j):-Q(v,2**86) for i,r in enumerate(cert) for j,v in enumerate(r)})
    big=sorted(((abs(float(v))*2**(i+j)*2**53,i,j) for (i,j),v in dev.d.items()),reverse=True)[:14]; print('t^i z^j terms, units:',[(round(a,3),i,j) for a,i,j in big])
    f=lambda t,z: float(sum(v*Q(t)**i*Q(z)**j for (i,j),v in dev.d.items()))*2**53
    for nm_,T,Z in (('A',(-2,0),(-2,2)),('B',(0,2),(-2,2)),('tiny x, B',(0,2),(-2,-2)),('B0',(0,2),(-2,-1.5)),('B1',(0,2),(-1.5,-1)),('B2',(0,2),(-1,0)),('B3',(0,2),(0,2))):
        print(nm_,'max |dev| %.4f'%max(abs(f(T[0]+(T[1]-T[0])*i/20,Z[0]+(Z[1]-Z[0])*j/20)) for i in range(21) for j in range(21)))
