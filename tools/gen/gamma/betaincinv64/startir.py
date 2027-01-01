"""Writes Mathri/Special/BetaincInv/F64/{StartData,StartIR}.lean: the start of the binary64 betainc_reg_inv as a program. Nothing is proved about it: the
step after it checks it. It is the binary32 inverse's program (Mathri/Special/BetaincInv/F32) with the exponents of binary64 (docs/betainc_reg_inv.md)."""
import math, sys,re,struct,ast,json; from pathlib import Path
H=Path(__file__).resolve().parent; R0=H.parents[3]; OUT=R0/'Mathri/Special/BetaincInv/F64'; F32=R0/'Mathri/Special/BetaincInv/F32'
W=lambda x: struct.unpack('<Q',struct.pack('<d',float(x)))[0]
W32=lambda x: struct.unpack('<I',struct.pack('<f',float(x)))[0]
# ---- a small language: expressions of Python syntax on named variables, tuples by unpacking
FN={}   # name -> (Lean text, result types)
class P:
    def __init__(s,name,params,src): s.name,s.params=name,params; s.ctx=[]; s.ty=dict(params); s.L=[]; s.run(src)
    def var(s,n):
        if n in s.ctx: k=s.ctx.index(n); return '.succ ('*k+'.zero'+')'*k
        k=len(s.ctx); assert n in s.ty,n; return '.succ ('*k+'v_'+n+')'*k
    def run(s,src):
        for ln in src.strip().split('\n'):
            ln=ln.strip()
            if not ln: continue
            if ln[0]=='#': s.L.append(f'  .note (.rem "{ln[1:].strip()}") <|'); continue
            if ln.startswith('ret '): s.res,s.rt=s.ex(ast.parse(ln[4:],mode='eval').body); return
            l,r=ln.split('=',1); e,t=s.ex(ast.parse(r.strip(),mode='eval').body); l=l.strip()
            if l[0]=='(':
                ns=[x.strip() for x in l[1:-1].split(',')]; assert len(t)==len(ns),ln
                s.L.append('  .unpack (ts := [%s]) (names := [%s]) (%s) <|'%(', '.join('.'+x for x in t),', '.join(f'"{x}"' for x in ns),e))
                for n,x in zip(ns,t): s.ctx.insert(0,n); s.ty[n]=x
            else: s.L.append(f'  .let_ "{l}" ({e}) <|'); s.ctx.insert(0,l); s.ty[l]=t
    def ex(s,e):
        D='f64'
        if isinstance(e,ast.Name): return f'(.var ({s.var(e.id)}))',s.ty[e.id]
        if isinstance(e,ast.Constant): return f'(.f64 {hex(W(e.value))})',D
        if isinstance(e,ast.UnaryOp):
            if isinstance(e.op,ast.Not): a,t=s.ex(e.operand); assert t=='bool'; return f'(.ite {a} (.bconst false) (.bconst true))','bool'
            if isinstance(e.operand,ast.Constant): return f'(.f64 {hex(W(-e.operand.value))})',D
            a,t=s.ex(e.operand); return f'(.neg64 {a})',D
        if isinstance(e,ast.BinOp):
            if isinstance(e.op,ast.Pow): return f'(.f64 {hex(W(ast.literal_eval(e.left)**ast.literal_eval(e.right)))})',D
            (a,t),(b,u)=s.ex(e.left),s.ex(e.right); assert t==u==D,ast.dump(e)
            return f"(.{ {ast.Mult:'mul64',ast.Add:'add64',ast.Sub:'sub64',ast.Div:'div64'}[type(e.op)]} {a} {b})",D
        if isinstance(e,ast.Compare):
            (a,t),(b,u)=s.ex(e.left),s.ex(e.comparators[0]); assert t==u==D
            return (f'(.lt64 {a} {b})' if isinstance(e.ops[0],ast.Lt) else f'(.lt64 {b} {a})'),'bool'
        if isinstance(e,ast.BoolOp):
            xs=[s.ex(x) for x in e.values]; assert all(t=='bool' for _,t in xs); o='and' if isinstance(e.op,ast.And) else 'or'; r=f'(bwI {xs[0][0]})'
            for x,_ in xs[1:]: r=f'(.{o} {r} (bwI {x}))'
            return f'(.eq {r} (.word 1#32))','bool'
        if isinstance(e,ast.IfExp):
            (c,t),(a,u),(b,v)=s.ex(e.test),s.ex(e.body),s.ex(e.orelse); assert t=='bool' and u==v,(t,u,v); return f'(.ite {c} {a} {b})',u
        if isinstance(e,ast.Tuple):
            xs=[s.ex(x) for x in e.elts]; r='.tnil'
            for x,_ in reversed(xs): r=f'(.tcons {x} {r})'
            return r,tuple(t for _,t in xs)
        f=e.func.id; xs=[s.ex(x) for x in e.args]; A=[x for x,_ in xs]
        if f=='abs_': return f'(absI {A[0]})',D
        if f=='sqrt': return f'(.sqrt64 {A[0]})',D
        if f=='xor': return f'(.eq (.xor (bwI {A[0]}) (bwI {A[1]})) (.word 1#32))','bool'
        if f in('true','false'): return f'(.bconst {f})','bool'
        t,r=FN[f]
        if '{' in t: return '('+t.format(*A)+')',r
        return '('+t+' '+' '.join(s.var(x.id) if 0 else '('+s.var(x.id)+')' for x in e.args)+')',r
    def tl(s): return '(.tup [%s])'%', '.join('.'+x for x in s.rt) if isinstance(s.rt,tuple) else '.'+s.rt
    def lean(s):
        s.uf=re.search(r'[ (]n f\b','\n'.join(s.L)+s.res) is not None; F=' (f : Bool)' if s.uf else ''
        bi=' '.join(f'(v_{n} : Var Γ .{t})' for n,t in s.params)
        return f'def {s.name}I (n : Nms){F} {{Γ : List Ty}} {bi} : Exp Γ {s.tl()} :=\n'+'\n'.join(s.L)+f'\n  {s.res}\n'
out=[]
def wrap(t,w=150):
    r=[]
    for l in t.split('\n'):
        ind='    ' if l.startswith(' ') else '  '
        while len(l)>w:
            k=l.rfind(' ',len(ind)+2,w)
            if k<0: break
            if '"' in l and l.count('"',0,k)%2: 
                k=l.find('"',k)+1
                if k>=len(l)-1: break
            r.append(l[:k].rstrip()); l=ind+l[k:].lstrip()
        r.append(l)
    return '\n'.join(r)
def part(name,params,doc,src,call=None):
    ps=[(x,'f64') if isinstance(x,str) else x for x in params]; p=P(name,ps,src); out.append(f'/-- {doc} -/\n'+wrap(p.lean())); f=' f' if p.uf else ''; F=' (f : Bool)' if p.uf else ''
    FN[name]=(f'{name}I n{f}',p.rt)
    if call: # a function of the C: a body of its own and the call
        n=len(ps); tys=', '.join('.'+t for _,t in ps)
        out.append(f'@[inherit_doc {name}I]\ndef {name}B (n : Nms){F} : Exp [{", ".join("."+t for _,t in reversed(ps))}] {p.tl()} :=\n  {name}I n{f} '+' '.join('('+'.succ ('*(n-1-i)+'.zero'+')'*(n-1-i)+')' for i in range(n))+'\n')
        ar='.tnil'
        for nm,_ in reversed(ps): ar=f'(.tcons e_{nm} {ar})'
        out.append(wrap(f'@[inherit_doc {name}I]\ndef {name}C (n : Nms){F} {{Γ : List Ty}} '+' '.join(f'(e_{x} : Exp Γ .{t})' for x,t in ps)+f' : Exp Γ {p.tl()} :=\n  .call (ps := [{tys}]) (params := [{", ".join(chr(34)+x+chr(34) for x,_ in ps)}]) ("betaincinv_" ++ "{call}"'+(' ++ n.t' if p.uf else '')+f') .dontCare ({name}B n{f}) {ar}\n'))
        FN[name]=(f'{name}C n{f} '+' '.join('{%d}'%i for i in range(n)),p.rt)
# ---- what is as in binary32
for k,(t,r) in dict(slg=('slgC n {0}','f64'),exp=('exC n {0}','f64'),k1=('k1C n {0} {1} {2}','f64'),kc=('kC n {0} {1} {2} {3}','f64'),tail=('xsC n {0} {1} {2} {3} {4} {5}',('f64','f64')),
  side=('sideC n {0} {1} {2} {3} {4} {5}','bool'),small=('smC n f {0} {1} {2} {3} {4}',('f64','f64')),shift=('call3 n.b.lam ["a", "b", "x"] lamBody {0} {1} {2} .hot','f64'),
  uni=('un64C n f {0} {1} {2} {3} {4}',('f64','f64')),far=('far64C n f {0} {1} {2} {3} {4} {5} {6}',('f64','f64')),mean=('ds64C n {0} {1} {2} {3} {4}',('f64','f64'))).items(): FN[k]=(t,r)
def grab(fn,name):
    s=(F32/fn).read_text('utf8'); i=s.index(f'\ndef {name} ')+1; j=re.compile(r'\n(\n|/--|def )').search(s,i).start(); return s[i:j]+'\n'
def sub(s,*rs):
    for a,b in rs: assert s.count(a)>=1,a; s=s.replace(a,b)
    return s
nm=('n.p ++','"betaincinv_" ++')
out.append('/-- The uniform form: `unB` with a larger exponent. -/\n'+sub(grab('IrF.lean','unB'),('def unB','def un64B'),('.f64 w110',f'.f64 {hex(W(1024))}')))
out.append(sub(grab('IrF.lean','unC'),('def unC','def un64C'),('unB n f','un64B n f'),nm))
out.append('/-- The fraction: `farB` with a larger exponent. -/\n'+sub(grab('IrF.lean','farB'),('def farB','def far64B'),('.f64 w124',f'.f64 {hex(W(-1088))}'),('+124','+1088')))
out.append(sub(grab('IrF.lean','farC'),('def farC','def far64C'),('farB n\n    f','far64B n f'),nm))
ds=grab('IrT.lean','dsB')
ds=sub(ds,('def dsB','def ds64B'),(': Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=',': Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :='),('tbI','tb64'),('(slgC n (v# 2))','(.sub64 (slgC n (.mul64 (v# 2) (.f64 %s))) (.f64 %s))'%(hex(W(2.0**64)),hex(W(64*math.log(2))))),
 ('(.word 83#32) (.word 0#32)',f'(.word 83#32) (.ite (.eq (.and (bwI (.lt64 (.f64 {hex(W(14))}) (v# 2))) (bwI (.lt64 (.f64 {hex(W(4))}) (.mul64 (v# 2) (.sqrt64 (v# 1)))))) (.word 1#32)) (.word 166#32) (.word 0#32))'),
 ('  .mul64 (.div64 (.mul64 (v# 17) (v# 16)) (.add64 (v# 19) (.mul64 (v# 17) (v# 0)))) (v# 0)','  .tcons (.mul64 (.div64 (.mul64 (v# 17) (v# 16)) (.add64 (v# 19) (.mul64 (v# 17) (v# 0)))) (v# 0)) (.tcons (v# 1) .tnil)'))
out.append('/-- The start near the mean: `dsB` with a third row for far tails; the variable `o` too. -/\n'+ds)
out.append(sub(grab('IrT.lean','dsC'),('def dsC','def ds64C'),('(dsB n)','(ds64B n)'),(': Exp Γ .f64 :=',': Exp Γ (.tup [.f64, .f64]) :='),nm))
# ---- the kernel
part('dpS',['k','l','a','b'],'One step of `dpX`.','''
l1 = l if l < -1e-300 else -1e-300
y = exp(l1 if -690.0 < l1 else -690.0)
x = -l1*(1.0 + l1*0.5) if -2.0**-12 < l1 else 1.0 - y
w = y/x
h = 1.0 + (a - 1.0)*w/(b + 1.0)*(1.0 + (a - 2.0)*w/(b + 2.0)*(1.0 + (a - 3.0)*w/(b + 3.0)))
ret (k - (a - 1.0)*slg(x) - slg(h))/b
'''.replace('-2.0**-12',repr(-2.0**-12)),'start_deep_step')
part('dpX',['a','b','q'],'A tiny `q` and `a < 8`: `log y = (log(q b B) - (a-1) log x - log h)/b`, three times from `x = 1`.',f'''
# A tiny q, a < 8: log(y) = (log(q b B(a, b)) - (a-1) log(x) - log(h))/b, three times from x = 1.
k = slg(q*{2.0**64}) - 44.3614195558365 + (a*k1(a, b, 1.0) + slg(b) - slg(a))
l0 = k/b
l1 = dpS(k, l0, a, b)
l2 = dpS(k, l1, a, b)
l3 = dpS(k, l2, a, b)
l = l3 if l3 < -1e-300 else -1e-300
y = exp(l if -690.0 < l else -690.0)
ret (-l*(1.0 + l*0.5) if {-2.0**-12} < l else 1.0 - y, y)
''','start_deep')
B7=('bool','f64','f64','f64','f64','f64','bool')
part('kM',['a','b','p','q','r'],'The start near the mean.','''
# a >= 2 and b >= 8, the upper tail or for a >= 8 the smaller one: x = (a + d)/(a+b); far from the mean x/(1-x) from the exponent itself.
(d0, o) = mean(a, b, p, q, r)
ad = 0.0 if abs_(d0) < 2.0**-60 else abs_(d0)
up = q < p
d = ad if up else -ad
s = (2.0*(a*b) + d*(b - a))/r
nr = 3.0*ad < s
nR = b if up else a
dR = a if up else b
R = nR/dR*exp(-o)
R1 = 1.0 + R
big = 1.0/R1
sm = R/R1
x = (a + d)/r if nr else (big if up else sm)
y = (b - d)/r if nr else (sm if up else big)
un = not a < 8.0 and 3.0000114440917969*ad < s and ad < b
ret (un, x, y, d, s, 0.0, false())
'''.replace('3.0000114440917969',repr(float.fromhex('0x1.800008p1'))))
part('kT',['a','b','p','q','r',('dp','bool')],'The start in the tails.',f'''
# Else from the logarithm of p or q, of the variable of a or with uk of b.
uk = a < 2.0 and b < 2.0 and q*b*(1.0 + b*(0.15 + 0.3*b)) < p*a*(1.0 + a*(0.15 + 0.3*a)) or not a < 2.0 and q < 0.42
a1 = b if uk else a
b1 = a if uk else b
v = q if uk else p
w = p if uk else q
tv = v < {2.0**-1000}
vs = v*{2.0**64} if tv else v
ks = kc(a1, b1, vs, w) if a1 < 2.0 else k1(a1, b1, vs)
k0 = ks - 44.3614195558365/a1 if tv else ks
(x, y) = dpX(a, b, q) if dp else tail(a, b, q, r, k0, uk)
ret (false(), x, y, 0.0, 0.0, k0, uk)
''')
B5=('f64',)*5
part('kU',['a','b','p','q','x','y','dd','s'],'The uniform form at the start.',f'''
# The uniform form at the start itself.
rt = not dd < 0.0
v = q if rt else p
tv = v < {2.0**-1000}
(u0, g) = uni(a, b, dd, s, v*{2.0**64} if tv else v)
u = u0 - 44.3614195558365/g if tv else u0
ret (rt, y if rt else x, x if rt else y, -dd if rt else dd, u, g)
''')
part('kZ',['a','b','p','q','r','x','y','k0',('uk','bool')],'The small form or the fraction at the start.',f'''
# The smaller one z of x and y, and the small form or the fraction there.
big = 0.5 < x
z0 = y if big else x
z = z0 if {2.0**-1060} < z0 else {2.0**-1060}
y1 = 1.0 - z
a1 = b if big else a
b1 = a if big else b
d1 = shift(a1, b1, z)
up = side(a1, b1, z, y1, r, d1)
rt = xor(big, up)
a2 = b if rt else a
b2 = a if rt else b
v = q if rt else p
w = p if rt else q
zx = y1 if up else z
wx = z if up else y1
d2 = -d1 if up else d1
tv = v < {2.0**-1000}
(u0, g) = small(a2, b2, zx, wx, (kc(a2, b2, v*{2.0**64}, w) - 44.3614195558365/a2 if tv else kc(a2, b2, v, w)) if xor(rt, uk) else k0) if a2 < 2.0 else far(a2, b2, zx, wx, d2, r, v*{2.0**64} if tv else v)
u = u0 - 44.3614195558365/g if tv and not a2 < 2.0 else u0
ret (rt, zx, wx, d2, u, g)
''')
part('k64',['a0','b0','p0','q0'],'The start: `x` and `1 - x`, both with all their bits when small; anything if it fails.','''
# x and 1 - x with I_x(a, b) = p = 1 - q, nearly: the kernel of the binary32 inverse with a step of order 5, with nothing rounded.
sw = b0 < a0
a = b0 if sw else a0
b = a0 if sw else b0
p = q0 if sw else p0
q = p0 if sw else q0
r = a + b
dp = q < 2.0**-140 and a < 8.0
mn = not dp and not a < 2.0 and not b < 8.0 and q < (0.42 if a < 8.0 else 2.0)
(un, x, y, dd, s, k0, uk) = kM(a, b, p, q, r) if mn else kT(a, b, p, q, r, dp)
(rt, z, w, d, u, g) = kU(a, b, p, q, x, y, dd, s) if un else kZ(a, b, p, q, r, x, y, k0, uk)
# The step in log(x/(1-x)) from u, by the derivatives of log(I): g, h and with m = (a+b) z w polynomials in them.
h = -d - g
m = r*z*w
sg = w - z
gh = g*h
h2 = h*h
g2 = g*g
r3 = h2 - m - gh
h1 = -m - gh
r4 = 2.0*h*h1 - m*sg - g*(h2 + h1) + h*r3
r5 = -g2*g*h + 11.0*g2*h2 - g2*m + (g*m*(13.0*h + sg) - 11.0*g*h2*h) + (h2*h2 - 6.0*h2*m) + (m*(3.0*m + 0.5) - m*sg*(4.0*h + 1.5*sg))
a2 = h*0.5
a3 = r3*(1.0/6)
d1 = u + u*u*(-a2 + (2.0*(a2*a2) - a3)*u)
e2 = d1*d1
f = d1 - u + e2*(a2 + a3*d1 + e2*(r4*(1.0/24) + r5*(1.0/120)*d1))
xw = d1*(h + a3*3.0*d1)
dl = d1 - f*(1.0 - xw + xw*xw)
e1 = dl*dl
ez = dl + e1*(0.5 + dl*(1.0/6) + e1*(1.0/24 + dl*(1.0/120)))
em = 0.0 if (z if z < w else w) < 9.556619453472961e-299 else ez
c = z*(1.0 + em)
q1 = 1.0 + z*em
zn = c/q1
wn = w/q1
so = xor(rt, sw)
ret (wn if so else zn, zn if so else wn)
'''.replace('(1.0/6)',repr(1/6)).replace('(1.0/24)',repr(1/24)).replace('(1.0/120)',repr(1/120)).replace('1.0/24',repr(1/24)),'start')
# ---- the files
from collections import defaultdict
fit=json.load(open(H/'fit_V3.json')); em=fit['em']; na=len(fit['A']); dA=defaultdict(float)
for q,c in zip(fit['A'],fit['c']): dA[(q[0]+q[1],q[2],q[3])]+=c*(em if q[0] else 1)
dB={(q[1],q[2]):c for q,c in zip(fit['B'],fit['c'][na:])}
V3=[dA[k] for k in sorted(dA)]+[dB[k] for k in sorted(dB)]+[1/em]; assert len(V3)==83
txt=(F32/'Data.lean').read_text('utf8'); i=txt.index('def tab'); ws=[int(x,16) for x in re.findall(r'0x([0-9a-fA-F]+)#32',txt[i:])][:166]; assert len(ws)==166,len(ws)
T=ws+[W32(x) for x in V3]; T+=[0]*(256-len(T))
LIC='/-\nGenerated by tools/gen/gamma/betaincinv64/startir.py. Do not edit.\n\n'
(OUT/'StartData.lean').write_text(LIC+'''The table of the binary64 inverse's start near the mean: 3 rows of 83 binary32 words, two of them the binary32 inverse's.
-/
module

public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

def tab64 : List (BitVec 32) := [
'''+',\n'.join('  '+', '.join(f'0x{w:08x}#32' for w in T[i:i+10]) for i in range(0,256,10))+''']

end Mathri.Special.BetaincInv.F64
''','utf8',newline='\n')
(OUT/'StartIR.lean').write_text(LIC+'''The start of the binary64 `betainc_reg_inv` and `betaincc_reg_inv` (docs/betainc_reg_inv.md): the kernel of the binary32 inverse with the exponents of
binary64 and nothing rounded. No theorem is about it: the program after it checks what it gives.
-/
module

public import Mathri.Special.BetaincInv.F32.Prog
public import Mathri.Special.BetaincInv.F64.StartData

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Special.BetaincReg.F32 Mathri.Special.BetaincInv.F32

def tb64 {Γ : List Ty} (r : Var Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ext (.ofBits (.table "betaincinv_start64" tab64 (.iadd (.var r) (.word (BitVec.ofNat 32 k)))))

'''+'\n'.join(out)+'''
end Mathri.Special.BetaincInv.F64
''','utf8',newline='\n')
