"""Writes Mathri/Special/BetaincInv/F64/{IrA,IrB,IrC}.lean: the binary64 betainc_reg_inv and betaincc_reg_inv as MathriIR programs with their values, from
the language of tools/gen/gamma/gammaincinv64/genir.py. The start is that of startir.py."""
import sys,re,struct,ast; from pathlib import Path
H=Path(__file__).resolve().parent; R0=H.parents[3]; sys.path.insert(0,str(R0/'tools/gen/gamma/gammaincinv64')); OUT=R0/'Mathri/Special/BetaincInv/F64'
import genir; from genir import *
W=lambda x: struct.unpack('<Q',struct.pack('<d',float(x)))[0]
F2=(F64,F64); F3=(F64,F64,U64); FK=(F64,F64,U64,B); F4=(F64,)*4
# ---- calls of expressions: name -> (program, value, types)
P2='({0}, {1})'; Q2='({2}, {3})'
C=dict(
 add=('pAd2C {0} {1} {2} {3}',f'tP (pAd2 {P2} {Q2})',F2), mul=('pMulC f {0} {1} {2} {3}',f'tP (pMul f {P2} {Q2})',F2), dv=('pDivNC f {0} {1} {2} {3}',f'tP (pDivN f {P2} {Q2})',F2),
 mulD=('pMulDC f {0} {1} {2}',f'tP (pMulD f {P2} {{2}})',F2), two=('t2sC {0} {1}','tP (t2s {0} {1})',F2),
 lgs=('lsC f {0} {1} {2}','tP (m300 {0} (lg2 f ({1}, {2})))',F2), lg1m=('lg1mC f {0} {1}',f'tP (lg1m f {P2})',F2),
 lnL=('lnFC f {0} {1}','tP (lnF f {0} {1})',F2), x2=('x2C f {0} {1}',f'((xp2 f {P2}).1, (xp2 f {P2}).2.1, (xp2 f {P2}).2.2, ())',F3), scd=('scDIR {0} {1}','scD {0} {1}',F64),
 near=('nearC f {0} {1} {2} {3} {4} {5} {6}','nearT f {0} {1} {2} {3} {4} {5} {6}',FK), both=('bothC f {0} {1} {2} {3} {4}','bothT f {0} {1} {2} {3} {4}',FK),
 start=('startC f {0} {1} {2} {3}','startT f {0} {1} {2} {3}',F2),
 lg=('call2n "betaincf_log_2" ["h", "l"] (lgBody fnm) {0} {1}','lgF {0} {1}',F64), rg=('call1 "betaincf_rgamma" rgBody {0}','rgF {0}',F64), hS=('call1 "betaincf_stirling" hBody {0} .hot','hF {0}',F64),
 eS=('call2n "betaincf_exponent" ["a", "d"] eBody {0} {1}','eSF {0} {1}',F64))
LEMC=[('pAd2C ','pAd2C_eval'),('pMulC ','pMulC_eval'),('pDivNC ','pDivNC_eval'),('pMulDC ','pMulDC_eval'),('t2sC ','t2sC_eval'),('lsC ','lsC_eval'),('lg1mC ','lg1mC_eval'),('lnFC ','lnFC_eval'),('x2C ','x2C_eval'),('scDIR ','scDIR_eval'),
 ('nearC ','nearC_eval'),('bothC ','bothC_eval'),('startC ','startC_eval'),('(lgBody ','lg_eval'),('rgBody','rg_eval'),('hBody','h_eval'),('eBody','e_eval')]
genir.LEM+=LEMC
_ex=Part.ex
def ex(s,e):
    if isinstance(e,ast.Constant): return T(f'(.f64 {hex(W(e.value))})',f'(d64 {hex(W(e.value))})',F64)
    if isinstance(e,ast.UnaryOp) and isinstance(e.operand,ast.Constant): e=ast.Constant(-e.operand.value); return ex(s,e)
    if isinstance(e,ast.UnaryOp) and isinstance(e.op,ast.Not): a=s.ex(e.operand); return T(f'(.ite {a.ir} (.bconst false) (.bconst true))',f'(if {a.val} = true then false else true)',B)
    if isinstance(e,ast.BinOp) and isinstance(e.op,ast.Pow): return ex(s,ast.Constant(ast.literal_eval(e.left)**ast.literal_eval(e.right)))
    if isinstance(e,ast.Compare):
        a,b=s.ex(e.left),s.ex(e.comparators[0]); a,b=(a,b) if isinstance(e.ops[0],ast.Lt) else (b,a); assert a.ty==b.ty==F64
        return T(f'(.lt64 {a.ir} {b.ir})',f'(decide ({a.val} < {b.val}))',B)
    if isinstance(e,ast.IfExp):
        c,a,b=s.ex(e.test),s.ex(e.body),s.ex(e.orelse); assert c.ty==B and a.ty==b.ty,(c.ty,a.ty,b.ty); return T(f'(.ite {c.ir} {a.ir} {b.ir})',f'(if {c.val} = true then {a.val} else {b.val})',a.ty)
    if isinstance(e,ast.BoolOp):
        xs=[s.ex(x) for x in e.values]; r=xs[-1]
        for x in reversed(xs[:-1]): # and: ite x r false; or: ite x true r
            r=T(f'(.ite {x.ir} {r.ir} (.bconst false))',f'(if {x.val} = true then {r.val} else false)',B) if isinstance(e.op,ast.And) else T(f'(.ite {x.ir} (.bconst true) {r.ir})',f'(if {x.val} = true then true else {r.val})',B)
        return r
    if isinstance(e,ast.Call):
        f=e.func.id
        if f in C:
            i,v,t=C[f]; xs=[s.ex(x) for x in e.args]; return T('('+i.format(*[x.ir for x in xs])+')','('+v.format(*[x.val for x in xs])+')',t)
        if f=='abs_': a=s.ex(e.args[0]); return T(f'(.ofBits64 (.and (.bits64 {a.ir}) (.word 0x7fffffffffffffff#64)))',f'(absD {a.val})',F64)
        if f=='mE': xs=[s.ex(x) for x in e.args]; return T('(mulEIR f '+' '.join(x.ir for x in xs)+')','(mulE f '+' '.join(x.val for x in xs)+')',F64)
        if f=='u64': w=ast.literal_eval(e.args[0]); return T(f'(.word {hex(w)}#64)',f'({hex(w)}#64)',U64)
        if f=='neg': a=s.ex(e.args[0]); return T(f'(.neg64 {a.ir})',f'(-{a.val})',F64)
        if f in PARTS: # an own part, on variables; as a function if it has one
            c,ty=PARTS[f]; xs=[s.name_(x.id) for x in e.args]; sfx='C' if c else 'IR'
            return T(f'({f}{sfx} f '+' '.join(x.var for x in xs)+')',f'({f}T f '+' '.join(x.val for x in xs)+')',ty)
    return _ex(s,e)
Part.ex=ex
def mktac(t):
    L=[l for k,l in genir.LEM if '('+k in t.ir or (k.startswith('(') and k in t.ir) or (k in('rgBody','hBody','eBody') and k in t.ir)]
    if not L: return 'by rfl'
    L=['tP','Exp.evalP','Env.get','d64']+L
    return f'by simp only [{", ".join(L)}]'+('; rfl' if '.ofBits64 (.and' in t.ir or '.and ' in t.ir else '')
genir.mktac=mktac
PARTS={}; SRC={}; EXTRA={}
def run(s,src):
    s.ctx=[]; s.ty=dict(s.params); s.lines=[]; s.vlines=[]; s.prf=[]
    for ln in src.strip().split('\n'):
        ln=ln.strip()
        if not ln: continue
        if ln[0]=='#': s.lines.append(f'  .note (.rem "{ln[1:].strip()}") <|'); continue
        if ln.startswith('ret '): s.res=s.ex(ast.parse(ln[4:],mode='eval').body); break
        l,r=ln.split('=',1); t=s.ex(ast.parse(r.strip(),mode='eval').body); l=l.strip()
        if l[0]=='(':
            ns=[x.strip() for x in l[1:-1].split(',')]; assert isinstance(t.ty,tuple) and len(t.ty)==len(ns),(ln,t.ty)
            k={F2:('unp2','unpF'),F3:('unpK','unpKF'),F4:('unp4','unpF4'),FK:('unpR','unpRF'),(F64,B):('unpB','unpBF')}[t.ty]
            s.lines.append(f'  {k[0]} [{", ".join(chr(34)+x+chr(34) for x in ns)}] {t.ir} <|')
            for x,a,ty in zip(ns,['.1','.2.1','.2.2.1','.2.2.2.1'],t.ty): s.vlines.append(f'  bnd {t.val}{a} fun {x} =>'); s.ctx.insert(0,x); s.ty[x]=ty
            s.prf.append((k[1],t,ns))
        else: s.lines.append(f'  .let_ "{l}" {t.ir} <|'); s.vlines.append(f'  bnd {t.val} fun {l} =>'); s.ctx.insert(0,l); s.ty[l]=t.ty; s.prf.append(('letF',t,[l]))
    return s
Part.run=run
def ps(s,dt='f64'):
    r=[]
    for x in s.split():
        n,_,t=x.partition(':'); r.append((n,t or dt))
    return r
def part(name,params,doc,src,call=None,hint='dontCare'):
    pr=ps(params); p=Part(name,pr,doc,'(f : Bool)').run(src); t=p.lean().replace(f'\ndef {name}T ',f'\nnoncomputable def {name}T '); ty=p.res.ty; tl='(.tup ['+', '.join('.'+x for x in ty)+'])' if isinstance(ty,tuple) else '.'+ty
    if call:
        n=len(pr); vs=' '.join('('+'.succ ('*(n-1-i)+'.zero'+')'*(n-1-i)+')' if i<n-1 else '.zero' for i in range(n)); ar='.tnil'
        for x,_ in reversed(pr): ar=f'(.tcons (.var {x}) {ar})'
        bi=' '.join(f'({x} : Var Γ .{q})' for x,q in pr); ns=' '.join(x for x,_ in pr)
        t+=f'''
/-- `{name}T` as a function of its own. -/
def {name}C (f : Bool) {bi} : Exp Γ {tl} :=
  .call (ps := [{', '.join('.'+q for _,q in pr)}]) (params := [{', '.join(chr(34)+x+chr(34) for x,_ in pr)}])
    (if f then "betaincinv64_{call}" else "betaincinv64_{call}_nofma") .{hint} ({name}IR f {vs}) {ar}

theorem {name}C_eval (f : Bool) {bi} (ρ : Env Γ) : ({name}C f {ns}).evalP rwPool ρ = {name}T f {' '.join(f'(ρ.get {x})' for x,_ in pr)} := by
  unfold {name}C
  exact callV fun ρ' => {name}IR_eval f {' '.join('_' for _ in pr)} ρ'
'''
    SRC[name]=t; PARTS[name]=(bool(call),ty); genir.LEM.append((f'{name}C ',f'{name}C_eval') if call else (f'{name}IR ',f'{name}IR_eval'))
VW='vh vl wh wl'
# ---- the density
part('dens','a b x','The front `x^a (1-x)^b/B(a, b)` as `g·e^E`, by the parts of the binary32 `betainc_reg`.',f'''
# x^a (1-x)^b/B(a, b) = g e^E, to about 2^-32, by the parts of betainc_regf.
r = a + b
(y, yl) = two(1.0, neg(x))
# d = (a+b) x - a = b x - a (1-x)
p1 = b*x
p2 = a*y
np = -p2
(d0, d1) = two(p1, np)
d = d0 + (d1 + ((mE(b, x, p1) - mE(a, y, p2)) - a*yl))
ca = not a < 8.0
cb = not b < 8.0
big = ca or cb or 8.0 < r
ia = 1.0/a
ib = 1.0/b
ir = 1.0/r
q1 = d*ia
nd = -d
q2 = nd*ib
s = 2.0*a*(b*ir) + d*((b - a)*ir)
mid = ca and cb and 3.0625*abs_(d) < s
g1 = ca and not q1 < -0.5
f1 = 1.0 + q1
f2 = 1.0 + q2
r1 = r if big else 1.0
ea = a if ca else 1.0
lh1 = f1 if g1 else x*r1/ea
ll1 = q1 - (f1 - 1.0) if g1 else 0.0
lh2 = f2 if cb else y*r1
ll2 = q2 - (f2 - 1.0) if cb else 0.0
E = neg(eS(a, d) + eS(b, nd)) if mid else a*lg(lh1, ll1) + b*lg(lh2, ll2) + ((0.0 if ca else -a) + (0.0 if cb else -b) if big else 0.0)
Ga = hS(ia) if ca else rg(a)*a
Gb = hS(ib) if cb else rg(b)*b
Gr = hS(ir) if big else rg(r)*r
ra = a*0.15915494309189535 if ca else 1.0
rb = b*0.15915494309189535 if cb else 1.0
rr = ir*6.283185307179586 if big else 1.0
ret (sqrt(ra*rb*rr)*(Ga*Gb/Gr), E)
''','density')
# ---- the logarithmic form
part('prod7','a b','`P - 1 = N/D` for `P = ∏_{1 ≤ i ≤ 7} (1 + a/(b+i))`.','''
# P - 1 = N/D for P = (1 + a/(b+1)) ... (1 + a/(b+7)): the factors i and 8 - i together, with s = b (b+8) and u = a (2b+a+8).
(c0, c1) = two(b, 8.0)
(s0, s1) = mulD(c0, c1, b)
(e0, e1) = two(a, b)
(m0, m1) = add(c0, c1, e0, e1)
(u0, u1) = mulD(m0, m1, a)
(d0, d1) = add(s0, s1, 7.0, 0.0)
(x0, x1) = add(s0, s1, 12.0, 0.0)
(p0, p1) = mul(u0, u1, x0, x1)
(q0, q1) = add(u0, u1, d0, d1)
(q2, q3) = mul(q0, q1, u0, u1)
(n0, n1) = add(p0, p1, q2, q3)
(D0, D1) = mul(d0, d1, x0, x1)
(z0, z1) = add(s0, s1, 15.0, 0.0)
(p2, p3) = mul(n0, n1, z0, z1)
(q4, q5) = add(n0, n1, D0, D1)
(q6, q7) = mul(q4, q5, u0, u1)
(n2, n3) = add(p2, p3, q6, q7)
(D2, D3) = mul(D0, D1, z0, z1)
(y0, y1) = two(b, 4.0)
(p4, p5) = mul(n2, n3, y0, y1)
(q8, q9) = add(n2, n3, D2, D3)
(r0, r1) = mulD(q8, q9, a)
(n4, n5) = add(p4, p5, r0, r1)
(D4, D5) = mul(D2, D3, y0, y1)
ret (n4, n5, D4, D5)
''','product')
part('diff','a b '+VW,'`a v - b w` for pairs `v`, `w`, one of which is a number.','''
# a v - b w, where they nearly cancel too: v or w is a number, the other one's low part exact.
p = a*vh
q = b*wh
e = mE(a, vh, p)
g = mE(b, wh, q)
r1 = a*vl
r2 = b*wl
r = r1 - r2
rr = mE(a, vl, r1) - mE(b, wl, r2)
nq = -q
ng = -g
(s0, s1) = two(p, nq)
(t0, t1) = two(e, ng)
(u0, u1) = two(t0, r)
(z0, z1) = two(s0, u0)
(y0, y1) = two(z1, s1 + ((t1 + u1) + rr))
(g0, g1) = two(z0, y0)
(n0, n1) = two(g0, g1 + y1)
ret (n0, n1)
''')
part('lgn','hh hl oh ol n:bool','`log2(1 + h)` for a small `h`, `o = 1 + h`.','''
(q0, q1) = dv(hh, hl, oh, ol)
nh = -hh
nl = -hl
(l0, l1) = lg1m(nh if n else q0, nl if n else q1)
ret (l0 if n else -l0, l1 if n else -l1)
''')
part('lgp','hh hl tb:bool Th Tl','`log2(1 + h)`, or for `h ≤ -1/2` that of `T` (scaled by `2^300` for `tb`).',f'''
# log2(1 + h); for h <= -1/2 it is log2(T), T by 2^300 too large if tb.
n = hh < 0.0
(o0, o1) = add(1.0, 0.0, hh, hl)
far = not -0.5 < hh
ret lgn(hh, hl, o0, o1, n) if abs_(hh) < {2.0**-21} else lgs(far and tb, Th if far else o0, Tl if far else o1)
''','log1p')
part('vP','a b sh sl '+VW,'`v P - 1` and `v P 2^s` for `b < 8`, `P = ∏_{i < 8} (1 + a/(b+i))`; `s = (sh, sl)` is `v 2^s`.','''
# h = v P - 1 and T = v P for P = (1 + a/b)(1 + a/(b+1)) ... (1 + a/(b+7)): v (1 + a/b) - 1 = (a v - b w)/b.
(n0, n1) = diff(a, b, vh, vl, wh, wl)
(e0, e1) = dv(n0, n1, b, 0.0)
(N0, N1, D0, D1) = prod7(a, b)
(P0, P1) = dv(N0, N1, D0, D1)
(o0, o1) = add(1.0, 0.0, e0, e1)
(m0, m1) = mul(P0, P1, o0, o1)
(h0, h1) = add(e0, e1, m0, m1)
(r0, r1) = two(a, b)
(t0, t1) = mul(sh, sl, r0, r1)
(u0, u1) = dv(t0, t1, b, 0.0)
(q0, q1) = add(1.0, 0.0, P0, P1)
(T0, T1) = mul(u0, u1, q0, q1)
ret (h0, h1, T0, T1)
''')
part('pre','a b '+VW,'What the logarithmic form needs of `a ≤ 1`, `b` and `v`: `R = log2(v P)/a - L` and `l`.',f'''
# For a <= 1: I_x(a, b) = (l x)^a 2^(a L) (1 + g)/P with l = A + (a-1)/2, A = b and P = 1 for b >= 8, else A = b + 8 and P = (1 + a/b)...(1 + a/(b+7)).
# This is log2(v P)/a - L, and l.
tb = vh < {2.0**-700}
sc = {2.0**300} if tb else 1.0
sh = vh*sc
sl = vl*sc
lo = b < 8.0
nh = -wh
nl = -wl
(h0, h1, T0, T1) = vP(a, b, sh, sl, vh, vl, wh, wl) if lo else (nh, nl, sh, sl)
(k0, k1) = lgp(h0, h1, tb, T0, T1)
(q0, q1) = dv(k0, k1, a, 0.0)
(A0, A1) = two(b, 8.0 if lo else 0.0)
(c0, c1) = two(0.5*a, -0.5)
(l0, l1) = add(A0, A1, c0, c1)
(L0, L1) = lnL(a, 1.0/(l0*l0))
nL = -L0
nM = -L1
(R0, R1) = add(q0, q1, nL, nM)
ret (R0, R1, l0, l1)
''','log_form')
def ser(hi,lo):
    o=['# Two terms of the sum over k of (1-b)(2-b)...(k-b) x^k/(k! (a+k)) at a time, from the last on.' if hi>28 else '# The next terms.']; h='H'
    for i,k in enumerate(range(hi,lo-1,-2)):
        o+=[f'u{i} = a + {float(k)}',f'v{i} = a + {float(k+1)}',f'r{i} = ({float(k+1)} - b)*x*{repr(1/(k+1))}',f's{i} = ({float(k)} - b)*x*{repr(1/k)}',f'H{i} = fma(fma({h}, v{i}, 1.0)*r{i}, u{i}, v{i})/(u{i}*v{i})*s{i}']; h=f'H{i}'
    return '\n'.join(o+[f'ret {h}'])
part('serA','a b x H','The terms 30 to 57 of the series.',ser(56,30),'series_high')
part('serB','a b x H','The terms 4 to 29.',ser(28,4),'series')
part('lres','a b x R0 R1 l0 l1','`log2(v/I_x(a, b))/a` for `a ≤ 1`, and `1 + g`.',f'''
# log2(v/I)/a at x (a+b) <= 1, by the series 1 + g = 1 + a (1-b) x (1/(a+1) + ...).
zt = x < {2.0**-700}
(S0, S1) = mulD(l0, l1, x*({2.0**300} if zt else 1.0))
(e0, e1) = lgs(zt, S0, S1)
z0 = 0.0
Ha = serA(a, b, x, z0) if 0.25 < x else 0.0
Hs = serB(a, b, x, Ha)
# The terms 2 and 3 in pairs: (2-b) x (1/(4 + 2a) + T), T = (3-b) x/6 (1/(a+3) + H).
v3 = a + 3.0
T = (fma(Hs, v3, 1.0)*(((3.0 - b)*x)*0.16666666666666666))/v3
aa = a + a
(u0, u1) = two(4.0, aa)
(i0, i1) = dv(1.0, 0.0, u0, u1)
(j0, j1) = add(i0, i1, T, 0.0)
nb = -b
(s0, s1) = two(2.0, nb)
(t0, t1) = mulD(s0, s1, x)
(h0, h1) = mul(t0, t1, j0, j1)
(o0, o1) = two(1.0, nb)
(g0, g1) = mulD(o0, o1, x)
(a0, a1) = two(1.0, a)
(d0, d1) = dv(1.0, 0.0, a0, a1)
(k0, k1) = add(d0, d1, h0, h1)
(m0, m1) = mul(g0, g1, k0, k1)
(n0, n1) = mulD(m0, m1, a)
no = false
one = 1.0
nz = 0.0
(G0, G1) = lgp(n0, n1, no, one, nz)
(q0, q1) = dv(G0, G1, a, 0.0)
(f0, f1) = add(e0, e1, q0, q1)
nf = -f0
ng = -f1
(r0, r1) = add(R0, R1, nf, ng)
ret ((r0 + r1)*0.6931471805599453, 1.0 + n0)
'''.replace('no = false','no = false'),'log_residual')
part('fin','z t','`z` after a step of `t` in `log(x/(1-x))`.','''
ret z + z*(1.0 - z)*(t + 0.5*((1.0 - z) - z)*(t*t))
''')
part('lstep','a b z R0 R1 l0 l1','The step of the logarithmic form, and whether it is small and from at most 1/2.','''
# The step t in log(x/(1-x)) from log(I): the slope over a is s = (1-x)^b/(1+g), the second derivative over the first h = a (1-x) - b x - a s.
(R, g) = lres(a, b, z, R0, R1, l0, l1)
y = 1.0 - z
yl = (1.0 - y) - z
(E0, E1, k) = x2(b*lg(y, yl)*1.4426950408889634, 0.0)
s = scd(k, E0)/g
h = (a*y - b*z) - a*s
e = R/s
t = e*(1.0 - 0.5*h*e)
bz = b*z
zs = not 0.5 < z
ret (fin(z, t), zs and abs_(e)*(bz if 1.0 < bz else 1.0) < 4.76837158203125e-07)
''')
# ---- I or 1 - I and the difference
part('fwd','a b x','`I_x(a, b)` or `1 - I_x(a, b)` for `x ≤ 1/2`, by the kernels of the binary64 `betainc_reg`.','''
# I_x(a, b), or 1 - I if the last result is 1, as (h + l) 2^(k - 2048): the kernels of betainc_reg. For a, b < 8 it is 1 - I above the mean.
nx = -x
(y0, y1) = two(1.0, nx)
a8 = a < 8.0
b8 = b < 8.0
bo = a8 and b8
J = b8 and a < x*(a + b)
sw = J if bo else a8
A = b if sw else a
D = a if sw else b
uh = x if sw else y0
ul = 0.0 if sw else y1
th = y0 if sw else x
tl = y1 if sw else 0.0
(h, l, k, c) = near(bo, A, D, uh, ul, th, tl) if a8 or b8 else both(a, b, x, y0, y1)
cc = (J if bo else (not c if sw else c)) if a8 or b8 else c
ret (h, l, k, cc)
''')
part('dif','a b z '+VW,'`(v - I)·2^-K`, or `(w - (1 - I))·2^-K` if the last result is 1; the kernel\'s `h` and `k`.','''
(h, l, k0, c) = fwd(a, b, z)
# K = k - 2048, at least -900.
low = ult(k0, u64(1148))
k = ite(low, u64(1148), k0)
kh = iadd(k0, u64(900))
rh = scd(kh, h) if low else h
rl = scd(kh, l) if low else l
nk = isub(u64(4096), k)
D = (scd(nk, wh if c else vh) - rh) + (scd(nk, wl if c else vl) - rl)
ret (D, rh, k, c)
''','difference')
part('istep','a b z '+VW,'The step from `I` or `1 - I`, and whether it is small and from at most 1/2.',f'''
# The step e - n e^2/2 in log(x/(1-x)) with e = (v - I)/(x (1-x) I\'), n = a (1-x) - b x.
(D, _h, k, c) = dif(a, b, z, vh, vl, wh, wl)
(g, E) = dens(a, b, z)
(X0, X1, kx) = x2(E*1.4426950408889634, 0.0)
kd = isub(kx, k)
dn = g*scd(iadd(kd, u64(2048)), X0)
e0 = D/dn
e = -e0 if c else e0
w = 1.0 - z
n = a*w - b*z
t = e - 0.5*n*(e*e)
s2 = abs_(n)
r = a + b
s3 = sqrt(r*z*w)
ae = abs_(e)
u = ae*(s2 if s3 < s2 else s3)
zs = not 0.5 < z
ret (fin(z, t), zs and -880.0 < E and ult(iadd(kd, u64(1000)), u64(1840)) and {2.0**-910} < dn and r < {2.0**128} and s3 < {2.0**50} and ae < {2.0**-32} and u < 0.015625 and u*u*ae < {2.0**-64})
''')
# ---- the rare starts
part('abvL','a b z '+VW,'`aboveT` by the logarithmic form.','''
(R0, R1, l0, l1) = pre(a, b, vh, vl, wh, wl)
(R, _g) = lres(a, b, z, R0, R1, l0, l1)
ret R
''')
part('abvI','a b z '+VW,'`aboveT` by the difference.','''
(D, _h, _k, c) = dif(a, b, z, vh, vl, wh, wl)
ret -D if c else D
''')
part('above','a b z '+VW,'Of the sign of `v - I_z(a, b)`, as far as the kernels tell.','''
# Of the sign of v - I_z(a, b).
r = z*(a + b)
ret abvL(a, b, z, vh, vl, wh, wl) if not 1.0 < a and not 1.0 < r else abvI(a, b, z, vh, vl, wh, wl)
''','above','cold')
part('pick','n:u64','Of a word `n` and the next, between which the root is, that of the result.',f'''
# The upper one, but for the first after a power of two: from there the next is two units of a root just below the power away.
low = ult(band(n, u64({2**52-1})), u64(8))
n1 = iadd(n, u64(1))
r = n if low else n1
ret ofbits(r)
''')
part('sgn','z s:bool','`z` for the variable of the first parameter, `-z` for the other.','ret -z if s else z')
VWN='vh vl wh wl'
part('swp','s:bool '+VW,'The pairs, exchanged if `s`.','ret (wh if s else vh, wl if s else vl, vh if s else wh, vl if s else wl)')
# ---- the main path
def late():
    PARTS['bis']=(True,F64); genir.LEM.append(('bisC ','bisC_eval'))
    part('cold','a b '+VW+' z s:bool','A start that fails the check: the neighbours of `z`, else a bisection.',f'''
# The rare starts that fail: one of two neighbouring numbers if the root is between them, `z` being one of the two,
# else a bisection, first for the side of 1/2 on which the root is.
u = bits(z)
inr = ult(isub(u, u64({W(2.0**-1000)})), u64({W(0.5)-W(2.0**-1000)}))
zs = z if inr else 0.25
us = bits(zs)
t = 0.0 < above(a, b, zs, vh, vl, wh, wl)
z0 = ofbits(isub(us, u64(1)))
z1 = ofbits(iadd(us, u64(1)))
zn = z1 if t else z0
h = above(a, b, zn, vh, vl, wh, wl)
in2 = (not 0.0 < h) if t else (not h < 0.0)
nb = inr and in2
n = us if t else isub(us, u64(1))
r = pick(n)
ret sgn(r, s) if nb else bis(a, b, vh, vl, wh, wl, s)
''','cold','cold')
    part('chk','a b '+VW+' z s:bool o u:bool','The result `o` of a step if it is small (`u`) and the start in the range, else the rare path.',f'''
inr = ult(isub(bits(z), u64({W(2.0**-1000)})), u64({W(0.5+2.0**-10)-W(2.0**-1000)}))
ok = inr and u
ret sgn(o, s) if likely(ok) else cold(a, b, vh, vl, wh, wl, z, s)
''')
    part('two2','a b '+VW+' z s:bool','`mainT` by the difference, the last time.','''
(o, u) = istep(a, b, z, vh, vl, wh, wl)
ret chk(a, b, vh, vl, wh, wl, z, s, o, u)
''')
    part('again','a b '+VW+' z o:f64 s:bool','After a step from `z` that fails the check: another one from its result `o`.',f'''
# A start that is not near enough: a second step, from the result o of the first.
g1 = 1.0 < a
g = {2.0**-1000} < o and o < 0.49951171875 and (g1 or 1.0 < o*(a + b))
ret two2(a, b, vh, vl, wh, wl, o, s) if g else cold(a, b, vh, vl, wh, wl, z, s)
''','again','cold')
    part('mainI','a b '+VW+' z s:bool','`mainT` by the difference.',f'''
(o, u) = istep(a, b, z, vh, vl, wh, wl)
inr = ult(isub(bits(z), u64({W(2.0**-1000)})), u64({W(0.5+2.0**-10)-W(2.0**-1000)}))
ok = inr and u
ret sgn(o, s) if likely(ok) else again(a, b, vh, vl, wh, wl, z, o, s)
''')
    part('tiny','R0 R1 l0 l1','The root below `2^-60/(b+1)`: `log2 x = R - log2 l`.',f'''
# x^a l^a 2^(a L)/P = v: the root is so small that nothing else counts. 0 below 2^-1080.
no = false
(e0, e1) = lgs(no, l0, l1)
ne = -e0
nf = -e1
(r0, r1) = add(R0, R1, ne, nf)
un = r0 < -1080.0
(h, l, k) = x2(-1080.0 if un else r0, 0.0 if un else r1)
ret 0.0 if un else scd(k, h + l)
''')
    part('logI','a b '+VW+' z s:bool R0 R1 l0 l1','`mainT` for `a ≤ 1` where the root is not tiny.','''
(o, u) = lstep(a, b, z, R0, R1, l0, l1)
ret chk(a, b, vh, vl, wh, wl, z, s, o, u)
''')
    part('tinS','R0 R1 l0 l1 s:bool','`tinyT` with the side.','''
z = tiny(R0, R1, l0, l1)
ret sgn(z, s)
''')
    part('mainL','a b '+VW+' z s:bool','`mainT` for `a ≤ 1`.','''
(R0, R1, l0, l1) = pre(a, b, vh, vl, wh, wl)
ret tinS(R0, R1, l0, l1, s) if R0 < -60.0 else (mainI(a, b, vh, vl, wh, wl, z, s) if 1.0 < z*(a + b) else logI(a, b, vh, vl, wh, wl, z, s, R0, R1, l0, l1))
''')
    part('main','a b '+VW+' z s:bool',"The root on the side of `a`, from the start `z`; `s`: the parameters are exchanged, and the result is `-z`.",'g1 = 1.0 < a\nret mainI(a, b, vh, vl, wh, wl, z, s) if g1 else mainL(a, b, vh, vl, wh, wl, z, s)')
    part('st0','a b p q','The start: `x` and `1 - x`.',f'''
# Above 2^60 the start is that for the parameters scaled to 2^50, its distance to the mean scaled with the root.
mn = b if b < a else a
big = {2.0**60} < mn
sc = {2.0**50}/mn if big else 1.0
a1 = a*sc
b1 = b*sc
(x, y) = start(a1, b1, p, q)
r = a + b
mx = a/r
my = b/r
c = sqrt(sc)
sx = mx < my
x1 = mx + (x - mx)*c
y1 = my + (y - my)*c
ret (x if not big else (x1 if sx else 1.0 - y1), y if not big else (1.0 - x1 if sx else y1))
''')
    part('inv','a b '+VW,'The root `x` of `I_x(a, b) = v` or, where `1 - x` is clearly below 1/2, `x - 1`, by its sign, for parameters that need no scaling.','''
(x, y) = st0(a, b, vh, wh)
# clearly below 1/2, so that the last sum 1 - y is one with a result above 1/2
s = y < 0.49951171875
z = y if s else x
A = b if s else a
D = a if s else b
(ph, pl, qh, ql) = swp(s, vh, vl, wh, wl)
ret main(A, D, ph, pl, qh, ql, z, s)
''','root')
    part('pw2','x','The power of two at or below a normal `x`.',f'ret ofbits(band(bits(x), u64({0x7ff0000000000000})))')
    part('tnM','A B p','`(A - (A + B) p)·Z`, exactly or nearly however far it cancels, and `A Z`, `Z` a power of two, for `p ≤ 1/2`.',f'''
# m = A - (A + B) p by exact sums, each factor scaled to about 1: A1 = A Z and A Z - (A + B) W (p Z/W), W for b1 = B W in [1, 2) as Z for A1.
# Where nothing cancels the second and the third one are cut: m keeps its sign and is above 1/8.
A0 = A*{2.0**200}
B0 = B*{2.0**200}
z = 1.0/pw2(A0)
w = 1.0/pw2(B0)
A1 = A0*z
b1 = B0*w
a3 = A0*w
a2 = a3 if a3 < 4.0 else 4.0
p3 = p*(z/w)
p2 = p3 if p3 < 4.0 else 4.0
p1 = p2 if 0.0625 < p2 else 0.0625
(r0, r1) = two(b1, a2)
q = r0*p1
g = mE(r0, p1, q)
h = r1*p1
k = mE(r1, p1, h) if {2.0**-800} < abs_(r1) else 0.0
nq = -q
(d0, d1) = two(A1, nq)
(s0, s1) = two(g, h)
ns = -s0
(u0, u1) = two(d0, ns)
(x0, x1) = two(s1, k)
nx = -x0
(y0, y1) = two(u0, nx)
(m0, m1) = two(y0, (y1 + (u1 + d1)) - x1)
z0 = 0.0
ret (m0, m1, A1, z0)
''')
    part('tnZ','m0 m1 A1 B','`1/(1 + e^t)`, `t = |m|/(A1 B)`.',f'''
# 1/(1 + e^t) for t = |m|/(A1 B).
n = m0 < 0.0
a0 = -m0 if n else m0
a1 = -m1 if n else m1
(c0, c1) = dv(a0, a1, A1, 0.0)
(t0, t1) = dv(c0, c1, B, 0.0)
(e0, e1) = mul(t0, t1, {1.4426950408889634}, {2.0355273740931033e-17})
n0 = -e0
n1 = -e1
(h, l, k) = x2(n0, n1)
e = scd(k, h + l)
ret abs_(e/(1.0 + e))
''')
    part('scT','a b '+VW,'`invT` where both parameters are below `2^-100`.',f'''
# Both parameters below 2^-100: log(x/(1-x)) = (a v - b w)/(a b), nearly. With p the smaller one of v and w, an exact double, and A the parameter
# whose factor is 1 - p, the numerator is A - (A + B) p or the opposite.
sv = not wh < vh
A = b if sv else a
B = a if sv else b
p = vh if sv else wh
(m0, m1, A1, _z) = tnM(A, B, p)
n = m0 < 0.0
up = (not n) if sv else n
z = 0.5 if not m0 < 0.0 and not 0.0 < m0 else (0.0 if not abs_(m0)/A1 < 1024.0*B else tnZ(m0, m1, A1, B))
ret z if up else -z
''','tiny_parameters','cold')
    part('scR','a b '+VW,'`invT` where one parameter is far below the other.',f'''
# With c the larger one or 1, the smaller one m below c^2 2^-120: I or 1 - I is proportional to it, and it is raised to that together with its v or w.
# The root is 0 where that v or w is above 2^12 m/c.
sb = b < a
X = a if sb else b
m = b if sb else a
c = X if X < 1.0 else 1.0
L = c*c*{2.0**-120}
t = m < {2.0**-800}
f1 = {2.0**200} if t else 1.0
m2 = m*f1
s1 = pw2(L)/pw2(m2)
M = m2*s1
u = vh if sb else wh
U = u*f1*s1
nU = -U
(o0, o1) = two(1.0, nU)
A = a if sb else M
D = M if sb else b
Z = 0.0
ph = U if sb else o0
pl = Z if sb else o1
qh = o0 if sb else U
ql = o1 if sb else Z
ze = not u < m*(4096.0/c)
ret (-0.0 if sb else 0.0) if ze else inv(A, D, ph, pl, qh, ql)
''','small_parameters','cold')
    part('invS','a b '+VW,'`invT` after the scaling of small parameters.',f'''
mx = a if b < a else b
mn = b if b < a else a
c = mx if mx < 1.0 else 1.0
sm = mn < c*c*{2.0**-120}
bt = mx < {2.0**-100}
ret (scT(a, b, vh, vl, wh, wl) if bt else scR(a, b, vh, vl, wh, wl)) if unlikely(bt or sm) else inv(a, b, vh, vl, wh, wl)
''')
    part('scL','a b '+VW,'`invT` where the larger parameter is above `2^300`, or `2^90` with the other below 8; both above `2^120`: the mean.',f'''
# Large parameters: both from 2^120 on, the mean; else the larger one is scaled down to about 2^250, or 2^90 for the other below 8, and the root up.
sb = b < a
mx = a if sb else b
mn = b if sb else a
t = {2.0**90} if mn < 8.0 else {2.0**250}
s = t/pw2(mx)
A = a*s if sb else a
D = b if sb else b*s
me = 0.5*mn/(0.5*a + 0.5*b)
ret (-me if sb else me) if not mn < {2.0**120} else invS(A, D, vh, vl, wh, wl)*s
''','large_parameters','cold')
    part('core','a b v wq:u32','The root as `invT` gives it, for finite `a, b > 0` and `0 < v < 1`; `v` is `1 - I` for `wq = 1`.',f'''
o = 1.0 - v
ol = (1.0 - o) - v
c1 = eq(wq, u32(1))
z0 = 0.0
(vh, vl, wh, wl) = (o if c1 else v, ol if c1 else 0.0, v if c1 else o, 0.0 if c1 else ol)
mx = a if b < a else b
mn = b if b < a else a
lg_ = {2.0**300} < mx or mn < 8.0 and {2.0**90} < mx or not mn < {2.0**120}
z = scL(a, b, vh, vl, wh, wl) if unlikely(lg_) else invS(a, b, vh, vl, wh, wl)
z1 = 1.0 + z
nn = ult(bits(z), u64({1<<63}))
ret z if nn else z1
''','core')
    part('ends','a b v wq:u32','The arguments outside.',f'''
# NaN for a parameter that is not finite and positive and for v outside [0, 1] or NaN; 0 or 1 at v = 0 and v = 1.
ua = bits(a)
ub = bits(b)
uv = bits(v)
v0 = u64(0) if eq(uv, u64({1<<63})) else uv
c1 = eq(wq, u32(1))
ga = ult(isub(ua, u64(1)), u64({0x7fefffffffffffff})) and ult(isub(ub, u64(1)), u64({0x7fefffffffffffff})) and not ult(u64({W(1.0)}), v0)
one = 1.0
z = 0.0
e0 = one if c1 else z
e1 = z if c1 else one
ret (e0 if eq(v0, u64(0)) else e1) if ga else f64({0x7ff8000000000000})
''','ends','cold')
    part('fn','a b v wq:u32','**The program.**',f'''
ok = ult(isub(bits(a), u64(1)), u64({0x7fefffffffffffff})) and ult(isub(bits(b), u64(1)), u64({0x7fefffffffffffff})) and ult(isub(bits(v), u64(1)), u64({W(1.0)-1}))
ret core(a, b, v, wq) if likely(ok) else ends(a, b, v, wq)
''')
late()
# ---- hand-written: the kernels as opaque functions, the bisection
KIT='''/-- `unpack` of a double and a truth value. -/
def unpB {t : Ty} (ns : List String) (e : Exp Γ (.tup [.f64, .bool])) (body : Exp (.bool :: .f64 :: Γ) t) : Exp Γ t := .unpack e body ns

theorem unpBF {t : Ty} {e : Exp Γ (.tup [.f64, .bool])} {body : Exp (.bool :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ}
    {p : Binary64 × Bool × Unit} {F : Binary64 → Bool → t.denote} (h : e.evalP rwPool ρ = p) (k : ∀ y z, body.evalP rwPool (.cons z (.cons y ρ)) = F y z) :
    (unpB ns e body).evalP rwPool ρ = bnd p.1 fun y => bnd p.2.1 fun z => F y z := by
  subst h; exact k _ _

/-- `unpack` of a kernel's four results. -/
def unpR {t : Ty} (ns : List String) (e : Exp Γ (.tup [.f64, .f64, .u64, .bool])) (body : Exp (.bool :: .u64 :: .f64 :: .f64 :: Γ) t) : Exp Γ t := .unpack e body ns

theorem unpRF {t : Ty} {e : Exp Γ (.tup [.f64, .f64, .u64, .bool])} {body : Exp (.bool :: .u64 :: .f64 :: .f64 :: Γ) t} {ns : List String} {ρ : Env Γ}
    {p : Binary64 × Binary64 × BitVec 64 × Bool × Unit} {F : Binary64 → Binary64 → BitVec 64 → Bool → t.denote} (h : e.evalP rwPool ρ = p)
    (k : ∀ y z u v, body.evalP rwPool (.cons v (.cons u (.cons z (.cons y ρ)))) = F y z u v) :
    (unpR ns e body).evalP rwPool ρ = bnd p.1 fun y => bnd p.2.1 fun z => bnd p.2.2.1 fun u => bnd p.2.2.2.1 fun v => F y z u v := by
  subst h; exact k _ _ _ _

/-- The names of the binary32 functions used, those of `betainc_regf`. -/
def fnm : Names := BetaincReg.F32.P0.Gen.names ""

/-- The kernel of a parameter below 8. -/
noncomputable def nearT (f bo : Bool) (a B yh yl xh xl : Binary64) : Binary64 × Binary64 × BitVec 64 × Bool × Unit := tK (ker1 f bo (kSt f) a B (yh, yl) (xh, xl))

@[inherit_doc nearT]
def nearC (f : Bool) (bo : Exp Γ .bool) (a B yh yl xh xl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) :=
  ker1C f (stE (mdStC f) (fr1PC f)) bo a B yh yl xh xl

theorem nearC_eval (f : Bool) (bo : Exp Γ .bool) (a B yh yl xh xl : Exp Γ .f64) (ρ : Env Γ) : (nearC f bo a B yh yl xh xl).evalP rwPool ρ =
    nearT f (bo.evalP rwPool ρ) (a.evalP rwPool ρ) (B.evalP rwPool ρ) (yh.evalP rwPool ρ) (yl.evalP rwPool ρ) (xh.evalP rwPool ρ) (xl.evalP rwPool ρ) :=
  ker1C_eval f (stE_ev f (fun B lh ll ah al yh yl xh xl ρ => mdStC_eval f B lh ll ah al yh yl xh xl ρ)
    fun B ah al xh xl wh wl ρ => fr1PC_eval f B ah al xh xl wh wl ρ) bo a B yh yl xh xl ρ

/-- The kernel of two parameters from 8 on. -/
noncomputable def bothT (f : Bool) (a b x yh yl : Binary64) : Binary64 × Binary64 × BitVec 64 × Bool × Unit := tK (K2 f a b x (yh, yl))

@[inherit_doc bothT]
def bothC (f : Bool) (a b x yh yl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64, .u64, .bool]) := K2IR f a b x yh yl

theorem bothC_eval (f : Bool) (a b x yh yl : Exp Γ .f64) (ρ : Env Γ) : (bothC f a b x yh yl).evalP rwPool ρ =
    bothT f (a.evalP rwPool ρ) (b.evalP rwPool ρ) (x.evalP rwPool ρ) (yh.evalP rwPool ρ) (yl.evalP rwPool ρ) := K2IR_ev f a b x yh yl ρ

/-- The names of the start's functions. -/
def snm (f : Bool) : BetaincInv.F32.Nms := BetaincInv.F32.P0.Gen.names (if f then "_fma" else "")

/-- The start. Nothing is known of it. -/
noncomputable def startT (f : Bool) (a b p q : Binary64) : Binary64 × Binary64 × Unit := (k64B (snm f) f).evalP rwPool (.cons q (.cons p (.cons b (.cons a .nil))))

@[inherit_doc startT]
def startC (f : Bool) (a b p q : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) := k64C (snm f) f a b p q

attribute [local irreducible] k64B in
theorem startC_eval (f : Bool) (a b p q : Exp Γ .f64) (ρ : Env Γ) : (startC f a b p q).evalP rwPool ρ =
    startT f (a.evalP rwPool ρ) (b.evalP rwPool ρ) (p.evalP rwPool ρ) (q.evalP rwPool ρ) := call_ev _ _ _ _ _ ρ
'''
wb=lambda k: '('+'.succ ('*k+'.zero'+')'*k+')'
BP=['a','b','vh','vl','wh','wl']
BIS=f'''/-- The word of `1/2`. -/
def wCap : BitVec 64 := {hex(W(0.5))}#64

/-- One step of the bisection: `m = n + k`, unless that is from 1/2 on or the root is not above it. -/
def bs1 (c : BitVec 64 → Bool) (n k : BitVec 64) : BitVec 64 :=
  let m := n + k
  if m.ult wCap then (if c m then m else n) else n

/-- `2^j` steps, by `k`, `k/2`, …. -/
def bsF (c : BitVec 64 → Bool) : ℕ → BitVec 64 → BitVec 64 → BitVec 64
  | 0, n, k => bs1 c n k
  | j + 1, n, k => bsF c j (bsF c j n k) (k >>> (2 ^ j))

/-- Whether the root is above the number of the word `w`. -/
noncomputable def ovT (f : Bool) (a b vh vl wh wl : Binary64) (w : BitVec 64) : Bool :=
  decide (d64 0 < aboveT f a b (ExecFloat.Binary.ofNatBits w.toNat) vh vl wh wl)

theorem bstep_eq (f : Bool) (a b vh vl wh wl : Binary64) (n k : BitVec 64) : bstepT f a b vh vl wh wl n k = bs1 (ovT f a b vh vl wh wl) n k := by
  unfold bstepT bs1 ovT bnd BitVec.ult
  rfl

abbrev BCtx : List Ty := [.u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64]

/-- `2^j` steps as a function of its own. -/
def bsC (f : Bool) (j : ℕ) (e : Exp BCtx .u64) ({' '.join(BP)} : Var Γ .f64) (n k : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64]) (params := ["a", "b", "vh", "vl", "wh", "wl", "n", "k"])
    ("betaincinv64_bisect_" ++ toString (2 ^ j) ++ (if f then "" else "_nofma")) .cold e
    (.tcons (.var a) (.tcons (.var b) (.tcons (.var vh) (.tcons (.var vl) (.tcons (.var wh) (.tcons (.var wl) (.tcons n (.tcons k .tnil))))))))

/-- `2^(j+1)` steps by two calls of `e`, `2^j` steps. -/
def bs2 (f : Bool) (j : ℕ) (e : Exp BCtx .u64) : Exp BCtx .u64 :=
  .let_ "m" (bsC f j e {' '.join(wb(7-i) for i in range(6))} (v# 1) (v# 0)) <|
  bsC f j e {' '.join(wb(8-i) for i in range(6))} (v# 0) (.shr (v# 1) (2 ^ j))

/-- `bs1` and `bsF`. -/
def bsB (f : Bool) : ℕ → Exp BCtx .u64
  | 0 => bstepIR f {' '.join(wb(7-i) for i in range(8))}
  | j + 1 => bs2 f j (bsB f j)

theorem bsB_eval (f : Bool) ({' '.join(BP)} : Binary64) :
    ∀ (j : ℕ) (n k : BitVec 64), (bsB f j).evalP rwPool (.cons k (.cons n (.cons wl (.cons wh (.cons vl (.cons vh (.cons b (.cons a .nil)))))))) =
      bsF (ovT f {' '.join(BP)}) j n k
  | 0, n, k => (bstepIR_eval f _ _ _ _ _ _ _ _ _).trans (bstep_eq f a b vh vl wh wl n k)
  | j + 1, n, k =>
    have h := bsB_eval f {' '.join(BP)} j
    (h _ _).trans (congrArg (fun m => bsF _ j m (k >>> (2 ^ j))) (h n k))

/-- `2^j` steps from `n`, `k`. -/
theorem bsC_eval (f : Bool) (j : ℕ) ({' '.join(BP)} : Var Γ .f64) (n k : Exp Γ .u64) (ρ : Env Γ) :
    (bsC f j (bsB f j) {' '.join(BP)} n k).evalP rwPool ρ =
      bsF (ovT f {' '.join(f'(ρ.get {x})' for x in BP)}) j (n.evalP rwPool ρ) (k.evalP rwPool ρ) :=
  bsB_eval f _ _ _ _ _ _ j _ _

-- 64 steps are never to be unfolded
attribute [local irreducible] bsB bsF

/-- The bisection from the word 0: the last word below the root. -/
noncomputable def bs64T (f : Bool) ({' '.join(BP)} : Binary64) : BitVec 64 :=
  bsF (ovT f {' '.join(BP)}) 6 0#64 0x8000000000000000#64

@[inherit_doc bs64T]
def bs64IR (f : Bool) ({' '.join(BP)} : Var Γ .f64) : Exp Γ .u64 :=
  bsC f 6 (bsB f 6) {' '.join(BP)} (.word 0#64) (.word 0x8000000000000000#64)

theorem bs64IR_eval (f : Bool) ({' '.join(BP)} : Var Γ .f64) (ρ : Env Γ) :
    (bs64IR f {' '.join(BP)}).evalP rwPool ρ = bs64T f {' '.join(f'(ρ.get {x})' for x in BP)} := by
  unfold bs64IR bs64T
  exact bsC_eval f 6 _ _ _ _ _ _ _ _ ρ
'''
part('bstep','a b '+VW+' n:u64 k:u64','One step of the bisection.',f'''
# One step of the bisection over the words of the numbers below 1/2: m = n + k if the root is above it.
m = iadd(n, k)
z = ofbits(m)
inr = ult(m, u64({W(0.5)}))
ret ite(inr, ite(0.0 < above(a, b, z, vh, vl, wh, wl), m, n), n)
''')
PARTS['bs64']=(False,U64); genir.LEM.append(('bs64IR ','bs64IR_eval'))
part('bis','a b '+VW+' s:bool','The bisection, first for the side of 1/2 on which the root is.','''
# The side of 1/2 on which the root is, then 64 steps over the words.
half = 0.5
t = 0.0 < above(a, b, half, vh, vl, wh, wl)
s1 = (not s) if t else s
A = b if t else a
D = a if t else b
(ph, pl, qh, ql) = swp(t, vh, vl, wh, wl)
n = bs64(A, D, ph, pl, qh, ql)
z = pick(n)
ret sgn(z, s1)
''','bisect','cold')
HEAD='''/-
Generated by tools/gen/gamma/betaincinv64/bodyir.py. Do not edit.

%s
-/
module

%s
@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.F64 hiding pMulC pMulC_eval pMulB pMulB_eval
open Mathri.Special.BetaincReg.F64 Mathri.Erf
open Mathri.Special.BetaincReg.F32 (Names call1 call2n lgBody rgBody hBody eBody lgF rgF hF eSF lg_eval rg_eval h_eval e_eval)
open Mathri.Special.GammaIncInv.F64 (callV absD)
open Mathri.Special.GammaInc.F64 (bnd letF unp2 unp4 unpK noteF unpF unpF4 unpKF)
open Mathri.Special.Beta.F64 (maIR_evalP)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {Γ : List Ty}

'''
def short(t):
    def chain(u):
        o=[]; i=0
        while True:
            j=u.find('(.succ ',i)
            if j<0: o.append(u[i:]); return ''.join(o)
            o.append(u[i:j]); k=0; e=j
            while u.startswith('(.succ ',e): k+=1; e+=7
            m=re.match(r'\(?((?:\.zero)|[A-Za-z_][\w]*)\)?',u[e:]); par=u[e]=='('; b=m[1]; e2=e+len(m[1])+(2 if par else 0)
            assert u[e2:e2+k]==')'*k,u[j:e2+k+5]
            o.append(f'(w# {k})' if b=='.zero' else f'(w# {k} {b})'); i=e2+k
    t=chain(t); t=re.sub(r'\(\.var \(w# (\d+)\)\)',r'(v# \1)',t); return t.replace('(.var .zero)','(v# 0)').replace('(.var (.zero))','(v# 0)')
def wrapl(t,w=150):
    r=[]
    for l in t.split('\n'):
        ind=' '*(len(l)-len(l.lstrip())+2)
        while len(l)>w:
            k=l.rfind(' ',len(ind)+2,w)
            if k<0 or ('"' in l and l.count('"',0,k)%2): break
            r.append(l[:k].rstrip()); l=ind+l[k:].lstrip()
        r.append(l)
    return '\n'.join(r)
def out(fn,doc,imps,body): (OUT/fn).write_text(HEAD%(doc,''.join(f'public import {i}\n' for i in imps))+wrapl(short('\n'.join(body)))+'\nend Mathri.Special.BetaincInv.F64\n','utf8',newline='\n')
out('IrA.lean','The binary64 `betainc_reg_inv` as MathriIR programs with their values: the kernels it calls, the density and the logarithmic form.',
 ['Mathri.Special.BetaincInv.F64.StartIR','Mathri.Special.BetaincInv.F32.P0.Gen','Mathri.Special.BetaincReg.F64.P3.Gen','Mathri.Special.BetaincReg.F64.LnIR','Mathri.Special.BetaincReg.F64.Exp2IR','Mathri.Special.BetaincReg.F32.RunParts','Mathri.Special.GammaIncInv.F64.IrA','Mathri.Special.Beta.F64.Ops'],
 [KIT]+[SRC[k] for k in('dens','prod7','diff','lgn','lgp','vP','pre','serA','serB','lres','fin','lstep')])
out('IrB.lean','The binary64 `betainc_reg_inv` as MathriIR programs with their values: the difference with the kernels and the bisection.',['Mathri.Special.BetaincInv.F64.IrA'],
 [SRC[k] for k in('fwd','dif','istep','abvL','abvI','above','bstep')]+[BIS]+[SRC[k] for k in('pick','sgn','swp','bis','cold','chk','two2','again')])
out('IrC.lean','The binary64 `betainc_reg_inv` as MathriIR programs with their values: the choice of the form, the scalings and the ends.',['Mathri.Special.BetaincInv.F64.IrB'],
 [SRC[k] for k in('mainI','tiny','tinS','logI','mainL','main','st0','inv','pw2','tnM','tnZ','scT','scR','invS','scL','core','ends','fn')])
print('ok')
