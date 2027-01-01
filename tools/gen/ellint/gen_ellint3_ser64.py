#!/usr/bin/env python3
"""Generate Mathri/Special/Ellint3/F64/Ser.lean and SerF.lean: what the halvings of the binary64 ellint_3 leave of the third and of the first kind
(docs/ellint_3.md; SerF.lean has the first kind), for sigma/A <= 1/58, the truncation errors of the series and the double kernels of them, with FMA and without.
Usage: python3 tools/gen/ellint/gen_ellint3_ser64.py"""
import math, os, re, struct, sys
from fractions import Fraction as Fr
from itertools import product
from math import factorial
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..'))
def fr(x):
    x=Fr(x); return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"
C=[Fr(1)]
for j in range(1,10): C.append(C[-1]*Fr(2*j-1,2*j))
def lst(ts): return "[" + ", ".join(f"({fr(c)}, [{', '.join(map(str,es))}], {k})" for c,es,k in ts) + "]"
def allt(J,ks,sg):
    for es in product(range(J+1),repeat=len(ks)):
        n=sum(es)
        if n>J: continue
        c=C[n]*sg**n*factorial(n)
        for e in es: c/=factorial(e)
        yield c,list(es),sum(e*k for e,k in zip(es,ks))
def res(J):
    T=C[:J+1]; s=[Fr(0)]*(2*J+3)
    for i,a in enumerate(T):
        for j,b in enumerate(T): s[i+j]+=a*b; s[i+j+1]-=a*b
    s[0]-=1
    return [(x,[i-J-1],0) for i,x in enumerate(s) if i>J and x]
def ser(nm,doc,J,ks,sg,d,names,keep,X,eb):
    """The polynomial of the monomials `keep` and its error for |x_i| <= X_i."""
    ts=sorted(allt(J,ks,sg),key=lambda t:(t[2],t[1])); kp=[t for t in ts if tuple(t[1]) in keep]; drop=[t for t in ts if tuple(t[1]) not in keep]
    assert len(kp)==len(keep)
    R=res(J); b=Fr(int(sum(abs(c)*Fr(1,8)**e[0] for c,e,_ in R)*1000)+1,1000)*Fr(5,8)
    xmax=sum(X); K=min(k for _,_,k in drop); kx=ks[0]*(J+1)
    D=sum(abs(c)*math.prod(x**e for x,e in zip(X,es)) for c,es,_ in drop)
    tot=D/(2*K+d+1)+b*xmax**(J+1)/(2*kx+d+1); assert tot<=eb,(nm,float(tot))
    print(nm,"error 2^%.2f"%math.log2(tot),file=sys.stderr)
    xs='['+', '.join(names)+']'; Xs='['+', '.join(map(fr,X))+']'
    xv=' + '.join(f"{n} * v ^ {k}" for n,k in zip(names,ks))
    if sg<0: xv='-('+xv+')'
    xw=xv.replace('v ^','(w ^ 2) ^')
    one=lst([(Fr(sg),[1 if i==j else 0 for i in range(len(ks))],k) for j,k in enumerate(ks)])
    return kp,Xs,f'''/-- {doc} -/
def {nm} : List Mono :=
  {lst(kp)}

theorem {nm}_err {{{' '.join(names)} : ℝ}} (h : LeL {xs} {Xs}) :
    |(∫ w in (0 : ℝ)..1, w ^ {d} * (√(1 - ({xw})))⁻¹) - itM {xs} {d} {nm}| ≤ {fr(eb)} := by
  have hx : ∀ v ∈ Icc (0 : ℝ) 1, |{xv}| ≤ {fr(xmax)} * v ^ {ks[0]} := fun v hv => by
    have r := evM_le h hv.1 hv.2 (K := {ks[0]}) (l := {one}) (by simp)
    rw [show bdM {Xs} {one} = {fr(xmax)} by norm_num [bdM, monQ]] at r
    simp only [evM, mon] at r
    push_cast at r
    refine le_trans (le_of_eq ?_) r
    congr 1; ring
  have hx8 : ∀ v ∈ Icc (0 : ℝ) 1, |{xv}| ≤ 1 / 8 := fun v hv =>
    (hx v hv).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ hv.1 hv.2) (by norm_num)).trans (by norm_num))
  have hw : ∀ w ∈ Icc (0 : ℝ) 1, w ^ 2 ∈ Icc (0 : ℝ) 1 := fun w hw => ⟨by positivity, pow_le_one₀ hw.1 hw.2⟩
  rw [← itM_eq]
  have c1 : Continuous fun w : ℝ => w ^ {d} * evM {xs} (w ^ 2) {nm} := by have := evM_cont {xs} {nm}; fun_prop
  have c2 : Continuous fun w : ℝ => w ^ {d} * tay{J} ({xw}) := by unfold tay{J}; fun_prop
  have c3 : ContinuousOn (fun w : ℝ => w ^ {d} * (√(1 - ({xw})))⁻¹) (Icc 0 1) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun w hw' => ?_)
    have := (abs_le.1 (hx8 _ (hw w hw'))).2
    exact (Real.sqrt_pos.2 (by linarith only [this])).ne'
  have e1 := int_err (δ := {fr(b*xmax**(J+1))}) (n := {2*kx+d}) c3 c2 fun w hw' => by
    have a := tay{J}_err (hx8 _ (hw w hw'))
    have p := pow_le_pow_left₀ (abs_nonneg _) (hx _ (hw w hw')) {J+1}
    have w0 : 0 ≤ w ^ {d} := pow_nonneg hw'.1 _
    rw [← mul_sub, abs_mul, abs_of_nonneg w0]
    refine (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left p (by norm_num))) w0).trans (le_of_eq ?_)
    ring
  have e2 := int_err (δ := {fr(D)}) (n := {2*K+d}) c2.continuousOn c1 fun w hw' => by
    have r := evM_le h (hw w hw').1 (hw w hw').2 (K := {K}) (l := {lst(drop)}) (by simp)
    rw [show bdM {Xs} {lst(drop)} = {fr(D)} by norm_num [bdM, monQ, abs_of_pos, abs_of_neg]] at r
    have w0 : 0 ≤ w ^ {d} := pow_nonneg hw'.1 _
    have k : tay{J} ({xw}) - evM {xs} (w ^ 2) {nm} = evM {xs} (w ^ 2) {lst(drop)} := by
      unfold {nm} tay{J}; simp only [evM, mon]; push_cast; ring
    rw [← mul_sub, abs_mul, abs_of_nonneg w0, k]
    refine (mul_le_mul_of_nonneg_left r w0).trans (le_of_eq ?_)
    ring
  refine (abs_sub_le _ _ _).trans ((add_le_add e1 e2).trans ?_)
  norm_num

'''
# ---- the kernels
def w(x): x=Fr(x); return struct.unpack('>Q',struct.pack('>d',x.numerator/x.denominator))[0]
def cs(L): return '['+', '.join(f"(0x{w(x):016x}, {fr(x)})" for x in L)+']'
FM=r'(\w+) := fma\((-?\w+), (\w+), (-?\w+)\);'
def nofma(o):
    out=[];k=0
    for l in o:
        q=re.match(FM,l)
        if q:
            a=q[4]; out.append(f"m{k} := {q[2]} * {q[3]};"); out.append(f"{q[1]} := m{k} - {a[1:]};" if a[0]=='-' else f"{q[1]} := m{k} + {a};"); k+=1
        else: out.append(l)
    return out
def defs(nm,doc,args,consts,ops):
    names=[n for n,_ in consts]; Cs=[c for _,c in consts]
    o=[l.strip() for l in ops.strip().split('\n')]
    r=f"/-- {doc} -/\ndef {nm}C : List (ℕ × ℚ) :=\n  {cs(Cs)}\n\n"
    a=', '.join(args+names)
    for n,oo,dc in ((nm+'Ops',o,'With FMA.'),(nm+'OpsN',nofma(o),'Without FMA.')):
        r+=f"/-- {dc} -/\ndef {n} : List SL.Op := sl% [{a}] {{\n"+'\n'.join('  '+x for x in oo)+" }\n\n"
    I=[a.upper() for a in args]; e=dict(zip(args,I)); e.update({n:f"(({fr(c)} : ℚ) : ℝ)" for n,c in consts})
    g=lambda x: f"(-{e[x[1:]]})" if x[0]=='-' else e[x]
    bd=''
    for l in o:
        n,x=l.rstrip(';').split(' := ')
        q=re.match(r'fma\((-?\w+), (\w+), (-?\w+)\)',x)
        if q: x=f"{g(q[1])} * {g(q[2])} + {g(q[3])}"
        else:
            p,op,z=x.split(' '); x=f"{g(p)} {op} {g(z)}"
        bd+=f"      let {n} : ℝ := {x}\n"; e[n]=n
    F=' '.join(args[::-1])
    r+=f'''private theorem {nm}_id (b : Bool) ({F} : Binary64) ({' '.join(I[::-1])} : ℝ) :
    kIdeal (if b then {nm}Ops else {nm}OpsN) {nm}C [{', '.join(args[::-1])}] [{', '.join(I[::-1])}] = (
{bd}      y) := by
  cases b <;> rfl

'''
    return r
T0=Fr(1,58)
def up(L): return tuple(Fr(math.ceil(float(x)*2**48),2**48) for x in L)
XP=up((2*T0**2,Fr(3,10)*T0**3,T0**4,Fr(9,100)*T0**5)); XF=up((T0**2/3,2*T0**3/27))
KP={(0,0,0,0),(1,0,0,0),(2,0,0,0),(3,0,0,0),(4,0,0,0),(0,1,0,0),(1,1,0,0),(2,1,0,0),(0,2,0,0),(1,2,0,0),(0,0,1,0),(1,0,1,0),(2,0,1,0),(0,1,1,0),(0,0,2,0),(0,0,0,1),(1,0,0,1),(0,1,0,1),(3,1,0,0)}
KF={(0,0),(1,0),(2,0),(3,0),(0,1),(1,1),(0,2),(2,1)}
kp,Xp,sp=ser('serQ','The integral of the third kind, for `T ≤ 1/58`.',4,(2,3,4,5),-1,2,['a','b','c','d'],KP,XP,Fr(1,2**56))
kf,Xf,sf=ser('serG','The integral of the first kind, for `t ≤ 1/58`.',3,(2,3),1,0,['a','b'],KF,XF,Fr(1,2**58))
def size(nm,vs,Xs,d,f,B):
    z='['+', '.join('0' for _ in vs)+']'; xs='['+', '.join(vs)+']'; g=f"{f} * " if f>1 else ''
    return f"""theorem {nm}_sz {{{' '.join(vs)} : ℝ}} (h : LeL {xs} {Xs}) : |{g}itM {xs} {d} {nm} - 1| ≤ {B} := by
  have := itM_le h {d} 2 (l := {nm}.tail) (by decide)
  have hb : bdM {Xs} ({nm}.tail) ≤ {B} * {d+5} / {f} := by
    simp only [{nm}, List.tail_cons, bdM, monQ]; norm_num [abs_of_pos, abs_of_neg]
  have hb' := (Rat.cast_le (K := ℝ)).2 hb
  push_cast at hb' this
  rw [show {nm} = (1, {z}, 0) :: {nm}.tail from rfl, itM_cons,
    show ((1 : ℚ) : ℝ) * mon {xs} {z} / (2 * ((0 : ℕ) : ℝ) + (({d} : ℕ) : ℝ) + 1) = 1 / {f} by norm_num [mon]]
  have t := abs_le.1 (this.trans (show _ ≤ (({B} : ℝ) / {f}) by rw [div_le_iff₀ (by norm_num)]; linarith only [hb']))
  rw [abs_le]
  constructor <;> linarith only [t.1, t.2]

"""
def co(ks,d,*es): return next(c/(2*k+d+1) for c,e,k in ks if tuple(e)==es)
P=lambda *es: 3*co(kp,2,*es)
F=lambda *es: co(kf,0,*es)
QE=defs('qe','The constants of `serQ`, three times.',['n','m','t'],[('five',Fr(5)),('two',Fr(2)),('three',Fr(3)),('one',Fr(1)),
 ('a1',P(1,0,0,0)),('a2',P(2,0,0,0)),('a3',P(3,0,0,0)),('a4',P(4,0,0,0)),('b0',P(0,1,0,0)),('b1',P(1,1,0,0)),('b2',P(2,1,0,0)),('b5',P(0,2,0,0)),('b6',P(0,1,1,0)),('b8',P(1,2,0,0)),
 ('d0',P(0,0,1,0)),('d1',P(1,0,1,0)),('d2',P(2,0,1,0)),('d4',P(0,0,2,0)),('b3',P(3,1,0,0)),('f0',P(0,0,0,1)),('f1',P(1,0,0,1)),('f2',P(0,1,0,1))],
'''n2 := two * n;
  om := one + m;
  bs := om + n2;
  Z := bs * t;
  t5 := five * t;
  X := Z - t5;
  Y := fma(-t5, m, Z);
  D := fma(-t5, n, Z);
  xy := X + Y;
  pz := X * Y;
  s2 := fma(xy, Z, pz);
  s3 := pz * Z;
  dq := D * D;
  h2 := fma(-three, dq, s2);
  ds := D * s2;
  u := s2 - dq;
  D2 := two * D;
  h3 := fma(D2, u, s3);
  v := fma(two, s3, ds);
  h4 := v * D;
  h5 := s3 * dq;
  g := h2 * h2;
  p1 := fma(a2, h2, a1);
  p2 := fma(a4, h2, a3);
  p3 := fma(p2, g, p1);
  p := p3 * h2;
  r1 := fma(b1, h2, b0);
  r2 := fma(b3, h2, b2);
  r3 := fma(r2, g, r1);
  r5 := fma(b6, h4, r3);
  r6 := fma(b8, h2, b5);
  r := fma(r6, h3, r5);
  o1 := fma(d1, h2, d0);
  o3 := fma(d2, g, o1);
  o := fma(d4, h4, o3);
  i1 := fma(f1, h2, f0);
  i := fma(f2, h3, i1);
  y1 := fma(r, h3, p);
  y2 := fma(o, h4, y1);
  y := fma(i, h5, y2);''')
GE=defs('ge','The constants of `serG`.',['m','t'],[('two',Fr(2)),('three',Fr(3)),('one',Fr(1)),
 ('a1',F(1,0)),('a2',F(2,0)),('a3',F(3,0)),('b0',F(0,1)),('b1',F(1,1)),('b2',F(2,1)),('b5',F(0,2))],
'''om := one + m;
  c1 := one - m;
  h := fma(m, m, c1);
  t2 := t * t;
  ha := three * h;
  a := ha * t2;
  e1 := two - m;
  tm := two * m;
  e2 := one - tm;
  e3 := e1 * e2;
  e4 := e3 * om;
  t3 := t2 * t;
  c := e4 * t3;
  g := a * a;
  p1 := fma(a2, a, a1);
  p2 := fma(a3, g, p1);
  p := p2 * a;
  r1 := fma(b1, a, b0);
  r2 := fma(b2, g, r1);
  r := fma(b5, c, r2);
  y := fma(r, c, p);''')
head='''/-
Generated by tools/gen/ellint/gen_ellint3_ser64.py.

@DOC@
-/
module

public import Mathri.Special.F64.SLK
public import Mathri.Special.Real.EllSerP
import Mathri.IR.SL.Sound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Real.EllSer FloatLib.Floats intervalIntegral Set

'''
foot='''end Mathri.Special.Ellint3.F64
'''
srcQ=sp+size('serQ','abcd',Xp,2,3,'3 / 2 ^ 14')+f'''theorem serQ_le {{N m β T : ℝ}} (hN : N ≤ 1) (hNm : N ^ 2 ≤ m) (m1 : m ≤ 1) (hβ : β = (1 + m + 2 * N) / 5) (T0 : 0 ≤ T) (T1 : T ≤ {fr(T0)}) :
    LeL [eE2 N m β * T ^ 2, eE3 N m β * T ^ 3, eE4 N m β * T ^ 4, eE5 N m β * T ^ 5] {Xp} := by
  obtain ⟨a, b, c, d⟩ := eE_le hN hNm m1 hβ
  have key : ∀ {{k K : ℝ}} (n : ℕ), |k| ≤ K → |k * T ^ n| ≤ K * ({fr(T0)}) ^ n := fun n hk => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg T0 n)]
    exact mul_le_mul hk (pow_le_pow_left₀ T0 T1 n) (pow_nonneg T0 n) ((abs_nonneg _).trans hk)
  exact ⟨(key 2 a).trans (by norm_num), (key 3 b).trans (by norm_num), (key 4 c).trans (by norm_num), (key 5 d).trans (by norm_num), trivial⟩

'''
srcG=sf+size('serG','ab',Xf,0,1,'22 / 2 ^ 21')+f'''theorem serG_le {{m t : ℝ}} (m0 : 0 ≤ m) (m1 : m ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ {fr(T0)}) :
    LeL [(1 - m + m ^ 2) / 3 * t ^ 2, (2 - m) * (1 - 2 * m) * (1 + m) / 27 * t ^ 3] {Xf} := by
  have key : ∀ {{k K : ℝ}} (n : ℕ), |k| ≤ K → |k * t ^ n| ≤ K * ({fr(T0)}) ^ n := fun n hk => by
    rw [abs_mul, abs_of_nonneg (pow_nonneg t0 n)]
    exact mul_le_mul hk (pow_le_pow_left₀ t0 t1 n) (pow_nonneg t0 n) ((abs_nonneg _).trans hk)
  have a : |(1 - m + m ^ 2) / 3| ≤ 1 / 3 := by rw [abs_le]; constructor <;> nlinarith only [m0, m1]
  have b : |(2 - m) * (1 - 2 * m) * (1 + m) / 27| ≤ 2 / 27 := by
    have h1 : |1 - 2 * m| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [m0, m1]
    have h2 : 0 ≤ (2 - m) * (1 + m) ∧ (2 - m) * (1 + m) ≤ 9 / 4 := by constructor <;> nlinarith only [m0, m1, sq_nonneg (m - 1 / 2)]
    rw [abs_le]
    constructor <;> nlinarith only [m0, m1, mul_nonneg m0 (sub_nonneg.2 m1), mul_nonneg (mul_nonneg m0 (sub_nonneg.2 m1)) m0]
  exact ⟨(key 2 a).trans (by norm_num), (key 3 b).trans (by norm_num), trivial⟩

'''
srcQ+=QE+f'''/-- The arguments: `t ≤ 1/290` within `2^-58`, `m` within `2^-52`, `N` within `2^-49`. -/
def qAV : List SL.AV := [absAV (2 ^ 256 / 290 + 1) (2 ^ 198), absAV (2 ^ 256) (2 ^ 204), absAV (2 ^ 256) (2 ^ 207)]

def qe (b : Bool) (t m n : Binary64) : Binary64 := kRun (if b then qeOps else qeOpsN) qeC [t, m, n]

private theorem qe_ok (b : Bool) : kOK (if b then qeOps else qeOpsN) qeC (2 ^ 203) qAV (2 ^ 199) = true := by
  cases b <;> decide +kernel

theorem qe_spec (b : Bool) {{t m n : Binary64}} {{T M N β : ℝ}} (ft : Fin64 t) (fm : Fin64 m) (fn : Fin64 n) (t0 : 0 ≤ T) (t1 : T ≤ 1 / 290)
    (et : |val t - T| ≤ 1 / 2 ^ 58) (em : |val m - M| ≤ 1 / 2 ^ 52) (en : |val n - N| ≤ 1 / 2 ^ 49) (hN : |N| ≤ 1) (m0 : 0 ≤ M) (m1 : M ≤ 1)
    (hβ : β = (1 + M + 2 * N) / 5) :
    Fin64 (qe b t m n) ∧ |val (qe b t m n) - (3 * itM [eE2 N M β * (5 * T) ^ 2, eE3 N M β * (5 * T) ^ 3, eE4 N M β * (5 * T) ^ 4,
      eE5 N M β * (5 * T) ^ 5] 2 serQ - 1)| ≤ 1 / 2 ^ 57 := by
  have g : SL.Goods 1 qAV [t, m, n] [T, M, N] := by
    refine ⟨absAV_good ft ?_ ?_, absAV_good fm ?_ ?_, absAV_good fn ?_ ?_, trivial⟩
    · rw [abs_of_nonneg t0]; exact t1.trans (by norm_num)
    · exact et.trans (by norm_num)
    · rw [abs_of_nonneg m0]; exact m1.trans (by norm_num)
    · exact em.trans (by norm_num)
    · exact hN.trans (by norm_num)
    · exact en.trans (by norm_num)
  obtain ⟨f, e⟩ := kRun_spec (qe_ok b) g
  refine ⟨f, ?_⟩
  rw [show ((2 ^ 199 : ℕ) : ℝ) / 2 ^ 256 = 1 / 2 ^ 57 by norm_num] at e
  refine le_trans (le_of_eq ?_) e
  congr 2
  rw [hβ, qe_id]
  simp only [itM, serQ, mon, eE2, eE3, eE4, eE5, eS2, eS3]
  push_cast
  ring

'''
srcG+=GE+f'''/-- The arguments: `t ≤ 1/174` within `2^-57`, `m` within `2^-52`. -/
def gAV : List SL.AV := [absAV (2 ^ 256 / 174 + 1) (2 ^ 199), absAV (2 ^ 256) (2 ^ 204)]

def ge (b : Bool) (t m : Binary64) : Binary64 := kRun (if b then geOps else geOpsN) geC [t, m]

private theorem ge_ok (b : Bool) : kOK (if b then geOps else geOpsN) geC (2 ^ 203) gAV (2 ^ 194) = true := by
  cases b <;> decide +kernel

theorem ge_spec (b : Bool) {{t m : Binary64}} {{T M : ℝ}} (ft : Fin64 t) (fm : Fin64 m) (t0 : 0 ≤ T) (t1 : T ≤ 1 / 174)
    (et : |val t - T| ≤ 1 / 2 ^ 57) (em : |val m - M| ≤ 1 / 2 ^ 52) (m0 : 0 ≤ M) (m1 : M ≤ 1) :
    Fin64 (ge b t m) ∧ |val (ge b t m) - (itM [(1 - M + M ^ 2) / 3 * (3 * T) ^ 2, (2 - M) * (1 - 2 * M) * (1 + M) / 27 * (3 * T) ^ 3] 0 serG - 1)| ≤ 1 / 2 ^ 62 := by
  have g : SL.Goods 1 gAV [t, m] [T, M] := by
    refine ⟨absAV_good ft ?_ ?_, absAV_good fm ?_ ?_, trivial⟩
    · rw [abs_of_nonneg t0]; exact t1.trans (by norm_num)
    · exact et.trans (by norm_num)
    · rw [abs_of_nonneg m0]; exact m1.trans (by norm_num)
    · exact em.trans (by norm_num)
  obtain ⟨f, e⟩ := kRun_spec (ge_ok b) g
  refine ⟨f, ?_⟩
  rw [show ((2 ^ 194 : ℕ) : ℝ) / 2 ^ 256 = 1 / 2 ^ 62 by norm_num] at e
  refine le_trans (le_of_eq ?_) e
  congr 2
  rw [ge_id]
  simp only [itM, serG, mon]
  push_cast
  ring

'''
docG='''What the halvings of the binary64 `ellint_3` leave of the first kind, for `σ/A ≤ 1/58`: its series (`Mathri.Real.F_end`) with its truncation
error (`serG_err`), and a double kernel of it, with FMA (`b`) or without, less its leading 1: `ge` of a third of `t` and of `m` (`ge_spec`).'''
docQ='''What the halvings of the binary64 `ellint_3` leave of the third kind, for `σ/A ≤ 1/58`: its series (`Mathri.Real.X_end`) with its truncation
error (`serQ_err`), and a double kernel of it, with FMA (`b`) or without, less its leading 1: `qe` of a fifth of `T`, of `m` and of `N`, times
3 (`qe_spec`). The first kind is in `Mathri.Special.Ellint3.F64.SerF`.'''
IMP='public import Mathri.Special.F64.SLK\npublic import Mathri.Special.Real.EllSerP\n'
assert IMP in head
for f,src in (('SerF',head.replace('@DOC@',docG)+srcG+foot),('Ser',head.replace('@DOC@',docQ).replace(IMP,'public import Mathri.Special.Ellint3.F64.SerF\n')+srcQ+foot)):
    open(f'Mathri/Special/Ellint3/F64/{f}.lean','w',encoding='utf8',newline='\n').write(src)
