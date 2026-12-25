/-
The correctly rounded binary64 `asin`, `acos` and `atan` on cells of `x²` without FMA: the first stage and the test of
`Mathri.Atan.F64.CR.GeoFn` on the same table, with `t` and `x·c_0` from the halves `xh`, `xl` of `x`, as in
`Mathri.Atan.F64.NoFma.GeoSpec`:

    t = (xh·xh - w) + xl·(x + xh),  q = c_1 + … + c_9·t^8,  r = (x·t)·q
    asin   s = xh·c_0,  L = xl·c_0 + r                          e = |L|·K1 + |s|·K0
    acos   s + se = C - xh·c_0,  L = (se - xl·c_0) + (Cl - r)   e = |L|·K1 + K0
    s + L, if s + (L - e) = s + (L + e), else slow(x)

`atan` is as `asin`.
-/
module

public import Mathri.Atan.F64.NoFma.GeoFn
public import Mathri.Atan.F64.CR.GeoFn

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats

/-! ## The operations -/

def ops9n : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] {
  xl := x - xh;
  sx := x + xh;
  a0 := xh * xh;
  b0 := a0 - w;
  g0 := xl * sx;
  t := b0 + g0;
  p := xh * c0;
  pl := xl * c0;
  t2 := t * t;
  t4 := t2 * t2;
  b1 := t * c8;
  b := b1 + c7;
  a1 := t2 * b;
  a2 := t4 * c9;
  a := a2 + a1;
  c1a := t * c6;
  c := c1a + c5;
  h := a + c;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  f := pl + r; }

def ops9nc : List SL.Op := sl% [x, xh, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] {
  xl := x - xh;
  sx := x + xh;
  a0 := xh * xh;
  b0 := a0 - w;
  g0 := xl * sx;
  t := b0 + g0;
  p := xh * c0;
  pl := xl * c0;
  t2 := t * t;
  t4 := t2 * t2;
  b1 := t * c8;
  b := b1 + c7;
  a1 := t2 * b;
  a2 := t4 * c9;
  a := a2 + a1;
  c1a := t * c6;
  c := c1a + c5;
  h := a + c;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  (s, se) := 0x3ff921fb54442d18 + -p;
  g := 0x3c91a62633145c07 - r;
  g1 := se - pl;
  f := g1 + g; }

/-- The operations after `t`, `p` and `pl`. -/
def mid9n : List SL.Op := sl% [x, p, pl, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, t] {
  t2 := t * t;
  t4 := t2 * t2;
  b1 := t * c8;
  b := b1 + c7;
  a1 := t2 * b;
  a2 := t4 * c9;
  a := a2 + a1;
  c1a := t * c6;
  c := c1a + c5;
  h := a + c;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  f := pl + r; }

def mid9nc : List SL.Op := sl% [x, p, pl, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, t] {
  t2 := t * t;
  t4 := t2 * t2;
  b1 := t * c8;
  b := b1 + c7;
  a1 := t2 * b;
  a2 := t4 * c9;
  a := a2 + a1;
  c1a := t * c6;
  c := c1a + c5;
  h := a + c;
  d1 := t * c4;
  d := d1 + c3;
  e1 := t * c2;
  e := e1 + c1;
  l1 := t2 * d;
  l := l1 + e;
  q1 := t4 * h;
  q := q1 + l;
  m := x * t;
  r := m * q;
  (s, se) := 0x3ff921fb54442d18 + -p;
  g := 0x3c91a62633145c07 - r;
  g1 := se - pl;
  f := g1 + g; }

/-! ## The model -/

/-- `K1 = 11·2^-53`. -/
def wK1n : ℕ := 0x3cd6000000000000

/-- What the test allows. -/
def tolN (co : Bool) (s L : Binary64) : Binary64 :=
  absW64 L * d64 wK1n + (if co then d64 wK0c else absW64 s * d64 wK0)

/-- The result, when the test accepts it. -/
def tryN (co : Bool) (s L z : Binary64) : Binary64 :=
  if bits64 (s + (L - tolN co s L)) = bits64 (s + (L + tolN co s L)) then s + L else z

/-- The place of `s` among the values of the kernel. -/
def iSn (co : Bool) : ℕ := if co then 4 else 22

/-- `asin` (`co = false`) or `acos`; `atan` with `co` and `asn` false. -/
def crNF (co : Bool) (lo hi : BitVec 64) (cs : List Col) (slow : Binary64 → Binary64) (x : Binary64)
    (asn : Bool := true) : Binary64 :=
  let vs := SL.run (if co then ops9nc else ops9n) (inputsN asn cs x)
  quickShellF lo hi (fun _ => tryN co (vs.getD (iSn co) (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow x)) slow x

/-! ## The program -/

/-- The test on `s` and `L`, around `x`. -/
def tryNIR {Γ : List Ty} (co : Bool) (s L x : Var Γ .f64) (slow : Fn1D) (cold : String) : Exp Γ .f64 :=
  -- [y, …], then [e, y, …]
  .note (.rem "\nRounding test: y = s + L if s + (L - e) and s + (L + e) are the same number, with e a
      multiple of |L| and a small part of |s| (acos: a constant); else the slow path.") <|
  .let_ "y" (.add64 (.var s) (.var L))
  (.let_ "e" (.add64 (.mul64 (absIR (.var L.succ)) (.f64 wK1n))
      (if co then .f64 wK0c else .mul64 (absIR (.var s.succ)) (.f64 wK0)))
  (.ite (.expect (.eq
      (.bits64 (.add64 (.var s.succ.succ) (.sub64 (.var L.succ.succ) (v# 0))))
      (.bits64 (.add64 (.var s.succ.succ) (.add64 (.var L.succ.succ) (v# 0))))) true)
    (v# 1) (slow.cold cold (.var x.succ.succ))))

/-- The kernel and its test. -/
def crKerNIR (asn co : Bool) (T U : List (BitVec 64)) (slow : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  match co with
  | false => kerNIR asn (cols9 T U) ops9n
    (tryNIR (Γ := SL.Ctx [.u32, .f64, .f64] 42) false (nth 19 22) (nth 41 0) (nth 0 41) slow cold)
  | true => kerNIR asn (cols9 T U) ops9nc
    (tryNIR (Γ := SL.Ctx [.u32, .f64, .f64] 46) true (nth 41 4) (nth 45 0) (nth 0 45) slow cold)

/-- `asin` or `acos`, or `atan`. -/
def crFnN (co : Bool) (lo hi : BitVec 64) (T U : List (BitVec 64)) (slow : Fn1D) (cold name : String)
    (asn : Bool := true) : Fn1D :=
  ⟨name, .note (.rem "The first stage in the range of its table; every other x takes the slow path.") <|
   .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (hi - lo))) true) (crKerNIR asn co T U slow cold) (slow.cold cold (v# 0))⟩

/-! ## The program computes the model -/

theorem tryNIR_eval {Γ : List Ty} (co : Bool) (s L x : Var Γ .f64) (slow : Fn1D) (cold : String) (ρ : Env Γ) :
    (tryNIR co s L x slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tryN co (ρ.get s) (ρ.get L) (slow.run (ρ.get x)) := by
  unfold tryNIR tryN tolN absIR absW64
  cases co
  · simp only [Exp.evalP, Env.get, Bool.false_eq_true, ↓reduceIte, Fn1D.cold_eval, decide_eq_true_eq]
  · simp only [Exp.evalP, Env.get, ↓reduceIte, Fn1D.cold_eval, decide_eq_true_eq]

private theorem try42 {Γ : List Ty} (co : Bool) (slow : Fn1D) (cold : String)
    (σ : Env (SL.Ctx Γ 42)) {vs : List Binary64} (h : SL.vals 42 σ = vs) :
    (tryNIR (Γ := SL.Ctx Γ 42) co (nth 19 22) (nth 41 0) (nth 0 41) slow cold).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) σ =
        tryN co (vs.getD 22 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.run (vs.getD 41 (SL.word 0))) := by
  rw [tryNIR_eval, ← h]
  exact congr (congrArg₂ (tryN co) (nth_get 19 22 σ) (nth_get 41 0 σ)) (congrArg slow.run (nth_get 0 41 σ))

private theorem try46 {Γ : List Ty} (co : Bool) (slow : Fn1D) (cold : String)
    (σ : Env (SL.Ctx Γ 46)) {vs : List Binary64} (h : SL.vals 46 σ = vs) :
    (tryNIR (Γ := SL.Ctx Γ 46) co (nth 41 4) (nth 45 0) (nth 0 45) slow cold).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) σ =
        tryN co (vs.getD 4 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.run (vs.getD 45 (SL.word 0))) := by
  rw [tryNIR_eval, ← h]
  exact congr (congrArg₂ (tryN co) (nth_get 41 4 σ) (nth_get 45 0 σ)) (congrArg slow.run (nth_get 0 45 σ))

private theorem crKerNIR_eval (asn co : Bool) (T U : List (BitVec 64)) (slow : Fn1D) (cold : String) (x : Binary64) :
    (crKerNIR asn co T U slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (let vs := SL.run (if co then ops9nc else ops9n) (inputsN asn (cols9 T U) x)
       tryN co (vs.getD (iSn co) (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.run x)) := by
  cases co
  · obtain ⟨τ, h1, h2⟩ := kerNIR_eval (asn := asn) (cs := cols9 T U) (os := ops9n)
      (tryNIR (Γ := SL.Ctx [.u32, .f64, .f64] 42) false (nth 19 22) (nth 41 0) (nth 0 41) slow cold) x
    exact h1.trans (try42 _ slow cold _ ((SL.vals_runEnv ops9n _ τ).trans (congrArg (SL.run ops9n) h2)))
  · obtain ⟨τ, h1, h2⟩ := kerNIR_eval (asn := asn) (cs := cols9 T U) (os := ops9nc)
      (tryNIR (Γ := SL.Ctx [.u32, .f64, .f64] 46) true (nth 41 4) (nth 45 0) (nth 0 45) slow cold) x
    exact h1.trans (try46 _ slow cold _ ((SL.vals_runEnv ops9nc _ τ).trans (congrArg (SL.run ops9nc) h2)))

/-- **The program computes the model.** -/
theorem crFnN_run (co : Bool) (lo hi : BitVec 64) (T U : List (BitVec 64)) (slow : Fn1D) (cold name : String)
    (x : Binary64) (asn : Bool := true) :
    (crFnN co lo hi T U slow cold name asn).run x = crNF co lo hi (cols9 T U) slow.run x asn := by
  have h := crKerNIR_eval asn co T U slow cold x
  have h' := slow.cold_eval cold (v# 0) (Env.cons x .nil)
  unfold crFnN crNF quickShellF
  rw [Fn1D.run, Exp.eval]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [h, h']
  rfl

end Mathri.Atan.Geo
