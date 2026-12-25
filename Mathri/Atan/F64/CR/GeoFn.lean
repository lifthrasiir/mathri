/-
The correctly rounded binary64 `asin`, `acos` and `atan` with FMA on cells of `x²` (docs/atan.md, "Cells of x²"),
with no division and no square root: the kernels of `asin_p0` and `acos_p0` (`Mathri.Atan.Geo.fn`) with one
coefficient more, in two parts, and a rounding test:

    if lo ≤ |x| < 1 - 2^-9
      t = fma(x, x, -w),  q = c_1 + c_2·t + … + c_9·t^8,  m = x·t,  s + pl = x·c_0
      asin   L = fma(m, q, pl)                              e = fma(|L|, K1, |s|·K0)
      acos   s' + se = C - s,  L = fma(-m, q, (se - pl) + Cl)   e = fma(|L|, K1, K0)
      s + L, if s + (L - e) = s + (L + e), else slow(x)
    else slow(x)

`atan` is as `asin`, on `2^-27 ≤ |x| < 255` and a table of 256 rows. The error of `s + L` is at most about `6·2^-53·|L|` (`Mathri.Atan.Geo.geo_real`), so the test allows for it a
multiple of `|L|`, and fails for few inputs. It runs after the result, in the shadow of a predicted branch.
-/
module

public import Mathri.Atan.F64.Geo.Fn
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-! ## The operations -/

def ops9 : List SL.Op := sl% [x, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] {
  t := fma(x, x, -w);
  t2 := t * t;
  t4 := t2 * t2;
  b := fma(t, c8, c7);
  a := fma(t2, c9, b);
  c := fma(t, c6, c5);
  h := fma(t2, a, c);
  d := fma(t, c4, c3);
  e := fma(t, c2, c1);
  l := fma(t2, d, e);
  q := fma(t4, h, l);
  m := x * t;
  (p, pl) := x * c0;
  r := fma(m, q, pl); }

def ops9c : List SL.Op := sl% [x, w, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] {
  t := fma(x, x, -w);
  t2 := t * t;
  t4 := t2 * t2;
  b := fma(t, c8, c7);
  a := fma(t2, c9, b);
  c := fma(t, c6, c5);
  h := fma(t2, a, c);
  d := fma(t, c4, c3);
  e := fma(t, c2, c1);
  l := fma(t2, d, e);
  q := fma(t4, h, l);
  m := x * t;
  (p, pl) := x * c0;
  (s, se) := 0x3ff921fb54442d18 + -p;
  f := se - pl;
  g := f + 0x3c91a62633145c07;
  r := fma(-m, q, g); }

/-- The operations after `t`. -/
def mid9 : List SL.Op := ops9.drop 1
def mid9c : List SL.Op := ops9c.drop 1

/-- The columns: 8 words of a row in one table, 3 of 4 in another. -/
def cols9 (T U : List (BitVec 64)) : List Col :=
  [(T, 3, 0), (T, 3, 1), (T, 3, 2), (T, 3, 3), (T, 3, 4), (T, 3, 5), (T, 3, 6), (T, 3, 7),
    (U, 2, 0), (U, 2, 1), (U, 2, 2)]

/-! ## The model -/

/-- `|a|`, by its word. -/
def absW64 (a : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 a &&& 0x7fffffffffffffff#64).toNat

/-- `K1 = 7.25·2^-53`, and `2^-60` (`asin`) or `2^-61` (`acos`). -/
def wK1 : ℕ := 0x3ccd000000000000
def wK0 : ℕ := 0x3c30000000000000
def wK0c : ℕ := 0x3c20000000000000

/-- What the test allows. -/
def tolF (co : Bool) (s L : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (absW64 L) (d64 wK1) (if co then d64 wK0c else absW64 s * d64 wK0)

/-- The result, when the test accepts it. -/
def tryF (co : Bool) (s L z : Binary64) : Binary64 :=
  if bits64 (s + (L - tolF co s L)) = bits64 (s + (L + tolF co s L)) then s + L else z

/-- The places of `s` and `L` among the values of the kernel. -/
def iS (co : Bool) : ℕ := if co then 4 else 2

/-- `asin` (`co = false`) or `acos`; `atan` with `co` and `asn` false. -/
def crF (co : Bool) (lo hi : BitVec 64) (cs : List Col) (slow : Binary64 → Binary64) (x : Binary64)
    (asn : Bool := true) : Binary64 :=
  let vs := SL.run (if co then ops9c else ops9) (inputs asn cs x)
  quickShellF lo hi (fun _ => tryF co (vs.getD (iS co) (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow x)) slow x

/-! ## The program -/

section
variable {Γ : List Ty}

def absIR (a : Exp Γ .f64) : Exp Γ .f64 := .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-- The test on `s` and `L`, around `x`. -/
def tryIR (co : Bool) (s L x : Var Γ .f64) (slow : Fn1D) (cold : String) : Exp Γ .f64 :=
  -- [y, …], then [e, y, …]
  .note (.rem "\nRounding test: y = s + L if s + (L - e) and s + (L + e) are the same number, with e a
      multiple of |L| and a small part of |s| (acos: a constant); else the slow path.") <|
  .let_ "y" (.add64 (.var s) (.var L))
  (.let_ "e" (.fma64 (absIR (.var L.succ)) (.f64 wK1)
      (if co then .f64 wK0c else .mul64 (absIR (.var s.succ)) (.f64 wK0)))
  (.ite (.expect (.eq
      (.bits64 (.add64 (.var s.succ.succ) (.sub64 (.var L.succ.succ) (v# 0))))
      (.bits64 (.add64 (.var s.succ.succ) (.add64 (.var L.succ.succ) (v# 0))))) true)
    (v# 1) (slow.cold cold (.var x.succ.succ))))

/-- The `i`-th latest of `n + 1 + i` values. -/
def nth (n : ℕ) : (i : ℕ) → Var (SL.Ctx Γ (n + 1 + i)) .f64
  | 0 => .zero
  | i + 1 => .succ (nth n i)

end

/-- The kernel and its test. -/
def crKerIR (asn co : Bool) (T U : List (BitVec 64)) (slow : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  match co with
  | false => kerIR asn (cols9 T U) ops9
    (tryIR (Γ := SL.Ctx [.u32, .f64, .f64] 27) false (nth 24 2) (nth 26 0) (nth 0 26) slow cold)
  | true => kerIR asn (cols9 T U) ops9c
    (tryIR (Γ := SL.Ctx [.u32, .f64, .f64] 31) true (nth 26 4) (nth 30 0) (nth 0 30) slow cold)

/-- `asin` or `acos`, or `atan`. -/
def crFn (co : Bool) (lo hi : BitVec 64) (T U : List (BitVec 64)) (slow : Fn1D) (cold name : String)
    (asn : Bool := true) : Fn1D :=
  ⟨name, .note (.rem "The first stage in the range of its table; every other x takes the slow path.") <|
   .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (hi - lo))) true) (crKerIR asn co T U slow cold) (slow.cold cold (v# 0))⟩

/-! ## The program computes the model -/

theorem tryIR_eval {Γ : List Ty} (co : Bool) (s L x : Var Γ .f64) (slow : Fn1D) (cold : String) (ρ : Env Γ) :
    (tryIR co s L x slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tryF co (ρ.get s) (ρ.get L) (slow.run (ρ.get x)) := by
  unfold tryIR tryF tolF absIR absW64
  cases co
  · simp only [Exp.evalP, Env.get, Bool.false_eq_true, ↓reduceIte, Fn1D.cold_eval, decide_eq_true_eq]
  · simp only [Exp.evalP, Env.get, ↓reduceIte, Fn1D.cold_eval, decide_eq_true_eq]

theorem nth_get {Γ : List Ty} (n : ℕ) : ∀ (i : ℕ) (ρ : Env (SL.Ctx Γ (n + 1 + i))),
    ρ.get (nth n i) = (SL.vals (n + 1 + i) ρ).getD i (SL.word 0)
  | 0, .cons _ _ => rfl
  | i + 1, .cons _ ρ => nth_get n i ρ

private theorem try27 {Γ : List Ty} (co : Bool) (slow : Fn1D) (cold : String)
    (σ : Env (SL.Ctx Γ 27)) {vs : List Binary64} (h : SL.vals 27 σ = vs) :
    (tryIR (Γ := SL.Ctx Γ 27) co (nth 24 2) (nth 26 0) (nth 0 26) slow cold).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) σ =
        tryF co (vs.getD 2 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.run (vs.getD 26 (SL.word 0))) := by
  rw [tryIR_eval, ← h]
  exact congr (congrArg₂ (tryF co) (nth_get 24 2 σ) (nth_get 26 0 σ)) (congrArg slow.run (nth_get 0 26 σ))

private theorem try31 {Γ : List Ty} (co : Bool) (slow : Fn1D) (cold : String)
    (σ : Env (SL.Ctx Γ 31)) {vs : List Binary64} (h : SL.vals 31 σ = vs) :
    (tryIR (Γ := SL.Ctx Γ 31) co (nth 26 4) (nth 30 0) (nth 0 30) slow cold).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) σ =
        tryF co (vs.getD 4 (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.run (vs.getD 30 (SL.word 0))) := by
  rw [tryIR_eval, ← h]
  exact congr (congrArg₂ (tryF co) (nth_get 26 4 σ) (nth_get 30 0 σ)) (congrArg slow.run (nth_get 0 30 σ))

private theorem crKerIR_eval (asn co : Bool) (T U : List (BitVec 64)) (slow : Fn1D) (cold : String) (x : Binary64) :
    (crKerIR asn co T U slow cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (let vs := SL.run (if co then ops9c else ops9) (inputs asn (cols9 T U) x)
       tryF co (vs.getD (iS co) (SL.word 0)) (vs.getD 0 (SL.word 0)) (slow.run x)) := by
  cases co
  · obtain ⟨τ, h1, h2⟩ := kerIR_eval (asn := asn) (cs := cols9 T U) (os := ops9)
      (tryIR (Γ := SL.Ctx [.u32, .f64, .f64] 27) false (nth 24 2) (nth 26 0) (nth 0 26) slow cold) x
    exact h1.trans (try27 _ slow cold _ ((SL.vals_runEnv ops9 _ τ).trans (congrArg (SL.run ops9) h2)))
  · obtain ⟨τ, h1, h2⟩ := kerIR_eval (asn := asn) (cs := cols9 T U) (os := ops9c)
      (tryIR (Γ := SL.Ctx [.u32, .f64, .f64] 31) true (nth 26 4) (nth 30 0) (nth 0 30) slow cold) x
    exact h1.trans (try31 _ slow cold _ ((SL.vals_runEnv ops9c _ τ).trans (congrArg (SL.run ops9c) h2)))

/-- **The program computes the model.** -/
theorem crFn_run (co : Bool) (lo hi : BitVec 64) (T U : List (BitVec 64)) (slow : Fn1D) (cold name : String)
    (x : Binary64) (asn : Bool := true) :
    (crFn co lo hi T U slow cold name asn).run x = crF co lo hi (cols9 T U) slow.run x asn := by
  have h := crKerIR_eval asn co T U slow cold x
  have h' := slow.cold_eval cold (v# 0) (Env.cons x .nil)
  unfold crFn crF quickShellF
  rw [Fn1D.run, Exp.eval]
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [h, h']
  rfl

end Mathri.Atan.Geo
