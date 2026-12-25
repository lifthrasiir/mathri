/-
What the complex functions share: a complex argument or result as a pair of floats, the promises
on a result, and calls of the certified real functions.

A complex function is a MathriIR program that takes the parts of its arguments and returns the pair
`(re, im)` (`Mathri.IR.Fn2I`, `Mathri.IR.Fn2DI`; `Fn4I`, `Fn4DI`, `Fn3NI`, `Fn3NDI` here for two complex arguments, or
one and an integer). It calls the correctly rounded real functions (`call1`, `call2`), whose own
theorems it stands on: a program is a function of the real programs it calls, given by their
certified structures, so that the same theorem holds of the programs with FMA and without.

Accuracy is stated in one of two ways, by family:

* `CClose32`, `CClose64`: **componentwise**, each part within `2^p` ulp of the part of the exact result;
* `NClose32`, `NClose64`: **normwise**, `|w - f(z)| ≤ 2^p ulp(|f(z)|)`: the error of either part is
  bounded in ulps of the larger one, so a part much smaller than the other may lose its accuracy.

In both, a part beyond the largest finite value may be the infinity of its sign.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F32.EFT
public import Mathri.F64.Special
public import Mathri.F64.Result
public import Mathri.F64.EFT
public import Mathri.F64.Cvt
public import Mathri.IR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- A function of two complex binary32 arguments `(xr, xi, yr, yi) ↦ (re, im)`; the body sees `yi`
as `v# 0` and `xr` as `v# 3`. -/
structure Fn4I where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f32, .f32, .f32, .f32] (.tup [.f32, .f32])

def Fn4I.run (f : Fn4I) (a b c d : Binary32) : Binary32 × Binary32 :=
  let r := f.body.eval (.cons d (.cons c (.cons b (.cons a .nil))))
  (r.1, r.2.1)

/-- As `Fn4I`, binary64. -/
structure Fn4DI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])

def Fn4DI.run (f : Fn4DI) (a b c d : Binary64) : Binary64 × Binary64 :=
  let r := f.body.eval (.cons d (.cons c (.cons b (.cons a .nil))))
  (r.1, r.2.1)

/-- A function of a complex binary32 and a 64-bit integer, `(x, y, n) ↦ (re, im)`; the body sees the
integer's word as `v# 0`, `y` as `v# 1` and `x` as `v# 2`. -/
structure Fn3NI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.u64, .f32, .f32] (.tup [.f32, .f32])

def Fn3NI.run (f : Fn3NI) (x y : Binary32) (n : BitVec 64) : Binary32 × Binary32 :=
  let r := f.body.eval (.cons n (.cons y (.cons x .nil)))
  (r.1, r.2.1)

/-- As `Fn3NI`, binary64. -/
structure Fn3NDI where
  /-- C identifier of the function. -/
  name : String
  body : Exp [.u64, .f64, .f64] (.tup [.f64, .f64])

def Fn3NDI.run (f : Fn3NDI) (x y : Binary64) (n : BitVec 64) : Binary64 × Binary64 :=
  let r := f.body.eval (.cons n (.cons y (.cons x .nil)))
  (r.1, r.2.1)

/-- A call of a real binary64 function of one argument. -/
def call1 {Γ : List Ty} (f : Fn1D) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call f.name .dontCare f.body (.tcons a .tnil)

/-- A call of a real binary64 function of two arguments. -/
def call2 {Γ : List Ty} (f : Fn2D) (a b : Exp Γ .f64) : Exp Γ .f64 :=
  .call f.name .dontCare f.body (.tcons a (.tcons b .tnil))

theorem call1_eval {Γ : List Ty} (f : Fn1D) (a : Exp Γ .f64) (ρ : Env Γ) :
    (call1 f a).eval ρ = f.run (a.eval ρ) := rfl

theorem call2_eval {Γ : List Ty} (f : Fn2D) (a b : Exp Γ .f64) (ρ : Env Γ) :
    (call2 f a b).eval ρ = f.run (a.eval ρ) (b.eval ρ) := rfl

/-- The pair `(re, im)`. -/
def pairE {Γ : List Ty} {t : Ty} (a b : Exp Γ t) : Exp Γ (.tup [t, t]) := .tcons a (.tcons b .tnil)

end Mathri.IR

namespace Mathri.Complex

open FloatLib.Floats Formats.BinaryInterchange

/-! ## Pairs of floats as complex numbers -/

/-- The complex number of a pair of finite binary32 values. -/
noncomputable def c32 (w : Binary32 × Binary32) : ℂ := ⟨F32.val w.1, F32.val w.2⟩

/-- The complex number of a pair of finite binary64 values. -/
noncomputable def c64 (w : Binary64 × Binary64) : ℂ := ⟨F64.val w.1, F64.val w.2⟩

def NaN32 (x : Binary32) : Prop := ExecFloat.Binary.isNaN x = true
def NaN64 (x : Binary64) : Prop := ExecFloat.Binary.isNaN x = true
def Inf32 (x : Binary32) : Prop := x = F32.inf32 ∨ x = F32.ninf32
def Inf64 (x : Binary64) : Prop := x = F64.inf64 ∨ x = F64.ninf64

/-! ## The accuracy of a part -/

/-- The largest finite binary32 value. -/
def max32 : ℝ := 340282346638528859811704183484516925440

/-- `±∞` in binary32, with the sign of `r`. -/
noncomputable def infOf32 (r : ℝ) : Binary32 :=
  ExecFloat.Binary.ofNatBits (if r < 0 then 0xff800000 else 0x7f800000)

/-- Within `2^p` binary32 ulp of a real result, or `±∞` where a value within `2^p` ulp of it lies
beyond the largest finite value (`Mathri.F64.Close64` for binary64). -/
def Close32 (z : Binary32) (r : ℝ) (p : ℤ) : Prop :=
  (F32.Fin32 z ∧ |F32.val z - r| ≤ 2 ^ p * F32.ulp r) ∨
    (z = infOf32 r ∧ max32 < |r| + 2 ^ p * F32.ulp r)

/-- Componentwise: each part within `2^p` binary32 ulp. -/
def CClose32 (w : Binary32 × Binary32) (v : ℂ) (p : ℤ) : Prop :=
  Close32 w.1 v.re p ∧ Close32 w.2 v.im p

/-- Componentwise: each part within `2^p` binary64 ulp. -/
def CClose64 (w : Binary64 × Binary64) (v : ℂ) (p : ℤ) : Prop :=
  F64.Close64 w.1 v.re p ∧ F64.Close64 w.2 v.im p

/-- Normwise: within `2^p` binary32 ulp of `|v|`, or, where a value that close has a part beyond
the largest finite value, a result with an infinite part. -/
def NClose32 (w : Binary32 × Binary32) (v : ℂ) (p : ℤ) : Prop :=
  (F32.Fin32 w.1 ∧ F32.Fin32 w.2 ∧ ‖c32 w - v‖ ≤ 2 ^ p * F32.ulp ‖v‖) ∨
    ((Inf32 w.1 ∨ Inf32 w.2) ∧ max32 < ‖v‖ + 2 ^ p * F32.ulp ‖v‖)

/-- Normwise: within `2^p` binary64 ulp of `|v|`, or, where a value that close has a part beyond
the largest finite value, a result with an infinite part. -/
def NClose64 (w : Binary64 × Binary64) (v : ℂ) (p : ℤ) : Prop :=
  (F64.Fin64 w.1 ∧ F64.Fin64 w.2 ∧ ‖c64 w - v‖ ≤ 2 ^ p * F64.ulp ‖v‖) ∨
    ((Inf64 w.1 ∨ Inf64 w.2) ∧ F64.max64 < ‖v‖ + 2 ^ p * F64.ulp ‖v‖)

theorem ulp32_nonneg (v : ℝ) : 0 ≤ F32.ulp v := by
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

theorem ulp64_nonneg (v : ℝ) : 0 ≤ F64.ulp v := by
  obtain ⟨c, -, hc, -⟩ := F64.ulp_spec v
  exact hc ▸ (zpow_pos (by norm_num) c).le

theorem Close32.mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) :
    Close32 z r n := by
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp32_nonneg r)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

theorem CClose32.mono {w : Binary32 × Binary32} {v : ℂ} {m n : ℤ} (h : CClose32 w v m)
    (hmn : m ≤ n) : CClose32 w v n := ⟨h.1.mono hmn, h.2.mono hmn⟩

theorem CClose64.mono {w : Binary64 × Binary64} {v : ℂ} {m n : ℤ} (h : CClose64 w v m)
    (hmn : m ≤ n) : CClose64 w v n := ⟨h.1.mono hmn, h.2.mono hmn⟩

theorem NClose32.mono {w : Binary32 × Binary32} {v : ℂ} {m n : ℤ} (h : NClose32 w v m)
    (hmn : m ≤ n) : NClose32 w v n := by
  have hp : (2 : ℝ) ^ m * F32.ulp ‖v‖ ≤ 2 ^ n * F32.ulp ‖v‖ :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp32_nonneg _)
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2, h3.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

theorem NClose64.mono {w : Binary64 × Binary64} {v : ℂ} {m n : ℤ} (h : NClose64 w v m)
    (hmn : m ≤ n) : NClose64 w v n := by
  have hp : (2 : ℝ) ^ m * F64.ulp ‖v‖ ≤ 2 ^ n * F64.ulp ‖v‖ :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) (ulp64_nonneg _)
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, h2, h3.trans hp⟩
  · exact .inr ⟨h1, h2.trans_le (by linarith only [hp])⟩

/-! ## Certified complex functions -/

/-- A family of complex functions: its ISO C name (`cexp`, `cexpf`), the shape of its programs, and
its promise at `2^p` ulp. `Fn` is `Fn2I`, `Fn2DI`, `Fn4I`, `Fn4DI`, `Fn3NI` or `Fn3NDI`. -/
structure CFamily (Fn : Type) where
  name : String
  promise : Fn → ℤ → Prop
  weaken : ∀ {f : Fn} {m n : ℤ}, promise f m → m ≤ n → promise f n
  /-- The promise in words, for the C header. -/
  doc : String

/-- A program of a family with its promise: `mathri_<name>_pN` for `N ≥ p`. -/
structure CImpl {Fn : Type} (F : CFamily Fn) where
  fn : Fn
  p : ℤ
  /-- The name of the Lean theorem, for the C header. -/
  theorem_ : String
  sound : F.promise fn p

end Mathri.Complex
