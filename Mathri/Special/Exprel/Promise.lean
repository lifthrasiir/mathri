/-
The promises of the binary32 `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` (the functions of
`Mathri.Special.Exprel.Real`, promised as in `Mathri.Special.Logistic.Spec`) and their families. ISO C has none of
them; the special inputs follow the limits:

* `exprelf`: `±0` give `1`, `+∞` gives `+∞`, `-∞` gives `+0`; past `0x1.750868p+6` the result
  overflows to `+∞` (`exprel x > 2^128`);
* `log1mexpf`: `x < 0`; `±0` give `-∞`, `-∞` gives `-0`, `x > 0` gives NaN;
* `log1pmxf`: `x > -1`; `±0` give `+0`, `-1` gives `-∞`, `+∞` gives `-∞`, `x < -1` gives NaN;
* `sqrt1pm1f`: `x ≥ -1`; `±0` give `±0`, `+∞` gives `+∞`, `x < -1` gives NaN;
* NaN gives NaN.

`log1mexpf` is correctly rounded and has an interval version, on the axiom
`Mathri.TMD.log1mexpf_cell`. The others are within one ulp: no search of their cells was made, so they
have no `cr`.
-/
module

public import Mathri.Special.Exprel.Real
public import Mathri.Special.Logistic.Spec
public import Mathri.Special.Logistic.Promise
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F32 FloatLib.Floats Mathri.Special.Logistic

/-- The greatest binary32 `x` with `exprel x < 2^128`: `0x1.750868p+6`. -/
noncomputable def ovfX : ℝ := 12223540 / 2 ^ 17

def ExDom (x : ℝ) : Prop := x ≤ ovfX
def LmDom (x : ℝ) : Prop := x < 0
def LpDom (x : ℝ) : Prop := -1 < x
def SqDom (x : ℝ) : Prop := -1 ≤ x

/-- The special inputs of `exprel`. -/
def ExEnds (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → ovfX < val x → f x = inf32) ∧
  f inf32 = inf32 ∧ f ninf32 = ExecFloat.Binary.ofNatBits 0

/-- The special inputs of `log1mexp`. -/
def LmEnds (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → 0 < val x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ninf32) ∧
  ExecFloat.Binary.isNaN (f inf32) = true ∧ f ninf32 = ExecFloat.Binary.ofNatBits 0x80000000

/-- The special inputs of `log1pmx`. -/
def LpEnds (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x < -1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = -1 → f x = ninf32) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ExecFloat.Binary.ofNatBits 0) ∧
  f inf32 = ninf32 ∧ ExecFloat.Binary.isNaN (f ninf32) = true

/-- The special inputs of `sqrt1pm1`. -/
def SqEnds (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x < -1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x) ∧
  f inf32 = inf32 ∧ ExecFloat.Binary.isNaN (f ninf32) = true

/-- A binary32 program with its promise `Spec32`. -/
structure Certified32 (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop) where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Spec32 D F E fn.run p

/-- The promise at each accuracy, without `cr`. -/
def promise32P (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop) (f : IR.Fn1) :
    Acc → Prop
  | .cr => False
  | .p n => Spec32 D F E f.run n

theorem promise32P_weaken (D : ℝ → Prop) (F : ℝ → ℝ) (E : (Binary32 → Binary32) → Prop) {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32P D F E f a → a.le b → promise32P D F E f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx hd => F32.close_mono (h.1 x hx hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def noCRReason : String := "no search of its hardest cases was made"

/-- The `exprelf` family. -/
def exprelf : Family IR.Fn1 where
  name := "exprelf"
  progs := .f32
  promise := promise32P ExDom exprel ExEnds
  weaken := promise32P_weaken _ _ _
  noCR := some noCRReason
  doc := "for every finite binary32 x <= 0x1.750868p+6, mathri_exprelf_pN(x) is finite and within
   2^N ulp of (exp(x) - 1)/x (1 at x = 0); every greater x gives +inf (the value is above 2^128),
   +inf gives +inf, -inf gives +0, NaN gives NaN."

/-- The `log1mexpf` family. -/
def log1mexpf : Family IR.Fn1 where
  name := "log1mexpf"
  progs := .f32
  promise := promise32 LmDom log1mexp LmEnds
  weaken := promise32_weaken _ _ _
  doc := "for every finite binary32 x < 0, mathri_log1mexpf_pN(x) is finite and within 2^N ulp of
   log(1 - exp(x)), and mathri_log1mexpf_cr(x) is log(1 - exp(x)) correctly rounded to
   nearest-even; +-0 give -inf, -inf gives -0, every x > 0 (+inf included) and NaN give NaN."

/-- The `log1pmxf` family. -/
def log1pmxf : Family IR.Fn1 where
  name := "log1pmxf"
  progs := .f32
  promise := promise32P LpDom log1pmx LpEnds
  weaken := promise32P_weaken _ _ _
  noCR := some noCRReason
  doc := "for every finite binary32 x > -1, mathri_log1pmxf_pN(x) is finite and within 2^N ulp of
   log(1 + x) - x; +-0 give +0, -1 and +inf give -inf, every x < -1 (-inf included) and NaN give
   NaN."

/-- The `sqrt1pm1f` family. -/
def sqrt1pm1f : Family IR.Fn1 where
  name := "sqrt1pm1f"
  progs := .f32
  promise := promise32P SqDom sqrt1pm1 SqEnds
  weaken := promise32P_weaken _ _ _
  noCR := some noCRReason
  doc := "for every finite binary32 x >= -1, mathri_sqrt1pm1f_pN(x) is finite and within 2^N ulp of
   sqrt(1 + x) - 1; +-0 give +-0, +inf gives +inf, every x < -1 (-inf included) and NaN give NaN."

def ofExprelf (c : Certified32 ExDom exprel ExEnds) : Impl exprelf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofLog1mexpf (c : Certified32 LmDom log1mexp LmEnds) : Impl log1mexpf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofLog1mexpfCR (c : Certified32CR LmDom log1mexp LmEnds) : Impl log1mexpf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log1mexpf_cell", c.sound, none⟩

/-- The interval version of `log1mexpf`. -/
def log1mexpfIn : InFamily IR.Fn1I where
  name := "log1mexpf"
  progs := .f32
  promise f := Spec32In LmDom log1mexp LmEnds f.run
  doc := "for every finite binary32 x < 0, mathri_log1mexpf_in(x) is [lo, hi] with
   lo <= log(1 - exp(x)) <= hi and no finite binary32 strictly between lo and hi ([-2^-149, -0]
   where the value is above -2^-149); +-0 give [-inf, -inf], -inf gives [-0, -0], every x > 0 (+inf
   included) and NaN give [NaN, NaN]."

def ofLog1mexpfIn (c : Certified32In LmDom log1mexp LmEnds) : InImpl log1mexpfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log1mexpf_cell", c.sound, none⟩
def ofLog1pmxf (c : Certified32 LpDom log1pmx LpEnds) : Impl log1pmxf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofSqrt1pm1f (c : Certified32 SqDom sqrt1pm1 SqEnds) : Impl sqrt1pm1f :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Exprel
