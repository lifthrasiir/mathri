/-
The families `exprel`, `log1mexp` and `sqrt1pm1` in binary64: the special inputs as in binary32
(`Mathri.Special.Exprel.Promise`), and no `cr`, as no search of the hardest cases exists. `log1pmx` has no
binary64 version: near `0` it needs a long series of its own.
-/
module

public import Mathri.Special.Exprel.Promise

@[expose] public section

namespace Mathri.Special.Exprel

open FloatLib.Floats Mathri.Special.Logistic Mathri.F64

/-- The greatest binary64 `x` with `exprel x < 2^1024`: `0x1.662dae9df3736p+9`. -/
noncomputable def ovfX64 : ℝ := 6301141853746998 / 2 ^ 43

def ExDom64 (x : ℝ) : Prop := x ≤ ovfX64

/-- The special inputs of `exprel`. -/
def ExEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → ovfX64 < val x → f x = inf64) ∧
  f inf64 = inf64 ∧ f ninf64 = zero64

/-- The special inputs of `log1mexp`. -/
def LmEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → 0 < val x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = ninf64) ∧
  ExecFloat.Binary.isNaN (f inf64) = true ∧ f ninf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- The special inputs of `sqrt1pm1`. -/
def SqEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → val x < -1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = x) ∧
  f inf64 = inf64 ∧ ExecFloat.Binary.isNaN (f ninf64) = true

/-- The `exprel` family. -/
def exprel64 : Family IR.Fn1D where
  name := "exprel"
  progs := .f64
  promise := promise64 ExDom64 exprel ExEnds64
  weaken := promise64_weaken _ _ _
  noCR := some Mathri.Special.Logistic.noCRReason
  doc := "for every finite binary64 x <= 0x1.662dae9df3736p+9, mathri_exprel_pN(x) is finite and
   within 2^N ulp of (exp(x) - 1)/x (1 at x = 0); every greater x gives +inf (the value is above
   2^1024), +inf gives +inf, -inf gives +0, NaN gives NaN."

/-- The `log1mexp` family. -/
def log1mexp64 : Family IR.Fn1D where
  name := "log1mexp"
  progs := .f64
  promise := promise64 LmDom log1mexp LmEnds64
  weaken := promise64_weaken _ _ _
  noCR := some Mathri.Special.Logistic.noCRReason
  doc := "for every finite binary64 x < 0, mathri_log1mexp_pN(x) is finite and within 2^N ulp of
   log(1 - exp(x)); +-0 give -inf, -inf gives -0, every x > 0 (+inf included) and NaN give NaN."

/-- The `sqrt1pm1` family. -/
def sqrt1pm164 : Family IR.Fn1D where
  name := "sqrt1pm1"
  progs := .f64
  promise := promise64 SqDom sqrt1pm1 SqEnds64
  weaken := promise64_weaken _ _ _
  noCR := some Mathri.Special.Logistic.noCRReason
  doc := "for every finite binary64 x >= -1, mathri_sqrt1pm1_pN(x) is finite and within 2^N ulp of
   sqrt(1 + x) - 1; +-0 give +-0, +inf gives +inf, every x < -1 (-inf included) and NaN give NaN."

def ofExprel (c : Certified64 ExDom64 exprel ExEnds64) : Impl exprel64 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofLog1mexp (c : Certified64 LmDom log1mexp LmEnds64) : Impl log1mexp64 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩
def ofSqrt1pm1 (c : Certified64 SqDom sqrt1pm1 SqEnds64) : Impl sqrt1pm164 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Exprel
