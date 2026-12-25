/-
The families `logisticf`, `logitf`, `log1pexpf`, `logistic`, `logit` and `log1pexp`
(`Mathri.Promise`).
-/
module

public import Mathri.Special.Logistic.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Logistic

open FloatLib.Floats

variable (D : ℝ → Prop) (F : ℝ → ℝ)

/-- The promise of a binary32 program at each accuracy. -/
def promise32 (E : (Binary32 → Binary32) → Prop) (f : IR.Fn1) : Acc → Prop
  | .cr => Spec32CR D F E f.run
  | .p n => Spec32 D F E f.run n

theorem promise32_weaken (E : (Binary32 → Binary32) → Prop) {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 D F E f a → a.le b → promise32 D F E f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hd => F32.close_of_rn (h.1 x hx hd) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hd => F32.close_mono (h.1 x hx hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The promise of a binary64 program: no search of its hard cases exists, so no `cr`. -/
def promise64 (E : (Binary64 → Binary64) → Prop) (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => Spec64 D F E f.run n

theorem promise64_weaken (E : (Binary64 → Binary64) → Prop) {f : IR.Fn1D} :
    ∀ {a b : Acc}, promise64 D F E f a → a.le b → promise64 D F E f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx hd => F64.close_mono (h.1 x hx hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `logisticf` family. -/
def logisticf : Family IR.Fn1 where
  name := "logisticf"
  progs := .f32
  promise := promise32 DomAll logistic LogisticEnds32
  weaken := promise32_weaken _ _ _
  doc := "for every finite binary32 x, mathri_logisticf_pN(x) is within 2^N ulp of
   1/(1 + exp(-x)), and mathri_logisticf_cr(x) is 1/(1 + exp(-x)) correctly rounded to
   nearest-even; +inf gives 1, -inf gives +0, +-0 give 0.5, NaN gives NaN."

/-- The `log1pexpf` family. -/
def log1pexpf : Family IR.Fn1 where
  name := "log1pexpf"
  progs := .f32
  promise := promise32 DomAll log1pexp Log1pexpEnds32
  weaken := promise32_weaken _ _ _
  doc := "for every finite binary32 x, mathri_log1pexpf_pN(x) is finite and within 2^N ulp of
   log(1 + exp(x)), and mathri_log1pexpf_cr(x) is log(1 + exp(x)) correctly rounded to
   nearest-even; +inf gives +inf, -inf gives +0, NaN gives NaN."

/-- The `logitf` family. -/
def logitf : Family IR.Fn1 where
  name := "logitf"
  progs := .f32
  promise := promise32 DomUnit logit LogitEnds32
  weaken := promise32_weaken _ _ _
  doc := "for every binary32 0 < x < 1, mathri_logitf_pN(x) is within 2^N ulp of log(x/(1 - x)),
   and mathri_logitf_cr(x) is log(x/(1 - x)) correctly rounded to nearest-even (0.5 gives +0);
   +-0 give -inf, 1 gives +inf, every other x (x < 0, x > 1, infinities, NaN) gives NaN."

/-- A correctly rounded program, on the axiom `ax`. -/
def ofLogisticfCR (c : Certified32CR DomAll logistic LogisticEnds32) : Impl logisticf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.logisticf_cell", c.sound, none⟩

def ofLog1pexpfCR (c : Certified32CR DomAll log1pexp Log1pexpEnds32) : Impl log1pexpf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log1pexpf_cell", c.sound, none⟩

def ofLogitfCR (c : Certified32CR DomUnit logit LogitEnds32) : Impl logitf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.logitf_cell", c.sound, none⟩

/-- The interval version of `logisticf`. -/
def logisticfIn : InFamily IR.Fn1I where
  name := "logisticf"
  progs := .f32
  promise f := Spec32In DomAll logistic LogisticEnds32 f.run
  doc := "for every finite binary32 x, mathri_logisticf_in(x) is [lo, hi] with
   lo <= 1/(1 + exp(-x)) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at
   x = ±0, which gives [0.5, 0.5]; [+0, 2^-149] where the value is below 2^-149); +inf gives [1, 1],
   -inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- The interval version of `log1pexpf`. -/
def log1pexpfIn : InFamily IR.Fn1I where
  name := "log1pexpf"
  progs := .f32
  promise f := Spec32In DomAll log1pexp Log1pexpEnds32 f.run
  doc := "for every finite binary32 x, mathri_log1pexpf_in(x) is [lo, hi] with
   lo <= log(1 + exp(x)) <= hi and no finite binary32 strictly between lo and hi ([+0, 2^-149]
   where the value is below 2^-149, hi = +inf at the largest finite x); +inf gives [+inf, +inf],
   -inf gives [+0, +0], NaN gives [NaN, NaN]."

/-- The interval version of `logitf`. -/
def logitfIn : InFamily IR.Fn1I where
  name := "logitf"
  progs := .f32
  promise f := Spec32In DomUnit logit LogitEnds32 f.run
  doc := "for every binary32 0 < x < 1, mathri_logitf_in(x) is [lo, hi] with
   lo <= log(x/(1 - x)) <= hi and no finite binary32 strictly between lo and hi (lo == hi only at
   0.5, which gives [+0, +0]); +-0 give [-inf, -inf], 1 gives [+inf, +inf], every other x gives
   [NaN, NaN]."

def ofLogisticfIn (c : Certified32In DomAll logistic LogisticEnds32) : InImpl logisticfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.logisticf_cell", c.sound, none⟩

def ofLog1pexpfIn (c : Certified32In DomAll log1pexp Log1pexpEnds32) : InImpl log1pexpfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log1pexpf_cell", c.sound, none⟩

def ofLogitfIn (c : Certified32In DomUnit logit LogitEnds32) : InImpl logitfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.logitf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- Why the binary64 functions have no `cr`. -/
def noCRReason : String := "no search of its hardest cases exists"

/-- The `logistic` family. -/
def logistic64 : Family IR.Fn1D where
  name := "logistic"
  progs := .f64
  promise := promise64 DomAll logistic LogisticEnds64
  weaken := promise64_weaken _ _ _
  noCR := some noCRReason
  doc := "for every finite binary64 x, mathri_logistic_pN(x) is within 2^N ulp of
   1/(1 + exp(-x)); +inf gives 1, -inf gives +0, NaN gives NaN."

/-- The `log1pexp` family. -/
def log1pexp64 : Family IR.Fn1D where
  name := "log1pexp"
  progs := .f64
  promise := promise64 DomAll log1pexp Log1pexpEnds64
  weaken := promise64_weaken _ _ _
  noCR := some noCRReason
  doc := "for every finite binary64 x, mathri_log1pexp_pN(x) is finite and within 2^N ulp of
   log(1 + exp(x)); +inf gives +inf, -inf gives +0, NaN gives NaN."

/-- The `logit` family. -/
def logit64 : Family IR.Fn1D where
  name := "logit"
  progs := .f64
  promise := promise64 DomUnit logit LogitEnds64
  weaken := promise64_weaken _ _ _
  noCR := some noCRReason
  doc := "for every binary64 0 < x < 1, mathri_logit_pN(x) is within 2^N ulp of log(x/(1 - x))
   (0.5 gives +0); +-0 give -inf, 1 gives +inf, every other x (x < 0, x > 1, infinities, NaN) gives
   NaN."

def ofLogistic (c : Certified64 DomAll logistic LogisticEnds64) : Impl logistic64 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLog1pexp (c : Certified64 DomAll log1pexp Log1pexpEnds64) : Impl log1pexp64 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLogit (c : Certified64 DomUnit logit LogitEnds64) : Impl logit64 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Logistic
