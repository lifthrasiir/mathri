/-
The `ndtrf` and `ndtr` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Ndtr.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Ndtr

/-- The promise of `mathri_ndtrf_<acc>`. -/
def promise32 (f : IR.Fn1) : Acc → Prop
  | .cr => Spec32CR f.run
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def ndtrf : Family IR.Fn1 where
  name := "ndtrf"
  progs := .f32
  promise := promise32
  weaken := promise32_weaken
  doc := "for every finite binary32 x, mathri_ndtrf_pN(x) is within 2^N ulp of the normal distribution
   function Phi(x) = 1/sqrt(2 pi) times the integral of e^(-t^2/2) from -inf to x, and
   mathri_ndtrf_cr(x) is that value correctly rounded to nearest-even; +inf gives 1, -inf gives
   +0, NaN gives NaN."

/-- A correctly rounded `ndtrf`, under its cell axiom. -/
def of32CR (c : Certified32CR) : Impl ndtrf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.ndtrf_cell", c.sound, none⟩

/-- The interval version of `ndtrf`. -/
def ndtrfIn : InFamily IR.Fn1I where
  name := "ndtrf"
  progs := .f32
  promise f := Spec32In f.run
  doc := "for every finite binary32 x, mathri_ndtrf_in(x) is [lo, hi] with lo <= y <= hi, y = Phi(x),
   and no finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives
   [1/2, 1/2]; [+0, 2^-149] where it is below 2^-149); +inf gives [1, 1], -inf gives [+0, +0],
   NaN gives [NaN, NaN]."

/-- An interval version, under the same axiom. It has no FMA. -/
def of32In (c : Certified32In) : InImpl ndtrfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.ndtrf_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_ndtr_<acc>`. -/
def promise64 (f : IR.Fn1D) : Acc → Prop
  | .cr => Spec64CR f.run
  | .p n => Spec64 f.run n

theorem promise64_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, promise64 f a → a.le b → promise64 f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `ndtr` family (`ndtr64`: `ndtr` names the function). -/
def ndtr64 : Family IR.Fn1D where
  name := "ndtr"
  progs := .f64
  promise := promise64
  weaken := promise64_weaken
  doc := "for every finite binary64 x, mathri_ndtr_pN(x) is within 2^N ulp of the normal distribution
   function Phi(x) = 1/sqrt(2 pi) times the integral of e^(-t^2/2) from -inf to x; +inf gives 1,
   -inf gives +0, NaN gives NaN."
  noCR := some "no search of the hardest cases exists for binary64"

/-- A certified binary64 `ndtr`, without axioms. -/
def of64 (c : Certified64) : Impl ndtr64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Ndtr
