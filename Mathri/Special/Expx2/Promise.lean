/-
The `expx2f` and `expx2` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Expx2.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Expx2

/-- The promise of `mathri_expx2f_<acc>`. -/
def promise32 (f : IR.Fn1) : Acc → Prop
  | .cr => Spec32CR f.run
  | .p n => Spec32 f.run n

theorem promise32_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, promise32 f a → a.le b → promise32 f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def expx2f : Family IR.Fn1 where
  name := "expx2f"
  progs := .f32
  promise := promise32
  weaken := promise32_weaken
  doc := "for every finite binary32 x with x^2 < 128 log 2, mathri_expx2f_pN(x) is finite and within
   2^N ulp of e^(x^2), and mathri_expx2f_cr(x) is that value correctly rounded to nearest-even;
   x^2 > 128 log 2 and +-inf give +inf, NaN gives NaN."

/-- A correctly rounded `expx2f`, under its cell axiom. -/
def of32CR (c : Certified32CR) : Impl expx2f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.expx2f_cell", c.sound, none⟩

/-- The interval version of `expx2f`. -/
def expx2fIn : InFamily IR.Fn1I where
  name := "expx2f"
  progs := .f32
  promise f := Spec32In f.run
  doc := "for every finite binary32 x, mathri_expx2f_in(x) is [lo, hi] with lo <= y <= hi, y =
   e^(x^2), and no finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which
   gives [1, 1]; hi = +inf above the largest finite value); +-inf gives [+inf, +inf], NaN gives
   [NaN, NaN]."

/-- An interval version, under the same axiom. It has no FMA. -/
def of32In (c : Certified32In) : InImpl expx2fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.expx2f_cell", c.sound, none⟩

/-! ## binary64 -/

/-- The promise of `mathri_expx2_<acc>`. -/
def promise64 (f : IR.Fn1D) : Acc → Prop
  | .cr => Spec64CR f.run
  | .p n => Spec64 f.run n

theorem promise64_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, promise64 f a → a.le b → promise64 f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `expx2` family (`expx264`: `expx2` names the function). -/
def expx264 : Family IR.Fn1D where
  name := "expx2"
  progs := .f64
  promise := promise64
  weaken := promise64_weaken
  doc := "for every finite binary64 x with x^2 < 1024 log 2, mathri_expx2_pN(x) is finite and within
   2^N ulp of e^(x^2); x^2 > 1024 log 2 and +-inf give +inf, NaN gives NaN."
  noCR := some "no search of the hardest cases exists for binary64"

/-- A certified binary64 `expx2`, without axioms. -/
def of64 (c : Certified64) : Impl expx264 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Expx2
