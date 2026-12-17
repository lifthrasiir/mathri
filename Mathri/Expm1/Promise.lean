/-
The `expm1f` and `expm1` families (`Mathri.Promise`).
-/
module

public import Mathri.Expm1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Expm1

/-- The promise of `mathri_expm1f_<acc>`. -/
def expm1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Expm1Spec32CR f.run
  | .p n => Expm1Spec32 f.run n

theorem expm1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, expm1fPromise f a → a.le b → expm1fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def expm1f : Family IR.Fn1 where
  name := "expm1f"
  progs := .f32
  promise := expm1fPromise
  weaken := expm1fPromise_weaken
  doc := "for every finite binary32 x < 128 log 2, mathri_expm1f_pN(x) is finite and within 2^N ulp
   of e^x - 1, and mathri_expm1f_cr(x) is e^x - 1 correctly rounded to nearest-even; x > 128 log 2
   and +inf give +inf, -inf gives -1, +-0 give +-0, NaN gives NaN."

def ofExpm1f (c : CertifiedExpm1f) : Impl expm1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_expm1f_<acc>`, of the function a program computes. -/
def expm1fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Expm1Spec32CR g
  | .p n => Expm1Spec32 g n

/-- A faithful program of `expm1f` proved in every rounding mode. -/
def anyExpm1f (c : CertifiedExpm1f) (h : ∀ m : IR.Mode, Expm1Spec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨expm1f, expm1fOn, fun _ a => by cases a <;> exact Iff.rfl, ofExpm1f c, h, thm⟩

/-- A correctly rounded program of `expm1f`, resting on the axioms `ax`. -/
def ofExpm1fCR (c : CertifiedExpm1fCR) (ax : String := "Mathri.TMD.expm1f_cell") :
    Impl expm1f :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The promise of `mathri_expm1_<acc>`. -/
def expm1Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Expm1Spec64CR f.run
  | .p n => Expm1Spec64 f.run n

theorem expm1Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, expm1Promise f a → a.le b → expm1Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def expm1 : Family IR.Fn1D where
  name := "expm1"
  progs := .f64
  promise := expm1Promise
  weaken := expm1Promise_weaken
  doc := "for every finite binary64 x < 1024 log 2, mathri_expm1_pN(x) is finite and within 2^N ulp
   of e^x - 1, and mathri_expm1_cr(x) is e^x - 1 correctly rounded to nearest-even; x > 1024 log 2
   and +inf give +inf, -inf gives -1, +-0 give +-0, NaN gives NaN."

def ofExpm1 (c : CertifiedExpm1) : Impl expm1 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofExpm1CR (c : CertifiedExpm1CR) : Impl expm1 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.expm1_tmd", c.sound, none⟩

/-- The interval version of `expm1`. -/
def expm1In : InFamily IR.Fn1DI where
  name := "expm1"
  progs := .f64
  promise f := Expm1Spec64In f.run
  doc := "for every finite binary64 x, mathri_expm1_in(x) is [lo, hi] with lo <= e^x - 1 <= hi and no
   finite binary64 strictly between lo and hi (lo == hi exactly at x = +-0; hi = +inf above the
   largest finite value); +inf gives [+inf, +inf], -inf gives [-1, -1], NaN gives [NaN, NaN]."

/-- The interval `expm1` with FMA, and its FMA-free variant. -/
def ofExpm1In (c n : CertifiedExpm1In) : InImpl expm1In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.expm1_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Expm1
