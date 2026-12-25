/-
The `cbrtf` and `cbrt` families (`Mathri.Promise`).
-/
module

public import Mathri.Cbrt.Spec
public import Mathri.Cbrt.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Cbrt

/-- The promise of `mathri_cbrtf_<acc>`. -/
def cbrtfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => CbrtSpec32CR f.run
  | .p n => CbrtSpec32 f.run n

theorem cbrtfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, cbrtfPromise f a → a.le b → cbrtfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cbrtf : Family IR.Fn1 where
  name := "cbrtf"
  progs := .f32
  promise := cbrtfPromise
  weaken := cbrtfPromise_weaken
  doc := "for every finite binary32 x, mathri_cbrtf_pN(x) is finite and within 2^N ulp of the cube
   root of x, and mathri_cbrtf_cr(x) is the cube root correctly rounded to nearest-even; +-inf
   give +-inf, +-0 give +-0, NaN gives NaN."

def ofCbrtf (c : CertifiedCbrtf) : Impl cbrtf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_cbrtf_<acc>`, of the function a program computes. -/
def cbrtfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => CbrtSpec32CR g
  | .p n => CbrtSpec32 g n

/-- A faithful program of `cbrtf` proved in every rounding mode. -/
def anyCbrtf (c : CertifiedCbrtf) (h : ∀ m : IR.Mode, CbrtSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨cbrtf, cbrtfOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrtf c, h, thm⟩

/-- `c` run in round-to-nearest and `c0` elsewhere (`Mathri.AltMode32`). -/
def altCbrtf (c c0 : CertifiedCbrtf) (h0 : ∀ m : IR.Mode, CbrtSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, CbrtSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨cbrtf, cbrtfOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrtf c, anyCbrtf c0 h0 thm0, h,
    thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem cbrtf_alt (c c0 : CertifiedCbrtf) (h0 : ∀ m : IR.Mode, CbrtSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : CbrtSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

def ofCbrtfCR (c : CertifiedCbrtfCR) : Impl cbrtf := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The interval version of `cbrtf`. -/
def cbrtfIn : InFamily IR.Fn1I where
  name := "cbrtf"
  progs := .f32
  promise f := CbrtSpec32In f.run
  doc := "for every finite binary32 x, mathri_cbrtf_in(x) is [lo, hi] with lo <= cbrt(x) <= hi and
   no finite binary32 strictly between lo and hi (lo == hi where cbrt(x) is a binary32, and at
   x = ±0, which gives [x, x]); ±inf give [x, x]; NaN gives [NaN, NaN]."

/-- The interval version on the kernel of `cbrtf_cr`; no axiom (`n` without FMA). -/
def ofCbrtfIn (c n : CertifiedCbrtfIn) : InImpl cbrtfIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_cbrt_<acc>`. -/
def cbrtPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => CbrtSpec64CR f.run
  | .p n => CbrtSpec64 f.run n

theorem cbrtPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, cbrtPromise f a → a.le b → cbrtPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cbrt : Family IR.Fn1D where
  name := "cbrt"
  progs := .f64
  promise := cbrtPromise
  weaken := cbrtPromise_weaken
  doc := "for every finite binary64 x, mathri_cbrt_pN(x) is finite and within 2^N ulp of the cube
   root of x, and mathri_cbrt_cr(x) is the cube root correctly rounded to nearest-even; +-inf
   give +-inf, +-0 give +-0, NaN gives NaN."

def ofCbrt (c : CertifiedCbrt) : Impl cbrt := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofCbrtCR (c : CertifiedCbrtCR) : Impl cbrt := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The interval version of `cbrt`. -/
def cbrtIn : InFamily IR.Fn1DI where
  name := "cbrt"
  progs := .f64
  promise f := CbrtSpec64In f.run
  doc := "for every finite binary64 x, mathri_cbrt_in(x) is [lo, hi] with lo <= cbrt(x) <= hi and no
   finite binary64 strictly between lo and hi (lo == hi where cbrt(x) is a binary64, in particular
   x = ±0, which gives [x, x]); +-inf give [+-inf, +-inf]; NaN gives [NaN, NaN]."

/-- The interval version on the kernel of `cbrt_cr`: no axiom (`n` without FMA). -/
def ofCbrtIn (c n : CertifiedCbrtIn) : InImpl cbrtIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Cbrt
