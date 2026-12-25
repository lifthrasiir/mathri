/-
The `rsqrtf` and `rsqrt` families (`Mathri.Promise`).
-/
module

public import Mathri.Rsqrt.Spec
public import Mathri.Rsqrt.F64.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Rsqrt

/-- The promise of `mathri_rsqrtf_<acc>`. -/
def rsqrtfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => RsqrtSpec32CR f.run
  | .p n => RsqrtSpec32 f.run n

theorem rsqrtfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, rsqrtfPromise f a → a.le b → rsqrtfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def rsqrtf : Family IR.Fn1 where
  name := "rsqrtf"
  progs := .f32
  promise := rsqrtfPromise
  weaken := rsqrtfPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_rsqrtf_pN(x) is finite and within 2^N ulp of
   1/sqrt(x), and mathri_rsqrtf_cr(x) is 1/sqrt(x) correctly rounded to nearest-even; +0 gives +inf,
   -0 gives -inf, +inf gives +0, x < 0 and -inf give NaN, NaN gives NaN."

def ofRsqrtf (c : CertifiedRsqrtf) : Impl rsqrtf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofRsqrtfCR (c : CertifiedRsqrtfCR) : Impl rsqrtf := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_rsqrtf_<acc>`, of the function a program computes. -/
def rsqrtfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => RsqrtSpec32CR g
  | .p n => RsqrtSpec32 g n

/-- A program of `rsqrtf` proved in every rounding mode. -/
def anyRsqrtf (c : CertifiedRsqrtf) (h : ∀ m : IR.Mode, RsqrtSpec32 (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨rsqrtf, rsqrtfOn, fun _ a => by cases a <;> exact Iff.rfl, ofRsqrtf c, h, thm⟩

/-- `c` in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode when `c0` keeps
its own, at least as strong, in every mode. -/
theorem rsqrtf_alt (c c0 : CertifiedRsqrtf) (h0 : ∀ m : IR.Mode, RsqrtSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : RsqrtSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx h1 => F32.close_mono ((h0 m).1 x hx h1) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altRsqrtf (c c0 : CertifiedRsqrtf) (h0 : ∀ m : IR.Mode, RsqrtSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String) (h : ∀ m : IR.Mode, RsqrtSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) :
    AltMode32 :=
  ⟨rsqrtf, rsqrtfOn, fun _ a => by cases a <;> exact Iff.rfl, ofRsqrtf c, anyRsqrtf c0 h0 thm0,
    h, thm⟩

/-- The interval version of `rsqrtf`. -/
def rsqrtfIn : InFamily IR.Fn1I where
  name := "rsqrtf"
  progs := .f32
  promise f := RsqrtSpec32In f.run
  doc := "for every finite binary32 x > 0, mathri_rsqrtf_in(x) is [lo, hi] with
   lo <= 1/sqrt(x) <= hi and no finite binary32 strictly between lo and hi (lo == hi where
   1/sqrt(x) is a binary32); +0 gives [+inf, +inf], -0 gives [-inf, -inf], +inf gives [+0, +0],
   x < 0 and -inf give [NaN, NaN], NaN gives [NaN, NaN]."

/-- The interval version on the kernel of `rsqrtf_cr`; no axiom (`n` without FMA). -/
def ofRsqrtfIn (c n : CertifiedRsqrtfIn) : InImpl rsqrtfIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_rsqrt_<acc>`. -/
def rsqrtPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => RsqrtSpec64CR f.run
  | .p n => RsqrtSpec64 f.run n

theorem rsqrtPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, rsqrtPromise f a → a.le b → rsqrtPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def rsqrt : Family IR.Fn1D where
  name := "rsqrt"
  progs := .f64
  promise := rsqrtPromise
  weaken := rsqrtPromise_weaken
  doc := "for every finite binary64 x > 0, mathri_rsqrt_pN(x) is finite and within 2^N ulp of
   1/sqrt(x), and mathri_rsqrt_cr(x) is 1/sqrt(x) correctly rounded to nearest-even; +0 gives +inf,
   -0 gives -inf, +inf gives +0, x < 0 and -inf give NaN, NaN gives NaN."

def ofRsqrt (c : CertifiedRsqrt) : Impl rsqrt := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofRsqrtCR (c : CertifiedRsqrtCR) : Impl rsqrt := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_rsqrt_<acc>`, of the function a program computes. -/
def rsqrtOn (g : FloatLib.Floats.Binary64 → FloatLib.Floats.Binary64) : Acc → Prop
  | .cr => RsqrtSpec64CR g
  | .p n => RsqrtSpec64 g n

/-- The interval version of `rsqrt`. -/
def rsqrtIn : InFamily IR.Fn1DI where
  name := "rsqrt"
  progs := .f64
  promise f := RsqrtSpec64In f.run
  doc := "for every finite binary64 x > 0, mathri_rsqrt_in(x) is [lo, hi] with lo <= 1/sqrt(x) <= hi
   and no finite binary64 strictly between lo and hi (lo == hi where 1/sqrt(x) is a binary64); +0
   gives [+inf, +inf], -0 gives [-inf, -inf], +inf gives [+0, +0], x < 0 and -inf give [NaN, NaN],
   NaN gives [NaN, NaN]."

/-- The interval version on the kernel of `rsqrt_cr`: no axiom (`n` without FMA). -/
def ofRsqrtIn (c n : CertifiedRsqrtIn) : InImpl rsqrtIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Rsqrt
