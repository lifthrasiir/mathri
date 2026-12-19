/-
The `log10f` and `log10` families (`Mathri.Promise`).
-/
module

public import Mathri.Log10.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Log10

/-- The promise of `mathri_log10f_<acc>`. -/
def log10fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Log10Spec32CR f.run
  | .p n => Log10Spec32 f.run n

theorem log10fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, log10fPromise f a → a.le b → log10fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log10f : Family IR.Fn1 where
  name := "log10f"
  progs := .f32
  promise := log10fPromise
  weaken := log10fPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_log10f_pN(x) is finite and within 2^N ulp of
   log10(x), and mathri_log10f_cr(x) is log10(x) correctly rounded to nearest-even; +-0 give -inf,
   x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog10f (c : CertifiedLog10f) : Impl log10f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_log10f_<acc>`, of the function a program computes. -/
def log10fOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => Log10Spec32CR g
  | .p n => Log10Spec32 g n

/-- A faithful program of `log10f` proved in every rounding mode. -/
def anyLog10f (c : CertifiedLog10f) (h : ∀ m : IR.Mode, Log10Spec32 (c.fn.runM m) c.p) (thm : String) :
    AnyMode32 :=
  ⟨log10f, log10fOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog10f c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem log10f_alt (c c0 : CertifiedLog10f) (h0 : ∀ m : IR.Mode, Log10Spec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : Log10Spec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altLog10f (c c0 : CertifiedLog10f) (h0 : ∀ m : IR.Mode, Log10Spec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, Log10Spec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨log10f, log10fOn, fun _ a => by cases a <;> exact Iff.rfl, ofLog10f c, anyLog10f c0 h0 thm0, h, thm⟩

def ofLog10fCR (c : CertifiedLog10fCR) : Impl log10f :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log10f_cell", c.sound, none⟩

/-- The promise of `mathri_log10_<acc>`. -/
def log10Promise (f : IR.Fn1D) : Acc → Prop
  | .cr => Log10Spec64CR f.run
  | .p n => Log10Spec64 f.run n

theorem log10Promise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, log10Promise f a → a.le b → log10Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log10 : Family IR.Fn1D where
  name := "log10"
  progs := .f64
  promise := log10Promise
  weaken := log10Promise_weaken
  doc := "for every finite binary64 x > 0, mathri_log10_pN(x) is finite and within 2^N ulp of
   log10(x), and mathri_log10_cr(x) is log10(x) correctly rounded to nearest-even; +-0 give -inf,
   x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog10 (c : CertifiedLog10) : Impl log10 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLog10CR (c : CertifiedLog10CR) : Impl log10 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log10_tmd", c.sound, none⟩

/-- The interval version of `log10f`. -/
def log10fIn : InFamily IR.Fn1I where
  name := "log10f"
  progs := .f32
  promise f := Log10Spec32In f.run
  doc := "for every finite binary32 x > 0, mathri_log10f_in(x) is [lo, hi] with lo <= log10 x <= hi
   and no finite binary32 strictly between lo and hi (lo == hi exactly when log10 x is a binary32,
   at x = 10^k for 0 <= k <= 10, which gives [k, k], [+0, +0] at x = 1); ±0 give [-inf, -inf], +inf
   gives [+inf, +inf], x < 0, -inf and NaN give [NaN, NaN]."

/-- The interval version on the kernel of `log10f_cr` with FMA, and its FMA-free variant, under the
axiom of `log10f_cr`. -/
def ofLog10fInCell (c n : CertifiedLog10fIn) : InImpl log10fIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log10f_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The interval version of `log10`. -/
def log10In : InFamily IR.Fn1DI where
  name := "log10"
  progs := .f64
  promise f := Log10Spec64In f.run
  doc := "for every finite binary64 x > 0, mathri_log10_in(x) is [lo, hi] with lo <= log10 x <= hi and
   no finite binary64 strictly between lo and hi (lo == hi exactly when log10 x is a binary64, at
   x = 10^k for 0 <= k <= 22, which gives [k, k], [+0, +0] at x = 1); ±0 give [-inf, -inf], +inf
   gives [+inf, +inf], x < 0, -inf and NaN give [NaN, NaN]."

/-- The interval `log10` with FMA, and its FMA-free variant. -/
def ofLog10In (c n : CertifiedLog10In) : InImpl log10In :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log10_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Log10
