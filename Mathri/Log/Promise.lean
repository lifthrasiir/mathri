/-
The `logf` and `log` families (`Mathri.Promise`).
-/
module

public import Mathri.Log.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Log

/-- The promise of `mathri_logf_<acc>`. -/
def logfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => LogSpec32CR f.run
  | .p n => LogSpec32 f.run n

theorem logfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, logfPromise f a → a.le b → logfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F32.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def logf : Family IR.Fn1 where
  name := "logf"
  progs := .f32
  promise := logfPromise
  weaken := logfPromise_weaken
  doc := "for every finite binary32 x > 0, mathri_logf_pN(x) is finite and within 2^N ulp of
   log(x), and mathri_logf_cr(x) is log(x) correctly rounded to nearest-even; +-0 give -inf,
   x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLogf (c : CertifiedLogf) : Impl logf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_logf_<acc>`, of the function a program computes. -/
def logfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => LogSpec32CR g
  | .p n => LogSpec32 g n

/-- A faithful program of `logf` proved in every rounding mode. -/
def anyLogf (c : CertifiedLogf) (h : ∀ m : IR.Mode, LogSpec32 (c.fn.runM m) c.p) (thm : String) :
    AnyMode32 :=
  ⟨logf, logfOn, fun _ a => by cases a <;> exact Iff.rfl, ofLogf c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem logf_alt (c c0 : CertifiedLogf) (h0 : ∀ m : IR.Mode, LogSpec32 (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : LogSpec32 (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx hl => F32.close_mono ((h0 m).1 x hx hl) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altLogf (c c0 : CertifiedLogf) (h0 : ∀ m : IR.Mode, LogSpec32 (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, LogSpec32 (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨logf, logfOn, fun _ a => by cases a <;> exact Iff.rfl, ofLogf c, anyLogf c0 h0 thm0, h, thm⟩

def ofLogfCR (c : CertifiedLogfCR) : Impl logf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.logf_cell", c.sound, none⟩

/-- The promise of `mathri_log_<acc>`. -/
def logPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => LogSpec64CR f.run
  | .p n => LogSpec64 f.run n

theorem logPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, logPromise f a → a.le b → logPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx hl => F64.close_of_rn (h.1 x hx hl) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F64.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def log : Family IR.Fn1D where
  name := "log"
  progs := .f64
  promise := logPromise
  weaken := logPromise_weaken
  doc := "for every finite binary64 x > 0, mathri_log_pN(x) is finite and within 2^N ulp of
   log(x), and mathri_log_cr(x) is log(x) correctly rounded to nearest-even; +-0 give -inf,
   x < 0 and -inf give NaN, +inf gives +inf, NaN gives NaN."

def ofLog (c : CertifiedLog) : Impl log := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofLogCR (c : CertifiedLogCR) : Impl log :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.log_tmd", c.sound, none⟩

/-- The interval version of `logf`. -/
def logfIn : InFamily IR.Fn1I where
  name := "logf"
  progs := .f32
  promise f := LogSpec32In f.run
  doc := "for every finite binary32 x > 0, mathri_logf_in(x) is [lo, hi] with lo <= log x <= hi and
   no finite binary32 strictly between lo and hi (lo == hi when log x is a binary32); ±0 give
   [-inf, -inf], +inf gives [+inf, +inf], x < 0, -inf and NaN give [NaN, NaN]."

def ofLogfIn (c : CertifiedLogfIn) : InImpl logfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.logf_in_tmd", c.sound, none⟩

/-- The interval version on the kernel of `logf_cr`, under the axiom of `logf_cr`. -/
def ofLogfInCell (c : CertifiedLogfIn) : InImpl logfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.logf_cell", c.sound, none⟩

/-- The interval version of `log`. -/
def logIn : InFamily IR.Fn1DI where
  name := "log"
  progs := .f64
  promise f := LogSpec64In f.run
  doc := "for every finite binary64 x > 0, mathri_log_in(x) is [lo, hi] with lo <= log x <= hi and
   no finite binary64 strictly between lo and hi (lo == hi exactly when log x is a binary64, at
   x = 1, which gives [+0, +0]); ±0 give [-inf, -inf], +inf
   gives [+inf, +inf], x < 0, -inf and NaN give [NaN, NaN]."

/-- The interval `log` with FMA, and its FMA-free variant. -/
def ofLogIn (c n : CertifiedLogIn) : InImpl logIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.log_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Log
