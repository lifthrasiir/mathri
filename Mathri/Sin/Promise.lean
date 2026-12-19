/-
The `sinf` and `sin` families (`Mathri.Promise`): `SinSpecFull` and `SinSpecCR` as one promise per
accuracy, and the programs of `Mathri.Sin.Spec` as members.
-/
module

public import Mathri.Sin.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Sin

/-- The promise of `mathri_sinf_<acc>`. -/
def sinfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => SinSpecCR f.run
  | .p n => SinSpecFull f.run n

theorem sinfPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, sinfPromise f a → a.le b → sinfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sinf : Family IR.Fn1 where
  name := "sinf"
  progs := .f32
  promise := sinfPromise
  weaken := sinfPromise_weaken
  doc := "for every finite binary32 x, mathri_sinf_pN(x) is finite and within 2^N ulp of sin(x), and
   mathri_sinf_cr(x) is sin(x) correctly rounded to nearest-even; NaN and infinities give NaN; +-0
   give +-0."

def ofSinf (c : CertifiedSinFull) : Impl sinf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_sinf_<acc>`, of the function a program computes. -/
def sinfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => SinSpecCR g
  | .p n => SinSpecFull g n

/-- A program of `sinf` proved in every rounding mode. -/
def anySinf (c : CertifiedSinFull) (h : ∀ m : IR.Mode, SinSpecFull (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨sinf, sinfOn, fun _ a => by cases a <;> exact Iff.rfl, ofSinf c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem sinf_alt (c c0 : CertifiedSinFull) (h0 : ∀ m : IR.Mode, SinSpecFull (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : SinSpecFull (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altSinf (c c0 : CertifiedSinFull) (h0 : ∀ m : IR.Mode, SinSpecFull (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, SinSpecFull (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨sinf, sinfOn, fun _ a => by cases a <;> exact Iff.rfl, ofSinf c, anySinf c0 h0 thm0, h, thm⟩

def ofSinfCR (c : CertifiedSinCR) (ax : String := "Mathri.TMD.sinf_tmd") : Impl sinf :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The promise of `mathri_sin_<acc>`. -/
def sinPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => SinSpec64CR f.run
  | .p n => SinSpec64 f.run n

theorem sinPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, sinPromise f a → a.le b → sinPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def sin : Family IR.Fn1D where
  name := "sin"
  progs := .f64
  promise := sinPromise
  weaken := sinPromise_weaken
  doc := "for every finite binary64 x, mathri_sin_pN(x) is finite and within 2^N ulp of sin(x), and
   mathri_sin_cr(x) is sin(x) correctly rounded to nearest-even; NaN and infinities give NaN; +-0
   give +-0."

def ofSin (c : CertifiedSin64) : Impl sin := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofSinCR (c : CertifiedSin64CR) : Impl sin :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.sin_tmd", c.sound, none⟩

/-- The interval version of `sinf`. -/
def sinfIn : InFamily IR.Fn1I where
  name := "sinf"
  progs := .f32
  promise f := SinSpec32In f.run
  doc := "for every finite binary32 x, mathri_sinf_in(x) is [lo, hi] with lo <= sin x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); NaN and
   infinities give [NaN, NaN]."

def ofSinfIn (c : CertifiedSinfIn) : InImpl sinfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinf_in_tmd", c.sound, none⟩

/-- The interval version that runs the earlier program in round-to-nearest-even and the kernel
of `sinf_cr` in the other modes, under the axioms of both. -/
def ofSinfInCell (c : CertifiedSinfIn) : InImpl sinfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sinf_in_tmd, Mathri.TMD.sinf_cell", c.sound, none⟩

/-- The interval version of `sin`. -/
def sinIn : InFamily IR.Fn1DI where
  name := "sin"
  progs := .f64
  promise f := SinSpec64In f.run
  doc := "for every finite binary64 x, mathri_sin_in(x) is [lo, hi] with lo <= sin x <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]); NaN and
   infinities give [NaN, NaN]."

/-- The interval `sin`, and its FMA-free variant. -/
def ofSinIn (c n : CertifiedSin64In) : InImpl sinIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.sin_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Sin
