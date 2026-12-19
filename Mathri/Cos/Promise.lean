/-
The `cosf` and `cos` families (`Mathri.Promise`).
-/
module

public import Mathri.Cos.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Cos

/-- The promise of `mathri_cosf_<acc>`. -/
def cosfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => CosSpecCR f.run
  | .p n => CosSpecFull f.run n

theorem cosfPromise_weaken {f : IR.Fn1} : ∀ {a b : Acc}, cosfPromise f a → a.le b → cosfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cosf : Family IR.Fn1 where
  name := "cosf"
  progs := .f32
  promise := cosfPromise
  weaken := cosfPromise_weaken
  doc := "for every finite binary32 x, mathri_cosf_pN(x) is finite and within 2^N ulp of cos(x), and
   mathri_cosf_cr(x) is cos(x) correctly rounded to nearest-even; NaN and infinities give NaN."

def ofCosf (c : CertifiedCosFull) : Impl cosf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_cosf_<acc>`, of the function a program computes. -/
def cosfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => CosSpecCR g
  | .p n => CosSpecFull g n

/-- A program of `cosf` proved in every rounding mode. -/
def anyCosf (c : CertifiedCosFull) (h : ∀ m : IR.Mode, CosSpecFull (c.fn.runM m) c.p)
    (thm : String) : AnyMode32 :=
  ⟨cosf, cosfOn, fun _ a => by cases a <;> exact Iff.rfl, ofCosf c, h, thm⟩

/-- A program `c` run in round-to-nearest and `c0` elsewhere keeps `c`'s promise in every mode
when `c0` keeps its own, at least as strong, in every mode. -/
theorem cosf_alt (c c0 : CertifiedCosFull) (h0 : ∀ m : IR.Mode, CosSpecFull (c0.fn.runM m) c0.p)
    (hp : c0.p ≤ c.p) (m : IR.Mode) : CosSpecFull (c.fn.runAlt c0.fn m) c.p := by
  by_cases h : m = .nearest
  · rw [h, IR.Fn1.runAlt_nearest]; exact c.sound
  · rw [IR.Fn1.runAlt_ne _ _ h]
    exact ⟨fun x hx => F32.close_mono ((h0 m).1 x hx) hp, (h0 m).2⟩

/-- `c`, in binary32 arithmetic, run as `c0` outside round-to-nearest (`Mathri.AltMode32`). -/
def altCosf (c c0 : CertifiedCosFull) (h0 : ∀ m : IR.Mode, CosSpecFull (c0.fn.runM m) c0.p)
    (thm0 : String)
    (h : ∀ m : IR.Mode, CosSpecFull (c.fn.runAlt c0.fn m) c.p) (thm : String) : AltMode32 :=
  ⟨cosf, cosfOn, fun _ a => by cases a <;> exact Iff.rfl, ofCosf c, anyCosf c0 h0 thm0, h, thm⟩

def ofCosfCR (c : CertifiedCosCR) (ax : String := "Mathri.TMD.cosf_tmd") : Impl cosf :=
  ⟨c.fn, .cr, c.theorem_, some ax, c.sound, none⟩

/-- The promise of `mathri_cos_<acc>`. -/
def cosPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => CosSpec64CR f.run
  | .p n => CosSpec64 f.run n

theorem cosPromise_weaken {f : IR.Fn1D} : ∀ {a b : Acc}, cosPromise f a → a.le b → cosPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def cos : Family IR.Fn1D where
  name := "cos"
  progs := .f64
  promise := cosPromise
  weaken := cosPromise_weaken
  doc := "for every finite binary64 x, mathri_cos_pN(x) is finite and within 2^N ulp of cos(x), and
   mathri_cos_cr(x) is cos(x) correctly rounded to nearest-even; NaN and infinities give NaN."

def ofCos (c : CertifiedCos64) : Impl cos := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofCosCR (c : CertifiedCos64CR) : Impl cos :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.cos_tmd", c.sound, none⟩

/-- The interval version of `cosf`. -/
def cosfIn : InFamily IR.Fn1I where
  name := "cosf"
  progs := .f32
  promise f := CosSpec32In f.run
  doc := "for every finite binary32 x, mathri_cosf_in(x) is [lo, hi] with lo <= cos x <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]); NaN and
   infinities give [NaN, NaN]."

def ofCosfIn (c : CertifiedCosfIn) : InImpl cosfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cosf_in_tmd", c.sound, none⟩

/-- The interval version that runs the earlier program in round-to-nearest-even and the kernel
of `cosf_cr` in the other modes, under the axioms of both. -/
def ofCosfInCell (c : CertifiedCosfIn) : InImpl cosfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cosf_in_tmd, Mathri.TMD.cosf_cell", c.sound, none⟩

/-- The interval version of `cos`. -/
def cosIn : InFamily IR.Fn1DI where
  name := "cos"
  progs := .f64
  promise f := CosSpec64In f.run
  doc := "for every finite binary64 x, mathri_cos_in(x) is [lo, hi] with lo <= cos x <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]); NaN and
   infinities give [NaN, NaN]."

/-- The interval `cos`, and its FMA-free variant. -/
def ofCosIn (c n : CertifiedCos64In) : InImpl cosIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.cos_in_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Cos
