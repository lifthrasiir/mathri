/-
The `erfcf` family (`Mathri.Promise`).
-/
module

public import Mathri.Erfc.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Erfc

/-- The promise of `mathri_erfcf_<acc>`. -/
def erfcfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ErfcSpec32CR f.run
  | .p n => ErfcSpec32 f.run n

theorem erfcfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, erfcfPromise f a → a.le b → erfcfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfcf : Family IR.Fn1 where
  name := "erfcf"
  progs := .f32
  promise := erfcfPromise
  weaken := erfcfPromise_weaken
  doc := "for every finite binary32 x, mathri_erfcf_pN(x) is within 2^N ulp of erfc(x), and
   mathri_erfcf_cr(x) is erfc(x) correctly rounded to nearest-even; +inf gives +0, -inf gives 2,
   +-0 give 1, NaN gives NaN."

def ofErfcf (c : CertifiedErfcf) : Impl erfcf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofErfcfCR (c : CertifiedErfcfCR) : Impl erfcf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erfcf_cell", c.sound, none⟩

/-- The interval version of `erfcf`. -/
def erfcfIn : InFamily IR.Fn1I where
  name := "erfcf"
  progs := .f32
  promise f := ErfcSpec32In f.run
  doc := "for every finite binary32 x, mathri_erfcf_in(x) is [lo, hi] with lo <= erfc(x) <= hi and
   no finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1]; [+0,
   2^-149] where erfc(x) < 2^-149); +inf gives [+0, +0], -inf gives [2, 2], NaN gives [NaN, NaN]."

/-- An `erfcf_in` on the kernel of `erfcf_cr`, under its axiom, and its FMA-free variant. -/
def ofErfcfInCell (c n : CertifiedErfcfIn) : InImpl erfcfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erfcf_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_erfcf_<acc>`, of the function a program computes. -/
def erfcfOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => ErfcSpec32CR g
  | .p n => ErfcSpec32 g n

/-- A program of `erfcf` proved in every rounding mode. -/
def anyErfcf (c : CertifiedErfcf) (h : ∀ m : IR.Mode, ErfcSpec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨erfcf, erfcfOn, fun _ a => by cases a <;> exact Iff.rfl, { ofErfcf c with axiom_ := ax }, h, thm⟩

/-! ## binary64 -/

/-- The promise of `mathri_erfc_<acc>`. -/
def erfcPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => ErfcSpec64CR f.run
  | .p n => ErfcSpec64 f.run n

theorem erfcPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, erfcPromise f a → a.le b → erfcPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `erfc` family (`erfc64`: `erfc` names the function). -/
def erfc64 : Family IR.Fn1D where
  name := "erfc"
  progs := .f64
  promise := erfcPromise
  weaken := erfcPromise_weaken
  doc := "for every finite binary64 x, mathri_erfc_pN(x) is finite and within 2^N ulp of erfc(x),
   and mathri_erfc_cr(x) is erfc(x) correctly rounded to nearest-even; +inf gives +0, -inf gives 2,
   +-0 give 1, NaN gives NaN."

def ofErfc (c : CertifiedErfc) : Impl erfc64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofErfcCR (c : CertifiedErfcCR) : Impl erfc64 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erfc_tmd, Mathri.TMD.erf_tmd", c.sound, some ⟨c.noFail⟩⟩

/-- The promise of `mathri_erfc_<acc>`, of the function a program computes. -/
def erfcOn64 (g : FloatLib.Floats.Binary64 → FloatLib.Floats.Binary64) : Acc → Prop
  | .cr => ErfcSpec64CR g
  | .p n => ErfcSpec64 g n

/-- The binary64 interval version of `erfc`. -/
def erfcIn : InFamily IR.Fn1DI where
  name := "erfc"
  progs := .f64
  promise f := ErfcSpec64In f.run
  doc := "for every finite binary64 x, mathri_erfc_in(x) is [lo, hi] with lo <= erfc(x) <= hi and
   no finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [1, 1];
   [+0, 2^-1074] where erfc(x) < 2^-1074); +inf gives [+0, +0], -inf gives [2, 2], NaN gives
   [NaN, NaN]."

/-- The interval `erfc` with FMA, and its FMA-free variant (both on the axioms
`Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`). -/
def ofErfcIn (c n : CertifiedErfcIn) : InImpl erfcIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erfc_tmd, Mathri.TMD.erf_tmd", c.sound,
    some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Erfc
