/-
The `erff` and `erf` families (`Mathri.Promise`).
-/
module

public import Mathri.Erf.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Erf

/-- The promise of `mathri_erff_<acc>`. -/
def erffPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ErfSpec32CR f.run
  | .p n => ErfSpec32 f.run n

theorem erffPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, erffPromise f a → a.le b → erffPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erff : Family IR.Fn1 where
  name := "erff"
  progs := .f32
  promise := erffPromise
  weaken := erffPromise_weaken
  doc := "for every finite binary32 x, mathri_erff_pN(x) is within 2^N ulp of erf(x), and
   mathri_erff_cr(x) is erf(x) correctly rounded to nearest-even; +-inf give +-1, +-0 give +-0,
   NaN gives NaN."

def ofErff (c : CertifiedErff) : Impl erff :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofErffCR (c : CertifiedErffCR) : Impl erff :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erff_cell", c.sound, none⟩

/-- The interval version of `erff`. -/
def erffIn : InFamily IR.Fn1I where
  name := "erff"
  progs := .f32
  promise f := ErfSpec32In f.run
  doc := "for every finite binary32 x, mathri_erff_in(x) is [lo, hi] with lo <= erf(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]);
   +inf gives [1, 1], -inf gives [-1, -1], NaN gives [NaN, NaN]."

/-- An `erff_in` on the kernel of `erff_cr`, under its axiom, and its FMA-free variant. -/
def ofErffInCell (c n : CertifiedErffIn) : InImpl erffIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erff_cell", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_erff_<acc>`, of the function a program computes. -/
def erffOn (g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32) : Acc → Prop
  | .cr => ErfSpec32CR g
  | .p n => ErfSpec32 g n

/-- A program of `erff` proved in every rounding mode. -/
def anyErff (c : CertifiedErff) (h : ∀ m : IR.Mode, ErfSpec32 (c.fn.runM m) c.p)
    (thm : String) (ax : Option String := none) : AnyMode32 :=
  ⟨erff, erffOn, fun _ a => by cases a <;> exact Iff.rfl, { ofErff c with axiom_ := ax }, h, thm⟩

/-! ## binary64 -/

/-- The promise of `mathri_erf_<acc>`. -/
def erfPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => ErfSpec64CR f.run
  | .p n => ErfSpec64 f.run n

theorem erfPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, erfPromise f a → a.le b → erfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F64.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The `erf` family (`erf64`: `erf` names the function). -/
def erf64 : Family IR.Fn1D where
  name := "erf"
  progs := .f64
  promise := erfPromise
  weaken := erfPromise_weaken
  doc := "for every finite binary64 x, mathri_erf_pN(x) is finite and within 2^N ulp of erf(x),
   and mathri_erf_cr(x) is erf(x) correctly rounded to nearest-even; +-inf give +-1, +-0 give +-0,
   NaN gives NaN."

def ofErf (c : CertifiedErf) : Impl erf64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofErfCR (c : CertifiedErfCR) : Impl erf64 :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erf_tmd", c.sound, some ⟨c.noFail⟩⟩

/-- The promise of `mathri_erf_<acc>`, of the function a program computes. -/
def erfOn64 (g : FloatLib.Floats.Binary64 → FloatLib.Floats.Binary64) : Acc → Prop
  | .cr => ErfSpec64CR g
  | .p n => ErfSpec64 g n

/-- The binary64 interval version of `erf`. -/
def erfIn : InFamily IR.Fn1DI where
  name := "erf"
  progs := .f64
  promise f := ErfSpec64In f.run
  doc := "for every finite binary64 x, mathri_erf_in(x) is [lo, hi] with lo <= erf(x) <= hi and no
   finite binary64 strictly between lo and hi (lo == hi only at x = ±0, which gives [x, x]; from
   |x| >= 95/16 on it gives [1 - 2^-53, 1], and [-1, -1 + 2^-53] for x < 0); +-inf give [+-1, +-1];
   NaN gives [NaN, NaN]."

/-- The interval `erf` with FMA, and its FMA-free variant (both on the axiom
`Mathri.TMD.erf_tmd`). -/
def ofErfIn (c n : CertifiedErfIn) : InImpl erfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erf_tmd", c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Erf
