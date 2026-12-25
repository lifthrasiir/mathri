/-
The `erfif` family (`Mathri.Promise`).
-/
module

public import Mathri.Erfi.Spec
public import Mathri.Promise
import Mathri.Tgamma.F32.Close
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Erfi

/-- The promise of `mathri_erfif_<acc>`. -/
def erfifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ErfiSpec32CR f.run
  | .p n => ErfiSpec32 f.run n

theorem erfifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, erfifPromise f a → a.le b → erfifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p n, h, hn => ⟨fun x hx h0 => by
      obtain ⟨h1, h2⟩ := Tgamma.isRound_close _ (h.1 x hx h0)
      refine ⟨fun hv => ⟨(h1 hv).1, (h1 hv).2.trans ?_⟩, h2⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hn)
        (le_trans (by positivity) (F32.ulp_ge _)), h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 =>
      ⟨fun hv => F32.close_mono ((h.1 x hx h0).1 hv) hmn, (h.1 x hx h0).2⟩, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfif : Family IR.Fn1 where
  name := "erfif"
  progs := .f32
  promise := erfifPromise
  weaken := erfifPromise_weaken
  doc := "erfi(x) = 2/sqrt(pi) * integral of e^(t^2) from 0 to x, the imaginary error function: for every
   finite binary32 x, mathri_erfif_pN(x) is within 2^N ulp of erfi(x), or +-inf or +-FLT_MAX of its
   sign where |erfi(x)| > FLT_MAX (from |x| = 9.568077 on), and mathri_erfif_cr(x) is erfi(x)
   correctly rounded to nearest-even; +-0 give +-0, +-inf give +-inf, NaN gives NaN."

def ofErfifCR (c : CertifiedErfifCR) : Impl erfif :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.erfif_cell", c.sound, none⟩

/-- The interval version of `erfif`. -/
def erfifIn : InFamily IR.Fn1I where
  name := "erfif"
  progs := .f32
  promise f := ErfiSpec32In f.run
  doc := "for every finite binary32 x, mathri_erfif_in(x) is [lo, hi] with lo <= erfi(x) <= hi and no
   finite binary32 strictly between lo and hi (lo == hi only at x = +-0, which gives [x, x]; from
   |x| = 9.568077 on [FLT_MAX, +inf] or [-inf, -FLT_MAX]); +-inf give [+-inf, +-inf], NaN gives
   [NaN, NaN]."

def ofErfifIn (c : CertifiedErfifIn) : InImpl erfifIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.erfif_cell", c.sound, none⟩

end Mathri.Erfi
