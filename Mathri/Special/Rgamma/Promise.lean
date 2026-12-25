/-
The `rgammaf` and `rgamma` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Rgamma.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Rgamma

open FloatLib.Floats

private theorem close32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) :
    Pow.Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := le_trans (by positivity) (F32.ulp_ge r)
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl ⟨h.1, h.2.trans hp⟩
  · exact Or.inr ⟨hz, by linarith only [hb, hp]⟩

/-- The promise of `mathri_rgammaf_<acc>`. -/
def rgammafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => RgammaSpec32 f.run n

theorem rgammafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, rgammafPromise f a → a.le b → rgammafPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => close32_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def rgammaf : Family IR.Fn1 where
  name := "rgammaf"
  progs := .f32
  promise := rgammafPromise
  weaken := rgammafPromise_weaken
  doc := "for every finite binary32 x, mathri_rgammaf_pN(x) is within 2^N ulp of 1/Gamma(x) (0 at 0 and
   the negative integers), or +-inf of its sign where a value within 2^N ulp of it is beyond the largest
   finite binary32; +-0 give +-0, the negative integers and +inf give +0, -inf and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofRgammaf (c : CertifiedRgamma32) : Impl rgammaf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_rgamma_<acc>`. -/
def rgammaPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => RgammaSpec64 f.run n

theorem rgammaPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, rgammaPromise f a → a.le b → rgammaPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => (h.1 x hx).mono hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def rgamma : Family IR.Fn1D where
  name := "rgamma"
  progs := .f64
  promise := rgammaPromise
  weaken := rgammaPromise_weaken
  doc := "for every finite binary64 x, mathri_rgamma_pN(x) is within 2^N ulp of 1/Gamma(x) (0 at 0 and
   the negative integers), or +-inf of its sign where a value within 2^N ulp of it is beyond the largest
   finite binary64; +-0 give +-0, the negative integers and +inf give +0, -inf and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofRgamma (c : CertifiedRgamma64) : Impl rgamma := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Rgamma
