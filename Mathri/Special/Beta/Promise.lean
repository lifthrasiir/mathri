/-
The `betaf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Beta.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Beta

open FloatLib.Floats

private theorem close32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Pow.Close32 z r m) (hmn : m ≤ n) :
    Pow.Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := le_trans (by positivity) (F32.ulp_ge r)
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl ⟨h.1, h.2.trans hp⟩
  · exact Or.inr ⟨hz, by linarith only [hb, hp]⟩

/-- The promise of `mathri_betaf_<acc>`. -/
def betafPromise (f : IR.Fn2) : Acc → Prop
  | .cr => False
  | .p n => BetaSpec32 f.run n

theorem betafPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, betafPromise f a → a.le b → betafPromise f b
  | .p _, .p _, h, hmn => ⟨fun a b ha hb => close32_mono (h.1 a b ha hb) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def betaf : Family IR.Fn2 where
  name := "betaf"
  progs := .f32x2
  promise := betafPromise
  weaken := betafPromise_weaken
  doc := "for finite positive binary32 a and b, mathri_betaf_pN(a, b) is within 2^N ulp of B(a, b) =
   Gamma(a) Gamma(b)/Gamma(a + b), or +inf where a value within 2^N ulp of it is beyond the largest finite
   binary32; a zero gives +inf with a zero or a finite positive argument, +inf gives +0 with +inf or a finite
   positive argument, a zero with +inf, a negative argument and NaN give NaN."
  noCR := some "no search of its hardest cases exists"

def ofBetaf (c : CertifiedBeta32) : Impl betaf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Beta
