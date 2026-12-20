/-
The `compoundnf` and `compoundn` families (`Mathri.Promise`). Neither has a correctly rounded
program (`Family.noCR`): for tiny `x` and huge `n`, `(1 + x)^n` stays strictly between `1` and the
overflow threshold for about `2^88` binary32 pairs, too many to search for the hardest cases, and
CORE-MATH's `compoundf` has a binary32 `y`, not an `int64_t n`.
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Compoundn

open FloatLib.Floats
open Mathri.Pow (Close32 Close64)

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
private theorem close32_mono {z : Binary32} {r : ℝ} {m n : ℤ} (h : Close32 z r m) (hmn : m ≤ n) :
    Close32 z r n := by
  have hu : 0 ≤ F32.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * F32.ulp r ≤ 2 ^ n * F32.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl (F32.close_mono h hmn)
  · exact Or.inr ⟨hz, by linarith only [hb, hp]⟩

/-- Within `2^m` ulp is within `2^n` ulp for `m ≤ n`, `±∞` included. -/
private theorem close64_mono {z : Binary64} {r : ℝ} {m n : ℤ} (h : Close64 z r m) (hmn : m ≤ n) :
    Close64 z r n := by
  have hu : 0 ≤ F64.ulp r := by
    obtain ⟨c, -, hc, -⟩ := F64.ulp_spec r
    exact hc ▸ (zpow_pos (by norm_num) c).le
  have hp : (2 : ℝ) ^ m * F64.ulp r ≤ 2 ^ n * F64.ulp r :=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hmn) hu
  rcases h with h | ⟨hz, hb⟩
  · exact Or.inl (F64.close_mono h hmn)
  · exact Or.inr ⟨hz, by linarith only [hb, hp]⟩

/-- The promise of `mathri_compoundnf_pN`; the family has no `_cr` (`False`). -/
def compoundnfPromise (f : IR.Fn2N) : Acc → Prop
  | .cr => False
  | .p n => CompoundnSpec32 f.run n

theorem compoundnfPromise_weaken {f : IR.Fn2N} :
    ∀ {a b : Acc}, compoundnfPromise f a → a.le b → compoundnfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x n hd => close32_mono (h.1 x n hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def compoundnf : Family IR.Fn2N where
  name := "compoundnf"
  progs := .f32n
  promise := compoundnfPromise
  weaken := compoundnfPromise_weaken
  doc := "for finite binary32 x > -1, x != 0, and any int64_t n != 0, mathri_compoundnf_pN(x, n)
   is within 2^N ulp of (1 + x)^n, or +inf where a value within 2^N ulp of it is beyond the largest
   finite binary32; n = 0, zeros, x = -1, infinities, NaN and x < -1 follow ISO C Annex F
   (F.10.4.2)."
  noCR := some "the hardest cases of (1 + x)^n for binary32 x and int64_t n are too many to search"

def ofCompoundnf (c : CertifiedCompoundnf) : Impl compoundnf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_compoundn_pN`; the family has no `_cr` (`False`). -/
def compoundnPromise (f : IR.Fn2ND) : Acc → Prop
  | .cr => False
  | .p n => CompoundnSpec64 f.run n

theorem compoundnPromise_weaken {f : IR.Fn2ND} :
    ∀ {a b : Acc}, compoundnPromise f a → a.le b → compoundnPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x n hd => close64_mono (h.1 x n hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def compoundn : Family IR.Fn2ND where
  name := "compoundn"
  progs := .f64n
  promise := compoundnPromise
  weaken := compoundnPromise_weaken
  doc := "for finite binary64 x > -1, x != 0, and any int64_t n != 0, mathri_compoundn_pN(x, n)
   is within 2^N ulp of (1 + x)^n, or +inf where a value within 2^N ulp of it is beyond the largest
   finite binary64; n = 0, zeros, x = -1, infinities, NaN and x < -1 follow ISO C Annex F
   (F.10.4.2)."
  noCR := some "no search of the hardest cases of the binary64 (1 + x)^n exists"

def ofCompoundn (c : CertifiedCompoundn) : Impl compoundn :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, some ⟨fun x n => c.noFail x n⟩⟩

end Mathri.Compoundn
