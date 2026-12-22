/-
The `compoundnf` and `compoundn` families (`Mathri.Promise`). `mathri_compoundnf_cr` rests on the
axiom `Mathri.TMD.compoundnf_tmd`; the binary64 `compoundn` has no correctly rounded program
(`Family.noCR`).
-/
module

public import Mathri.Compoundn.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Compoundn

open FloatLib.Floats
open Mathri.Pow (Close32 Close64 RN32 ovf32 max32 ovf32_def max32_def)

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

/-- Correct rounding is within `2^n` ulp for `n ≥ 0`, `±∞` included. -/
private theorem rn32_close {z : Binary32} {r : ℝ} (h : RN32 z r) {n : ℤ} (hn : 0 ≤ n) :
    Close32 z r n := by
  by_cases hr : |r| < ovf32
  · exact Or.inl (F32.close_of_rn (h.1 hr) hn)
  · refine Or.inr ⟨h.2 (not_lt.1 hr), ?_⟩
    have hu : 0 ≤ 2 ^ n * F32.ulp r := by
      obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
      exact mul_nonneg (by positivity) (hc ▸ (zpow_pos (by norm_num) c).le)
    have : max32 < ovf32 := by rw [max32_def, ovf32_def]; norm_num
    linarith only [not_lt.1 hr, hu, this]

/-- The promise of `mathri_compoundnf_<acc>`. -/
def compoundnfPromise (f : IR.Fn2N) : Acc → Prop
  | .cr => CompoundnSpec32CR f.run
  | .p n => CompoundnSpec32 f.run n

theorem compoundnfPromise_weaken {f : IR.Fn2N} :
    ∀ {a b : Acc}, compoundnfPromise f a → a.le b → compoundnfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x n hd => rn32_close (h.1 x n hd) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x n hd => close32_mono (h.1 x n hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def compoundnf : Family IR.Fn2N where
  name := "compoundnf"
  progs := .f32n
  promise := compoundnfPromise
  weaken := compoundnfPromise_weaken
  doc := "for finite binary32 x > -1, x != 0, and any int64_t n != 0, mathri_compoundnf_pN(x, n)
   is within 2^N ulp of (1 + x)^n, or +inf where a value within 2^N ulp of it is beyond the largest
   finite binary32, and mathri_compoundnf_cr(x, n) is (1 + x)^n correctly rounded to nearest-even;
   n = 0, zeros, x = -1, infinities, NaN and x < -1 follow ISO C Annex F (F.10.4.2)."

def ofCompoundnf (c : CertifiedCompoundnf) : Impl compoundnf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofCompoundnfCR (c : CertifiedCompoundnfCR) : Impl compoundnf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.compoundnf_tmd", c.sound, none⟩

/-- The interval version of `compoundnf`, for the directed rounding modes of
`mathri_compoundnf_cr`. -/
def compoundnfIn : InFamily IR.Fn2NI where
  name := "compoundnf"
  progs := .f32n
  promise f := CompoundnSpec32In f.run
  doc := "for finite binary32 x > -1, x != 0, and any int64_t n != 0, mathri_compoundnf_in(x, n) is
   a strict enclosure [lo, hi] of (1 + x)^n, as mathri_powf_in's; n = 0, zeros, x = -1,
   infinities, NaN and x < -1 give the value of ISO C Annex F (F.10.4.2) at both ends."

def ofCompoundnfIn (c : CertifiedCompoundnfIn) : InImpl compoundnfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.compoundnf_in_tmd", c.sound, none⟩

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
