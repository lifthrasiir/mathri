/-
The `rootnf` and `rootn` families (`Mathri.Promise`). The binary64 `rootn_cr` and `rootn_in` rest
on no axiom and may fail for `|n| > 4`: no search of the hardest cases of `x^(1/n)` exists.
-/
module

public import Mathri.Rootn.Spec
public import Mathri.Promise
import Mathri.Pow.Promise

@[expose] public section

namespace Mathri.Rootn

open FloatLib.Floats
open Mathri.F64 (Close64)
open Mathri.Pow (Close32 RN32 ovf32 max32 ovf32_def max32_def)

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

/-- Correct rounding is within `2^n` ulp for `n ≥ 0`, `±∞` included. -/
private theorem rn32_close {z : Binary32} {r : ℝ} (h : RN32 z r) {n : ℤ} (hn : 0 ≤ n) : Close32 z r n := by
  by_cases hr : |r| < ovf32
  · exact Or.inl (F32.close_of_rn (h.1 hr) hn)
  · refine Or.inr ⟨h.2 (not_lt.1 hr), ?_⟩
    have hu : 0 ≤ 2 ^ n * F32.ulp r := by
      obtain ⟨c, -, hc, -⟩ := F32.ulp_spec r
      exact mul_nonneg (by positivity) (hc ▸ (zpow_pos (by norm_num) c).le)
    have : max32 < ovf32 := by rw [max32_def, ovf32_def]; norm_num
    linarith [not_lt.1 hr]

/-- The promise of `mathri_rootnf_<acc>`. -/
def rootnfPromise (f : IR.Fn2N) : Acc → Prop
  | .cr => RootnSpec32CR f.run
  | .p n => RootnSpec32 f.run n

theorem rootnfPromise_weaken {f : IR.Fn2N} :
    ∀ {a b : Acc}, rootnfPromise f a → a.le b → rootnfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x n hd => rn32_close (h.1 x n hd) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x n hd => close32_mono (h.1 x n hd) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def rootnf : Family IR.Fn2N where
  name := "rootnf"
  progs := .f32n
  promise := rootnfPromise
  weaken := rootnfPromise_weaken
  doc := "for finite binary32 x != 0 and any int64_t n != 0 with x > 0 or n odd,
   mathri_rootnf_pN(x, n) is within 2^N ulp of x^(1/n) (the real root, negative for x < 0), or
   +-inf where a value within 2^N ulp of it is beyond the largest finite binary32, and
   mathri_rootnf_cr(x, n) is x^(1/n) correctly rounded to nearest-even; n = 0, zeros, infinities,
   NaN and x < 0 with n even follow ISO C Annex F (F.10.4.8)."

def ofRootnf (c : CertifiedRootnf) : Impl rootnf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

def ofRootnfCR (c : CertifiedRootnfCR) : Impl rootnf :=
  ⟨c.fn, .cr, c.theorem_, some "Mathri.TMD.rootnf_tmd", c.sound, none⟩

/-- The interval version of `rootnf`, for the directed rounding modes of `mathri_rootnf_cr`. -/
def rootnfIn : InFamily IR.Fn2NI where
  name := "rootnf"
  progs := .f32n
  promise f := RootnSpec32In f.run
  doc := "for finite binary32 x != 0 and any int64_t n != 0 with x > 0 or n odd,
   mathri_rootnf_in(x, n) is a strict enclosure [lo, hi] of x^(1/n), as mathri_powf_in's; n = 0,
   zeros, infinities, NaN and x < 0 with n even give the value of ISO C Annex F (F.10.4.8) at both
   ends."

def ofRootnfIn (c : CertifiedRootnfIn) (n : Option CertifiedRootnfIn := none) : InImpl rootnfIn :=
  ⟨c.fn, c.theorem_, some "Mathri.TMD.rootnf_in_tmd", c.sound, n.map fun n => ⟨n.fn, n.theorem_, n.sound⟩⟩

/-- The promise of `mathri_rootn_<acc>`: where a run does not fail, and a run fails only outside
`-4 ≤ n ≤ 4`. -/
def rootnPromise (f : IR.Fn2ND) : Acc → Prop
  | .cr => RootnSpec64CR f.run f.fails
  | .p n => RootnSpec64F f.run f.fails n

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

theorem rootnPromise_weaken {f : IR.Fn2ND} :
    ∀ {a b : Acc}, rootnPromise f a → a.le b → rootnPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x n hd hnf => Mathri.F64.RN64.close (h.1 x n hd hnf) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x n hd hnf => close64_mono (h.1 x n hd hnf) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def rootn : Family IR.Fn2ND where
  name := "rootn"
  progs := .f64n
  promise := rootnPromise
  weaken := rootnPromise_weaken
  doc := "for finite binary64 x != 0 and any int64_t n != 0 with x > 0 or n odd,
   mathri_rootn_pN(x, n) is within 2^N ulp of x^(1/n) (the real root, negative for x < 0), or
   +-inf where a value within 2^N ulp of it is beyond the largest finite binary64, and
   mathri_rootn_cr(x, n) is x^(1/n) correctly rounded to nearest-even; n = 0, zeros, infinities,
   NaN and x < 0 with n even follow ISO C Annex F (F.10.4.8). No search of the hardest cases
   exists: for n outside -4 to 4, mathri_rootn_cr may find that it cannot round x^(1/n): it then
   reports the call on stderr and exits."
  mayFail := some "n outside -4 to 4"

def ofRootn (c : CertifiedRootn) : Impl rootn :=
  ⟨c.fn, .p c.p, c.theorem_, none,
    ⟨fun x n hd _ => c.sound.1 x n hd, c.sound.2, fun x n _ _ => c.noFail x n⟩,
    some ⟨fun x n => c.noFail x n⟩⟩

def ofRootnCR (c : CertifiedRootnCR) : Impl rootn := ⟨c.fn, .cr, c.theorem_, none, c.sound, none⟩

/-- The interval version of `rootn`. -/
def rootnIn : InFamily IR.Fn2NDI where
  name := "rootn"
  progs := .f64n
  promise f := RootnSpec64In f.run f.fails
  doc := "for finite binary64 x != 0 and any int64_t n != 0 with x > 0 or n odd,
   mathri_rootn_in(x, n) is a strict enclosure [lo, hi] of x^(1/n), lo = hi exactly when x^(1/n)
   is a binary64, unless the run fails, which it does not for -4 <= n <= 4; n = 0, zeros,
   infinities, NaN and x < 0 with n even give the value of ISO C Annex F (F.10.4.8) at both ends."
  mayFail := some "n outside -4 to 4"

def ofRootnIn (c n : CertifiedRootnIn) : InImpl rootnIn :=
  ⟨c.fn, c.theorem_, none, c.sound, some ⟨n.fn, n.theorem_, n.sound⟩⟩

end Mathri.Rootn
