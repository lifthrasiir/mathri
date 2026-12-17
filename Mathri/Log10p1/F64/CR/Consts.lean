/-
The fixed-point constants of `1/ln 10` in the accurate paths of the binary64 `log10p1_cr`, each
enclosed from `log 10·2^320` (`Mathri.Log10p1.log10_mem320`):

* `iC256 = ⌊2^256/ln 10⌋`, within `2^-256` of `1/ln 10` after scaling (the small path);
* `iC130 ≈ 2^130/ln 10`, within one unit (the tiny path, normal results);
* `iC128s ≈ 2^128/ln 10 - 1.12`, below `2^128/ln 10` by `0.75` to `2.25` units (the tiny path,
  subnormal results, which round half up and need a value from below).
-/
module

public import Mathri.Log10p1.F64.Consts

@[expose] public section

namespace Mathri.Log10p1

set_option exponentiation.threshold 2000

/-- `q` within `b` of `1/log 10`, from the enclosure, on rationals. -/
private theorem inv_near' {q b : ℚ} (h1 : q - b ≤ 2 ^ 320 / (3 * l2V + l54N + 8 : ℚ))
    (h2 : 2 ^ 320 / (3 * l2V + l54N : ℚ) ≤ q + b) :
    |1 / Real.log 10 - q| ≤ b := by
  obtain ⟨k1, k2⟩ := log10_mem320
  have hp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  push_cast at k1 k2
  have d0 : (0 : ℝ) < 3 * l2V + l54N := by unfold l2V l54N; norm_num
  have h1' := (Rat.cast_le (K := ℝ)).2 h1
  have h2' := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h1' h2'
  have u1 : (2 : ℝ) ^ 320 / (3 * l2V + l54N + 8) ≤ 1 / Real.log 10 := by
    rw [div_le_div_iff₀ (by linarith only [d0]) hp]; linarith only [k2]
  have u2 : 1 / Real.log 10 ≤ (2 : ℝ) ^ 320 / (3 * l2V + l54N) := by
    rw [div_le_div_iff₀ hp d0]; linarith only [k1]
  rw [abs_le]; constructor <;> linarith only [u1, u2, h1', h2']

/-- `⌊2^256/ln 10⌋`. -/
def iC256 : ℕ := 50287865403815339155522804078225183539835376082784427263724169827245271503518

/-- `≈ 2^130/ln 10`. -/
def iC130 : ℕ := 591131016970964831446213836082554320996

/-- `≈ 2^128/ln 10 - 1.12`. -/
def iC128s : ℕ := 147782754242741207861553459020638580248

theorem iC256_near : |1 / Real.log 10 - (iC256 : ℝ) / 2 ^ 256| ≤ 1 / 2 ^ 256 := by
  have := inv_near' (q := iC256 / 2 ^ 256) (b := 1 / 2 ^ 256)
    (by unfold l2V l54N iC256; norm_num) (by unfold l2V l54N iC256; norm_num)
  push_cast at this ⊢; exact this

theorem iC130_near : |1 / Real.log 10 - (iC130 : ℝ) / 2 ^ 130| ≤ 1 / 2 ^ 130 := by
  have := inv_near' (q := iC130 / 2 ^ 130) (b := 1 / 2 ^ 130)
    (by unfold l2V l54N iC130; norm_num) (by unfold l2V l54N iC130; norm_num)
  push_cast at this ⊢; exact this

theorem iC128s_mem : (iC128s : ℝ) / 2 ^ 128 + 3 / 2 ^ 130 ≤ 1 / Real.log 10 ∧
    1 / Real.log 10 ≤ (iC128s : ℝ) / 2 ^ 128 + 9 / 2 ^ 130 := by
  have := inv_near' (q := iC128s / 2 ^ 128 + 6 / 2 ^ 130) (b := 3 / 2 ^ 130)
    (by unfold l2V l54N iC128s; norm_num) (by unfold l2V l54N iC128s; norm_num)
  push_cast at this
  rw [abs_le] at this
  constructor <;> linarith only [this.1, this.2]

end Mathri.Log10p1
