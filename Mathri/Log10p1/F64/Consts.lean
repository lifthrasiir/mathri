/-
The constants of the binary64 `log10p1` programs and their accuracy, from a 320-bit enclosure of
`log 10 = 3·log 2 + log(5/4)` (FloatLib's `log 2`, the series of `log(5/4)`):

* `C1h + C1l`, the double-double of `1/ln 10`, within `2^-110` (`c1_near`);
* `C2 = RN(-1/(2 ln 10))`, `C3 = RN(1/(3 ln 10))`, within `2^-56` (`c2_near`, `c3_near`);
* `LH + LL`, the double-double of `log10 2`, within `2^-108` (`lg_near`), `|LL| ≤ 2^-58`.
-/
module

public import Mathri.Log10p1.Spec
public import Mathri.F64.Ops
import Mathri.Real.Log2
import Mathri.Real.Exp2
import FloatLib.Numerics.Enclosure.Constants.Proof

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `C1h = RN(1/ln 10)`. -/
def wC1h : Nat := 0x3fdbcb7b1526e50e
/-- `C1l = RN(1/ln 10 - C1h)`. -/
def wC1l : Nat := 0x3c695355baaafad3
/-- `C2 = RN(-1/(2 ln 10))`. -/
def wC2d : Nat := 0xbfcbcb7b1526e50e
/-- `C3 = RN(1/(3 ln 10))`. -/
def wC3d : Nat := 0x3fc287a7636f435f
/-- `LH = RN(log10 2)`. -/
def wLH : Nat := 0x3fd34413509f79ff
/-- `LL = RN(log10 2 - LH)`. -/
def wLL : Nat := 0xbc49dc1da994fd21

/-- `log 2·2^320`, from below within two units. -/
def l2V : ℕ :=
  1480553391661173448385607439722553250922680800745876974795605978609098082859138712941075737848984

private theorem l2N_eq : FloatLib.Numerics.Enclosure.Constants.ln2Fixed 320 = l2V := by decide +kernel

/-- `⌊log (5/4)·2^320⌋ - 1`. -/
def l54N : ℕ :=
  476631732756504395814009463194771557407165358651614385837095370553116399452012144614732545735593

private theorem l54_mem : (l54N : ℝ) ≤ Real.log (5 / 4) * 2 ^ 320 ∧
    Real.log (5 / 4) * 2 ^ 320 ≤ l54N + 2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.log_mem_logSeries (5 / 4) (by norm_num) 110
  have a : ((l54N : ℚ) / 2 ^ 320) ≤ (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 110).lo := by
    decide +kernel
  have b : (FloatLib.Numerics.Enclosure.logSeries (5 / 4) 110).hi ≤ ((l54N + 2 : ℚ) / 2 ^ 320) := by
    decide +kernel
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  push_cast at a' b'
  push_cast at h1 h2
  have hp : (0 : ℝ) < 2 ^ 320 := by positivity
  constructor
  · rw [div_le_iff₀ hp] at a'
    exact a'.trans (mul_le_mul_of_nonneg_right h1 hp.le)
  · rw [le_div_iff₀ hp] at b'
    exact (mul_le_mul_of_nonneg_right h2 hp.le).trans b'

private theorem l2_mem : (l2V : ℝ) ≤ Real.log 2 * 2 ^ 320 ∧ Real.log 2 * 2 ^ 320 ≤ l2V + 2 := by
  obtain ⟨a1, a2⟩ := FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec 320
  rw [l2N_eq] at a1 a2
  exact ⟨a1, by linarith only [a2]⟩

theorem log10_eq' : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
  rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast; ring

/-- `log 10·2^320` between two integers. -/
theorem log10_mem320 : ((3 * l2V + l54N : ℕ) : ℝ) ≤ Real.log 10 * 2 ^ 320 ∧
    Real.log 10 * 2 ^ 320 ≤ ((3 * l2V + l54N + 8 : ℕ) : ℝ) := by
  obtain ⟨a1, a2⟩ := l2_mem
  obtain ⟨b1, b2⟩ := l54_mem
  rw [log10_eq']
  push_cast
  constructor <;> nlinarith only [a1, a2, b1, b2]

private theorem ln10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)

/-- `q` within `b` of `1/log 10`, from the enclosure, on rationals. -/
private theorem inv_near {q b : ℚ} (h1 : q - b ≤ 2 ^ 320 / (3 * l2V + l54N + 8 : ℚ))
    (h2 : 2 ^ 320 / (3 * l2V + l54N : ℚ) ≤ q + b) :
    |1 / Real.log 10 - q| ≤ b := by
  obtain ⟨k1, k2⟩ := log10_mem320
  have hp := ln10_pos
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

/-- `C1h + C1l` within `2^-110` of `1/ln 10`. -/
theorem c1_near : |1 / Real.log 10 - (7823553867474190 / 2 ^ 54 + 7128502086859475 / 2 ^ 109 : ℚ)| ≤
    (1 / 2 ^ 110 : ℚ) := by
  have := inv_near (q := 7823553867474190 / 2 ^ 54 + 7128502086859475 / 2 ^ 109) (b := 1 / 2 ^ 110)
    (by unfold l2V l54N; norm_num) (by unfold l2V l54N; norm_num)
  push_cast at this ⊢; exact this

/-- `C2` within `2^-56` of `-1/(2 ln 10)`. -/
theorem c2_near : |-(1 / Real.log 10) / 2 - (-7823553867474190 / 2 ^ 55 : ℚ)| ≤ (1 / 2 ^ 56 : ℚ) := by
  have := inv_near (q := 7823553867474190 / 2 ^ 54) (b := 1 / 2 ^ 55)
    (by unfold l2V l54N; norm_num) (by unfold l2V l54N; norm_num)
  push_cast at this ⊢
  rw [show -(1 / Real.log 10) / 2 - -7823553867474190 / 2 ^ 55 =
    -((1 / Real.log 10 - 7823553867474190 / 2 ^ 54) / 2) by ring, abs_neg, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [this]

/-- `C3` within `2^-56` of `1/(3 ln 10)`. -/
theorem c3_near : |1 / Real.log 10 / 3 - (5215702578316127 / 2 ^ 55 : ℚ)| ≤ (1 / 2 ^ 56 : ℚ) := by
  have := inv_near (q := 5215702578316127 * 3 / 2 ^ 55) (b := 1 / 2 ^ 55)
    (by unfold l2V l54N; norm_num) (by unfold l2V l54N; norm_num)
  push_cast at this ⊢
  rw [show 1 / Real.log 10 / 3 - 5215702578316127 / 2 ^ 55 =
    (1 / Real.log 10 - 5215702578316127 * 3 / 2 ^ 55) / 3 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith only [this]

/-- `1/ln 10` between two decimals. -/
theorem c_mem : 4342944819 / 10 ^ 10 < 1 / Real.log 10 ∧ 1 / Real.log 10 < 4342944820 / 10 ^ 10 := by
  have h := c1_near
  push_cast at h
  rw [abs_le] at h
  constructor <;> linarith only [h.1, h.2]

/-- `LH + LL` within `2^-108` of `log10 2`. -/
theorem lg_near : |Real.logb 10 2 - (5422874305198591 / 2 ^ 54 - 7278894375042337 / 2 ^ 111 : ℚ)| ≤
    (1 / 2 ^ 108 : ℚ) := by
  obtain ⟨k1, k2⟩ := log10_mem320
  obtain ⟨a1, a2⟩ := l2_mem
  have hp := ln10_pos
  push_cast at k1 k2
  have d0 : (0 : ℝ) < 3 * l2V + l54N := by unfold l2V l54N; norm_num
  have e : Real.logb 10 2 = (Real.log 2 * 2 ^ 320) / (Real.log 10 * 2 ^ 320) := by
    unfold Real.logb; field_simp
  rw [e]
  push_cast
  set A := Real.log 2 * 2 ^ 320
  set B := Real.log 10 * 2 ^ 320
  have hB : 0 < B := by positivity
  have q1 : (5422874305198591 / 2 ^ 54 - 7278894375042337 / 2 ^ 111 - 1 / 2 ^ 108 : ℝ) *
      (3 * l2V + l54N + 8) ≤ l2V := by unfold l2V l54N; norm_num
  have q2 : ((l2V : ℝ) + 2) ≤ (5422874305198591 / 2 ^ 54 - 7278894375042337 / 2 ^ 111 + 1 / 2 ^ 108) *
      (3 * l2V + l54N) := by unfold l2V l54N; norm_num
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hB]
    nlinarith only [q1, k2, a1, hB]
  · rw [sub_le_iff_le_add, div_le_iff₀ hB]
    nlinarith only [q2, k1, a2, hB]

theorem lg_mem : 30102 / 100000 < Real.logb 10 2 ∧ Real.logb 10 2 < 30104 / 100000 := by
  have h := lg_near
  push_cast at h
  rw [abs_le] at h
  constructor <;> linarith only [h.1, h.2]

set_option maxRecDepth 10000 in
/-- The words of the constants. -/
theorem consts_spec :
    (Fin64 (d64 wC1h) ∧ val (d64 wC1h) = ((7823553867474190 / 2 ^ 54 : ℚ) : ℝ)) ∧
    (Fin64 (d64 wC1l) ∧ val (d64 wC1l) = ((7128502086859475 / 2 ^ 109 : ℚ) : ℝ)) ∧
    (Fin64 (d64 wC2d) ∧ val (d64 wC2d) = ((-7823553867474190 / 2 ^ 55 : ℚ) : ℝ)) ∧
    (Fin64 (d64 wC3d) ∧ val (d64 wC3d) = ((5215702578316127 / 2 ^ 55 : ℚ) : ℝ)) ∧
    (Fin64 (d64 wLH) ∧ val (d64 wLH) = ((5422874305198591 / 2 ^ 54 : ℚ) : ℝ)) ∧
    (Fin64 (d64 wLL) ∧ val (d64 wLL) = ((-7278894375042337 / 2 ^ 111 : ℚ) : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

end Mathri.Log10p1
