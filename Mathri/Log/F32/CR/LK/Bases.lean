/-
The bases of the kernel `LK`: `λ = 1 / log b` and `λ·log 2` in rational intervals, for base e
(`λ = 1`), 2 (`λ·log 2 = 1`) and 10 (`λ·log 2 = log10 2`), and for `λ = 1/2` (`atanhf`, half a logarithm).
-/
module

public import Mathri.Log.F32.CR.LK.Check
import Mathri.Log10.Real
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Log.LK

/-- The intervals `[a, b]` of `λ` and `[c1, c2]` of `λ·log 2`. -/
structure Box where
  a : ℚ
  b : ℚ
  c1 : ℚ
  c2 : ℚ

def boxE : Box := ⟨1, 1, Mathri.Real.ln2Lo, Mathri.Real.ln2Hi⟩

def boxH : Box := ⟨1 / 2, 1 / 2, Mathri.Real.ln2Lo / 2, Mathri.Real.ln2Hi / 2⟩

def box2 : Box :=
  ⟨1917670637729674084946755258930051709 / 2 ^ 120, 1917670637729674084946755258930051710 / 2 ^ 120,
    1, 1⟩

def box10 : Box :=
  ⟨577276383760707843209193199299369454 / 2 ^ 120, 577276383760707843209193199299369455 / 2 ^ 120,
    400137497807575639648484801758215752 / 2 ^ 120, 400137497807575639648484801758215753 / 2 ^ 120⟩

theorem enclE : Encl 1 boxE.a boxE.b boxE.c1 boxE.c2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [boxE, one_mul]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact h1
  · exact h2

theorem enclH : Encl (1 / 2) boxH.a boxH.b boxH.c1 boxH.c2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [boxH]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · push_cast; linarith only [h1]
  · push_cast; linarith only [h2]

theorem encl2 : Encl (1 / Real.log 2) box2.a box2.b box2.c1 box2.c2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have h0 := Mathri.Real.log2_pos
  have e : 1 / Real.log 2 * Real.log 2 = 1 := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [box2, e]
  · norm_num
  · norm_num
  · rw [le_div_iff₀ h0]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    unfold Mathri.Real.ln2Hi; norm_num
  · rw [div_le_iff₀ h0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    unfold Mathri.Real.ln2Lo; norm_num
  · norm_num
  · norm_num

theorem encl10 : Encl (1 / Real.log 10) box10.a box10.b box10.c1 box10.c2 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  obtain ⟨g1, g2⟩ := Mathri.Log10.lg2_256
  have h0 := Mathri.Real.log2_pos
  have hc : 1 / Real.log 10 * Real.log 2 = Real.logb 10 2 := by unfold Real.logb; ring
  have hl : 1 / Real.log 10 = Real.logb 10 2 / Real.log 2 := by rw [← hc]; field_simp
  have k1 : (box10.c1 : ℝ) + 1 / 2 ^ 130 ≤ Real.logb 10 2 := by
    rw [← mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 ^ 256 by positivity)]
    refine le_trans ?_ g1
    unfold box10 Mathri.Log10.lg2N256; norm_num
  have k2 : Real.logb 10 2 + 1 / 2 ^ 130 ≤ (box10.c2 : ℝ) := by
    rw [← mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 ^ 256 by positivity), add_mul]
    refine (add_le_add_left g2.le _).trans ?_
    unfold box10 Mathri.Log10.lg2N256; norm_num
  have hp : (0 : ℝ) < 1 / 2 ^ 130 := by positivity
  refine ⟨by unfold box10; norm_num, by unfold box10; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hl, le_div_iff₀ h0]
    refine (mul_le_mul_of_nonneg_left h2 (by unfold box10; positivity)).trans ?_
    rw [← mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 ^ 256 by positivity)]
    refine le_trans ?_ g1
    unfold box10 Mathri.Real.ln2Hi Mathri.Log10.lg2N256; norm_num
  · rw [hl, div_le_iff₀ h0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by unfold box10; positivity))
    rw [← mul_le_mul_iff_of_pos_right (show (0 : ℝ) < 2 ^ 256 by positivity)]
    refine g2.le.trans ?_
    unfold box10 Mathri.Real.ln2Lo Mathri.Log10.lg2N256; norm_num
  · rw [hc]; linarith only [k1, hp]
  · rw [hc]; linarith only [k2, hp]

end Mathri.Log.LK
