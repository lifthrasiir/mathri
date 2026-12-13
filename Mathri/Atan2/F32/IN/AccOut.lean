/-
The output of the accurate path of `atan2f_in`: `arcOut32T V` is the word of `V/2^190` truncated to
binary32 (`c32BitsT`), and it and the next word bracket `V/2^190` (`arcOut32T_spec`). When no
binary32 lies within the error of `V` from `f` (the axiom of the interval version), they are the
strict ends around `f` (`arcOut32T_enclX`).
-/
module

public import Mathri.Atan2.F32.CR.AccOut
public import Mathri.F32.EndsX

@[expose] public section

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

namespace Mathri.Atan2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Atan (aF)

/-- The binary32 word of `N/2^k` truncated. -/
def c32BitsT (N k : ℕ) : ℕ :=
  (N.log2 + 126 - k) * 2 ^ 23 + shiftRightJam N (N.log2 - 63) / 2 ^ 40

/-- **The truncated word and the next one bracket `N/2^k`**, both finite and positive. -/
private theorem c32BitsT_spec {N k : ℕ} (hk : k ≤ 224) (hlo : 2 ^ 160 ≤ N) (hhi : N < 2 ^ 225)
    (hk2 : 223 ≤ k) :
    Fin32 (ExecFloat.Binary.ofNatBits (c32BitsT N k) : Binary32) ∧
      Fin32 (ExecFloat.Binary.ofNatBits (c32BitsT N k + 1) : Binary32) ∧
      0 < val (ExecFloat.Binary.ofNatBits (c32BitsT N k) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (c32BitsT N k) : Binary32) ≤ (N : ℝ) / 2 ^ k ∧
      (N : ℝ) / 2 ^ k < val (ExecFloat.Binary.ofNatBits (c32BitsT N k + 1) : Binary32) ∧
      c32BitsT N k + 1 < 0x7f800000 := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 160 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hNL1 : 2 ^ L ≤ N := Nat.log2_self_le hN0
  have hNL2 : N < 2 ^ (L + 1) := Nat.lt_log2_self
  set H := N / 2 ^ (L - 23) with hH
  have hHj : shiftRightJam N (L - 63) / 2 ^ 40 = H := by
    rw [shiftRightJam_div_pow _ _ _ (by norm_num), hH, show L - 63 + 40 = L - 23 by omega]
  have hp : 0 < 2 ^ (L - 23) := by positivity
  have hH1 : 2 ^ 23 ≤ H := by
    rw [hH, Nat.le_div_iff_mul_le hp, ← pow_add, show 23 + (L - 23) = L by omega]; exact hNL1
  have hH2 : H < 2 ^ 24 := by
    rw [hH, Nat.div_lt_iff_lt_mul hp, ← pow_add, show 24 + (L - 23) = L + 1 by omega]; exact hNL2
  -- `H·2^(L-23) ≤ N < (H + 1)·2^(L-23)`
  have hb1 : H * 2 ^ (L - 23) ≤ N := Nat.div_mul_le_self N _
  have hb2 : N < (H + 1) * 2 ^ (L - 23) := by
    rw [hH]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hp
  have hb1' : (H : ℝ) * 2 ^ (L - 23) ≤ N := by exact_mod_cast hb1
  have hb2' : (N : ℝ) < (H + 1) * 2 ^ (L - 23) := by exact_mod_cast hb2
  -- the value of a word `E·2^23 + F` with `2^23 + F = M`: `M·2^(L - 23 - k)` for `E = L + 127 - k`
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hdiv : ∀ M : ℝ, M * (2 : ℝ) ^ (((L + 127 - k : ℕ) : ℤ) - 150) = M * 2 ^ (L - 23) / 2 ^ k := by
    intro M
    rw [show (((L + 127 - k : ℕ) : ℤ) - 150) = ((L - 23 : ℕ) : ℤ) - (k : ℤ) by omega,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    ring
  have hw : c32BitsT N k = (L + 127 - k) * 2 ^ 23 + (H - 2 ^ 23) := by
    unfold c32BitsT; rw [← hL, hHj]; omega
  obtain ⟨f0, v0⟩ := val32_ofNatBits_normal false (L + 127 - k) (H - 2 ^ 23) (by omega) (by omega)
    (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at f0 v0
  rw [show 2 ^ 23 + (H - 2 ^ 23) = H by omega, hdiv] at v0
  rw [hw]
  have hpos : 0 < (H : ℝ) * 2 ^ (L - 23) / 2 ^ k := by
    have : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    positivity
  rcases Nat.lt_or_ge (H + 1) (2 ^ 24) with h | h
  · obtain ⟨f1, v1⟩ := val32_ofNatBits_normal false (L + 127 - k) (H + 1 - 2 ^ 23) (by omega)
      (by omega) (by omega)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul] at f1 v1
    rw [show 2 ^ 23 + (H + 1 - 2 ^ 23) = H + 1 by omega, hdiv] at v1
    rw [show (L + 127 - k) * 2 ^ 23 + (H - 2 ^ 23) + 1 = (L + 127 - k) * 2 ^ 23 + (H + 1 - 2 ^ 23) by
      omega]
    refine ⟨f0, f1, by rw [v0]; exact hpos, ?_, ?_, by omega⟩
    · rw [v0]; exact div_le_div_of_nonneg_right hb1' hpk.le
    · rw [v1]; push_cast; exact div_lt_div_of_pos_right hb2' hpk
  · -- `H = 2^24 - 1`: the next word starts the next binade
    obtain ⟨f1, v1⟩ := val32_ofNatBits_normal false (L + 128 - k) 0 (by omega) (by omega) (by norm_num)
    simp only [Bool.false_eq_true, ite_false, zero_add, one_mul, add_zero] at f1 v1
    rw [show (L + 127 - k) * 2 ^ 23 + (H - 2 ^ 23) + 1 = (L + 128 - k) * 2 ^ 23 by omega]
    have e1 : ((2 ^ 23 : ℕ) : ℝ) * (2 : ℝ) ^ (((L + 128 - k : ℕ) : ℤ) - 150) =
        ((H + 1 : ℕ) : ℝ) * 2 ^ (L - 23) / 2 ^ k := by
      rw [show H + 1 = 2 ^ 24 by omega, show (((L + 128 - k : ℕ) : ℤ) - 150) =
        (((L + 127 - k : ℕ) : ℤ) - 150) + 1 by omega, zpow_add₀ (by norm_num), ← mul_assoc,
        mul_right_comm, show ((2 ^ 23 : ℕ) : ℝ) * 2 ^ (1 : ℤ) = ((2 ^ 24 : ℕ) : ℝ) by norm_num, hdiv]
    rw [e1] at v1
    refine ⟨f0, f1, by rw [v0]; exact hpos, ?_, ?_, by omega⟩
    · rw [v0]; exact div_le_div_of_nonneg_right hb1' hpk.le
    · rw [v1]; push_cast; exact div_lt_div_of_pos_right hb2' hpk

/-- The binary32 word of `V/2^190` truncated, for `2^130 ≤ V < 2^192`. -/
def arcOut32T (V : ℕ) : ℕ :=
  if 2 * aF ≤ V then c32BitsT (V * 2 ^ 33) 223 else c32BitsT (V * 2 ^ 34) 224

/-- **The truncated word and the next one bracket `V/2^190`.** -/
theorem arcOut32T_spec {V : ℕ} (hlo : 2 ^ 130 ≤ V) (hhi : V < 2 ^ 192) :
    Fin32 (ExecFloat.Binary.ofNatBits (arcOut32T V) : Binary32) ∧
      Fin32 (ExecFloat.Binary.ofNatBits (arcOut32T V + 1) : Binary32) ∧
      0 < val (ExecFloat.Binary.ofNatBits (arcOut32T V) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut32T V) : Binary32) ≤ (V : ℝ) / 2 ^ 190 ∧
      (V : ℝ) / 2 ^ 190 < val (ExecFloat.Binary.ofNatBits (arcOut32T V + 1) : Binary32) ∧
      arcOut32T V + 1 < 0x7f800000 := by
  unfold arcOut32T
  by_cases h : 2 * aF ≤ V
  · rw [ite_eq_left h]
    have e : ((V * 2 ^ 33 : ℕ) : ℝ) / 2 ^ 223 = (V : ℝ) / 2 ^ 190 := by
      push_cast; field_simp; norm_num
    rw [← e]
    exact c32BitsT_spec (by norm_num) (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 33) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi (by norm_num)) (by norm_num)) le_rfl
  · rw [ite_eq_right h]
    have e : ((V * 2 ^ 34 : ℕ) : ℝ) / 2 ^ 224 = (V : ℝ) / 2 ^ 190 := by
      push_cast; field_simp; norm_num
    rw [← e]
    have h1 : V < 2 ^ 191 := by unfold aF at h; omega
    exact c32BitsT_spec le_rfl (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 34) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by norm_num)) (by norm_num)) (by norm_num)

/-- **The ends of the accurate path**: if `V` is within `2^-130·f·F` of `f·F` (`F = 2^190`),
`2^-50 ≤ f ≤ 3.9`, and no binary32 lies within `2^-K·f` of `f`, `K ≤ 129`, the truncated word and
the next enclose `f` strictly. -/
theorem arcOut32T_enclX {V : ℕ} {f : ℝ} {K : ℕ} (hK : K ≤ 129) (hf0 : 1 / 2 ^ 50 ≤ f)
    (hf1 : f ≤ 39 / 10) (hV : |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130)
    (hT : ∀ z : Binary32, Fin32 z → f / 2 ^ K < |val z - f|) :
    EnclX (ExecFloat.Binary.ofNatBits (arcOut32T V)) (ExecFloat.Binary.ofNatBits (arcOut32T V + 1))
      f := by
  have hV' := abs_le.1 hV
  have hlo : 2 ^ 130 ≤ V := by
    have : (2 : ℝ) ^ 130 ≤ V := by linarith only [hV'.1, hf0]
    exact_mod_cast this
  have hhi : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hf1]
    exact_mod_cast this
  obtain ⟨f0, f1, p0, l0, l1, hw⟩ := arcOut32T_spec hlo hhi
  set v := (V : ℝ) / 2 ^ 190 with hv
  have hvf : |v - f| ≤ f / 2 ^ 130 := by
    have e : v - f = ((V : ℝ) - f * 2 ^ 190) / 2 ^ 190 := by rw [hv]; field_simp
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by norm_num)]
    calc |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130 := hV
      _ = f / 2 ^ 130 * 2 ^ 190 := by ring
  have hfp : 0 < f := lt_of_lt_of_le (by norm_num) hf0
  have hKf : f / 2 ^ 130 < f / 2 ^ K := by
    apply div_lt_div_of_pos_left hfp (by positivity)
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hK) (by norm_num)
  have hvf' := abs_le.1 hvf
  -- `lo < f < hi`
  set lo : Binary32 := ExecFloat.Binary.ofNatBits (arcOut32T V) with hlod
  set hi : Binary32 := ExecFloat.Binary.ofNatBits (arcOut32T V + 1) with hhid
  have hlf : val lo < f := by
    by_contra h; push Not at h
    have := hT lo f0
    rw [abs_of_nonneg (by linarith only [h])] at this
    linarith only [this, l0, hvf'.2, hKf]
  have hfh : f < val hi := by
    by_contra h; push Not at h
    have := hT hi f1
    rw [abs_of_nonpos (by linarith only [h])] at this
    linarith only [this, l1, hvf'.1, hKf]
  -- consecutive words: nothing strictly between
  have hwl : ExecFloat.Binary.toNatBits lo = arcOut32T V := F32.bits_lt32 _ (by omega)
  obtain ⟨-, nz⟩ := F32.next_spec f0 p0
  rw [hwl] at nz
  have he : Encl lo hi f := by
    refine ⟨.inr ⟨f0, hlf.le⟩, .inr ⟨f1, hfh.le⟩, fun z hz hl hh => ?_⟩
    rcases hl with hl | ⟨-, hl⟩
    · exact absurd (hl ▸ f0) (by decide)
    rcases hh with hh | ⟨-, hh⟩
    · exact absurd (hh ▸ f1) (by decide)
    exact absurd (nz z hz hl).2 (not_le.2 hh)
  refine enclX_pos he (lt_of_lt_of_le ?_ hf0) fun _ => encl_ne he (.inr ⟨f0, hlf⟩) (.inr ⟨f1, hfh⟩)
  norm_num

end Mathri.Atan2
