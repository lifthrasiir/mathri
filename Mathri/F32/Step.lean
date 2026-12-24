/-
The nearest multiple of `2^-s` by adding a binary32 constant: `kf = z + C` with `C = c·2^-s`,
`c ≈ 1.5·2^23`, is rounded to a multiple `n·2^-s`, `2^23 ≤ n ≤ 2^24`. So `kf - C` is the nearest multiple
of `2^-s` to `z`, exactly, and the low bits of `kf`'s word are those of `n` (`step_spec`): a table
index one addition after the argument. For `z = x` itself the difference `x - (kf - C)` is exact too
(`step_sub`).
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Rounding `y·2^e` with `y ∈ [2^23, 2^24]` gives `n·2^e`, `n` a nearest integer to `y`. -/
theorem round_int_ge {y : ℝ} (e : ℤ) (he : -149 ≤ e) (hylo : 2 ^ 23 ≤ y) (hyhi : y ≤ 2 ^ 24) :
    ∃ n : ℤ, Model.roundAt fmt (y * 2 ^ e) = n * 2 ^ e ∧ |(n : ℝ) - y| ≤ 1 / 2 ∧ 2 ^ 23 ≤ n ∧
      n ≤ 2 ^ 24 := by
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  obtain ⟨n0, hn0a, hn0b⟩ : ∃ n0 : ℤ, (n0 : ℝ) ≤ y + 1 / 2 ∧ y + 1 / 2 < n0 + 1 :=
    ⟨⌊y + 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hn0lo : (2 ^ 23 : ℝ) ≤ n0 := by
    have : (2 ^ 23 - 1 : ℝ) < n0 := by linarith only [hylo, hn0b]
    have h : (2 ^ 23 - 1 : ℤ) < n0 := by exact_mod_cast this
    exact_mod_cast (by omega : (2 ^ 23 : ℤ) ≤ n0)
  have hn0hi : (n0 : ℝ) ≤ 2 ^ 24 := by
    have : (n0 : ℝ) < 2 ^ 24 + 1 := by linarith only [hyhi, hn0a]
    have h : n0 < (2 ^ 24 + 1 : ℤ) := by exact_mod_cast this
    exact_mod_cast (by omega : n0 ≤ (2 ^ 24 : ℤ))
  have hn0g : OnGrid ((n0 : ℝ) * 2 ^ e) := by
    refine onGrid_of_int_le n0 e ?_ (by omega)
    rw [abs_le]; constructor
    · have : (0 : ℤ) ≤ n0 := by exact_mod_cast (by linarith only [hn0lo] : (0 : ℝ) ≤ n0)
      omega
    · exact_mod_cast hn0hi
  have hnear : |Model.roundAt fmt (y * 2 ^ e) - y * 2 ^ e| ≤ 1 / 2 * 2 ^ e := by
    refine (round_nearest hn0g _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right
      (by rw [abs_le]; constructor <;> linarith only [hn0b, hn0a]) hp.le
  have hpow : ∀ k : ℤ, 0 ≤ k → k ≤ 24 →
      Model.roundAt fmt ((2 : ℝ) ^ k * 2 ^ e) = 2 ^ k * 2 ^ e := by
    intro k hk0 hk1
    rw [← zpow_add₀ (by norm_num), show ((2 : ℝ) ^ (k + e)) = ((1 : ℤ) : ℝ) * 2 ^ (k + e) by simp,
      roundAt_int_mul 1 (k + e) (by norm_num) (by omega)]
  have hlo : (2 : ℝ) ^ (23 : ℤ) * 2 ^ e ≤ Model.roundAt fmt (y * 2 ^ e) := by
    have h := Model.roundAt_mono fmt (mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ^ (23 : ℤ) ≤ y by norm_num; linarith only [hylo]) hp.le)
    rwa [hpow 23 (by norm_num) (by norm_num)] at h
  have hhi : Model.roundAt fmt (y * 2 ^ e) ≤ (2 : ℝ) ^ (24 : ℤ) * 2 ^ e := by
    have h := Model.roundAt_mono fmt (mul_le_mul_of_nonneg_right
      (show y ≤ (2 : ℝ) ^ (24 : ℤ) by norm_num; linarith only [hyhi]) hp.le)
    rwa [hpow 24 (by norm_num) (by norm_num)] at h
  have hge : (2 : ℝ) ^ (23 + e) ≤ |Model.roundAt fmt (y * 2 ^ e)| := by
    rw [zpow_add₀ (by norm_num), abs_of_pos (lt_of_lt_of_le (by positivity) hlo)]; exact hlo
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt _) (23 + e) hge
  rw [show 23 + e - 23 = e by ring] at hn
  rw [hn] at hlo hhi hnear
  have hlo' : (2 : ℝ) ^ (23 : ℤ) ≤ n := le_of_mul_le_mul_right hlo hp
  have hhi' : (n : ℝ) ≤ 2 ^ (24 : ℤ) := le_of_mul_le_mul_right hhi hp
  rw [← sub_mul, abs_mul, abs_of_pos hp] at hnear
  refine ⟨n, hn, le_of_mul_le_mul_right hnear hp, ?_, ?_⟩
  · have : ((2 ^ 23 : ℤ) : ℝ) ≤ n := by
      rw [show ((2 ^ 23 : ℤ) : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num]; exact hlo'
    exact_mod_cast this
  · have : (n : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by
      rw [show ((2 ^ 24 : ℤ) : ℝ) = (2 : ℝ) ^ (24 : ℤ) by norm_num]; exact hhi'
    exact_mod_cast this

/-! ## Words -/

theorem bits_eq_of_val {x y : Binary32} (hv : val x = val y) (h0 : val y ≠ 0) :
    ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-- The low seven bits of the word of `n·2^-s`, `2^23 ≤ n ≤ 2^24`. -/
theorem word_low {t : Binary32} {n : ℤ} {s : ℕ} (hs : s ≤ 100) (hv : val t = n * 2 ^ (-(s : ℤ)))
    (hlo : 2 ^ 23 ≤ n) (hhi : n ≤ 2 ^ 24) : (ExecFloat.Binary.toNatBits t : ℤ) % 128 = n % 128 := by
  have h2 : (0 : ℝ) < 2 ^ (-(s : ℤ)) := by positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have key : ∀ (E F : ℕ), 0 < E → E < 255 → F < 2 ^ 23 →
      ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 150) = n * 2 ^ (-(s : ℤ)) →
      ExecFloat.Binary.toNatBits t = E * 2 ^ 23 + F := by
    intro E F h0 h1 hF he
    obtain ⟨-, v⟩ := val32_ofNatBits_normal false E F h0 h1 hF
    simp only [Bool.false_eq_true, ite_false, one_mul, zero_add] at v
    rw [bits_eq_of_val (hv.trans (he.symm.trans v.symm))
      (by rw [v, he]; exact (mul_pos hn h2).ne')]
    exact toNatBits_ofNatBits32 _ (by omega)
  rcases lt_or_eq_of_le hhi with h | h
  · obtain ⟨F, hF⟩ : ∃ F : ℕ, n = 2 ^ 23 + F := ⟨(n - 2 ^ 23).toNat, by omega⟩
    rw [key (150 - s) F (by omega) (by omega) (by omega)
      (by rw [hF, show ((150 - s : ℕ) : ℤ) - 150 = -(s : ℤ) by omega]; push_cast; ring)]
    push_cast; omega
  · rw [key (151 - s) 0 (by omega) (by omega) (by omega)
      (by rw [h, show ((151 - s : ℕ) : ℤ) - 150 = -(s : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]
          push_cast; ring)]
    push_cast; omega

/-! ## The reduction -/

/-- **The nearest multiple of `2^-s`** to `z`, from `kf = RN(z + c·2^-s)`. -/
theorem step_spec {kf C : Binary32} {z : ℝ} {c : ℤ} {s : ℕ} (hs : s ≤ 100) (hC : Fin32 C)
    (vC : val C = c * 2 ^ (-(s : ℤ))) (hk : Fin32 kf)
    (vk : val kf = Model.roundAt fmt (z + c * 2 ^ (-(s : ℤ))))
    (h1 : 2 ^ 23 ≤ z * 2 ^ s + c) (h2 : z * 2 ^ s + c ≤ 2 ^ 24) (hc1 : 2 ^ 23 ≤ c) (hc2 : c ≤ 2 ^ 24) :
    ∃ K : ℤ, Fin32 (kf - C) ∧ val (kf - C) = K * 2 ^ (-(s : ℤ)) ∧ |z * 2 ^ s - K| ≤ 1 / 2 ∧
      (ExecFloat.Binary.toNatBits kf : ℤ) % 128 = (K + c) % 128 ∧ |K| ≤ 2 ^ 23 := by
  have hp : (2 : ℝ) ^ s * 2 ^ (-(s : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  obtain ⟨n, hn, hd, hlo, hhi⟩ := round_int_ge (y := z * 2 ^ s + c) (-(s : ℤ)) (by omega) h1 h2
  rw [show (z * 2 ^ s + c) * 2 ^ (-(s : ℤ)) = z + c * 2 ^ (-(s : ℤ)) by
    linear_combination z * hp, ← vk] at hn
  have hK : |n - c| ≤ 2 ^ 23 := by rw [abs_le]; constructor <;> omega
  have hg : OnGrid (val kf - val C) := by
    rw [hn, vC, ← sub_mul]
    have := onGrid_of_int_le (n - c) (-(s : ℤ)) (hK.trans (by norm_num)) (by omega)
    push_cast at this; exact this
  have hf : Fin32 (kf - C) := sub_fin hk hC (by
    rw [hn, vC, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-(s : ℤ)))]
    have a : |(n : ℝ) - c| ≤ 2 ^ 23 := by
      have := (Int.cast_le (R := ℝ)).2 hK; push_cast at this; norm_num at this ⊢; exact this
    have b : (2 : ℝ) ^ (-(s : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    refine (mul_le_mul a b (by positivity) (by norm_num)).trans ?_
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num]; norm_num)
  refine ⟨n - c, hf, ?_, ?_, ?_, hK⟩
  · rw [sub_exact hf hg, hn, vC]; push_cast; ring
  · rw [abs_sub_comm] at hd; push_cast
    rwa [show z * 2 ^ s - (n - c) = z * 2 ^ s + c - n by ring]
  · rw [word_low hs hn hlo hhi]; congr 1; ring

/-- **The remainder is exact** for `z = x` itself. -/
theorem step_sub {x d : Binary32} {K : ℤ} {s : ℕ} (hs : s ≤ 100) (hx : Fin32 x) (hd : Fin32 d)
    (vd : val d = K * 2 ^ (-(s : ℤ))) (hK : |val x * 2 ^ s - K| ≤ 1 / 2) :
    Fin32 (x - d) ∧ val (x - d) = val x - K * 2 ^ (-(s : ℤ)) ∧
      |val (x - d)| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) := by
  have hp : (2 : ℝ) ^ s * 2 ^ (-(s : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  have h0 : (0 : ℝ) < 2 ^ (-(s : ℤ)) := by positivity
  have hb : |val x - K * 2 ^ (-(s : ℤ))| ≤ 1 / 2 * 2 ^ (-(s : ℤ)) := by
    rw [show val x - K * 2 ^ (-(s : ℤ)) = (val x * 2 ^ s - K) * 2 ^ (-(s : ℤ)) by
      linear_combination (-val x) * hp, abs_mul, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_right hK h0.le
  have hf : Fin32 (x - d) := sub_fin hx hd (by
    rw [vd]
    refine hb.trans ?_
    have : (2 : ℝ) ^ (-(s : ℤ)) ≤ 2 ^ (127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, h0])
  have hg : OnGrid (val x - val d) := by
    rw [vd]
    by_cases hA : (2 : ℝ) ^ (-(s : ℤ) - 1) ≤ |val x|
    · obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) _ hA
      rw [show -(s : ℤ) - 1 - 23 = -(s : ℤ) - 24 by ring] at hm
      have e24 : (2 : ℝ) ^ (-(s : ℤ)) = 2 ^ 24 * 2 ^ (-(s : ℤ) - 24) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; norm_num; ring
      have hq : (0 : ℝ) < 2 ^ (-(s : ℤ) - 24) := by positivity
      have e : val x - K * 2 ^ (-(s : ℤ)) = ((m - K * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-(s : ℤ) - 24) := by
        rw [hm, e24]; push_cast; ring
      rw [e] at hb ⊢
      refine onGrid_of_int_le _ _ ?_ (by omega)
      rw [abs_mul, abs_of_pos hq, e24, ← mul_assoc] at hb
      have := le_of_mul_le_mul_right hb hq
      rw [← Int.cast_abs] at this
      have h3 : ((|m - K * 2 ^ 24| : ℤ) : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by
        push_cast at this ⊢; linarith only [this]
      exact_mod_cast h3
    · have h1 : |val x * 2 ^ s| < 1 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s)]
        have h2 : (2 : ℝ) ^ (-(s : ℤ) - 1) * 2 ^ s = 1 / 2 := by
          rw [zpow_sub₀ (by norm_num)]; rw [zpow_one]; linear_combination (1 / 2) * hp
        rw [← h2]; exact mul_lt_mul_of_pos_right (not_le.1 hA) (by positivity)
      have hK0 : K = 0 := by
        have a := abs_lt.1 h1
        have b := abs_le.1 hK
        have c1 : (-1 : ℝ) < K := by linarith only [a.1, b.2]
        have c2 : (K : ℝ) < 1 := by linarith only [a.2, b.1]
        have c1' : (-1 : ℤ) < K := by exact_mod_cast c1
        have c2' : K < 1 := by exact_mod_cast c2
        omega
      rw [hK0]; simpa using onGrid_val hx
  have hv : val (x - d) = val x - K * 2 ^ (-(s : ℤ)) := by rw [sub_exact hf hg, vd]
  exact ⟨hf, hv, by rw [hv]; exact hb⟩

end Mathri.F32
