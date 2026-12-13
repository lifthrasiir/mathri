/-
The tiny branch of `atan2f`: for `x > 0` and `0 < Q = y/x < 2^-26`, `RN(atan Q)` is the binary32
rounding of `p`, the binary64 below `q0 = RN64(Q)`.

* `mid_far`: a quotient `Q = a/b` of binary32 values is a binary32 midpoint `(2k + 1)·2^(c-1)` or
  at least `min(Q, 2^(c-1))/2^24` away from it: `Q - μ` is a nonzero integer multiple of
  `2^min(α, c-1+β)` over `b = B·2^β` (`a = A·2^α`).
* `rn32_const_below`: so binary32 rounding is constant on `[Q·(1 - 2^-50), Q)`: if `Q` is a
  midpoint, everything just below it rounds down; otherwise no midpoint is within `2^-49·Q` of it.
* `atan` and `p` both lie there: `Q - Q³ ≤ atan Q < Q`, and `p` is `q0` less one or half an ulp.
-/
module

import Mathri.Hypot.F32.CR.Round
import Mathri.Real.Atan
public import Mathri.F64.EFT
public import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- A positive binary32 value is `A·2^α` with `0 < A < 2^24`. -/
theorem grid_pos {v : ℝ} (h : F32.OnGrid v) (hv : 0 < v) :
    ∃ A α : ℤ, v = A * 2 ^ α ∧ 0 < A ∧ A < 2 ^ 24 := by
  obtain ⟨m, e, rfl, hm, -⟩ := h
  have hm0 : (0 : ℝ) < m := by
    by_contra h0; push Not at h0
    have := mul_nonpos_of_nonpos_of_nonneg h0 (F32.two_zpow_pos e).le
    linarith only [this, hv]
  refine ⟨m, e, rfl, by exact_mod_cast hm0, ?_⟩
  have := (abs_lt.1 hm).2; exact this

/-- `2^m·N` with an integer `N ≠ 0` is at least `2^m` in magnitude. -/
private theorem int_mul_pow_ge {N : ℤ} (hN : N ≠ 0) (m : ℤ) : (2 : ℝ) ^ m ≤ |(N : ℝ) * 2 ^ m| := by
  rw [abs_mul, abs_of_pos (F32.two_zpow_pos m)]
  have : (1 : ℝ) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
  nlinarith only [this, F32.two_zpow_pos m]

/-- **A quotient of binary32 values and a binary32 midpoint.** -/
theorem mid_far {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (ha0 : 0 < a) (hb0 : 0 < b)
    (k c : ℤ) (hne : a / b ≠ (2 * k + 1) * 2 ^ (c - 1)) :
    min (a / b / 2 ^ 24) (2 ^ (c - 1) / 2 ^ 24) ≤ |a / b - (2 * k + 1) * 2 ^ (c - 1)| := by
  obtain ⟨A, α, rfl, hA0, hA1⟩ := grid_pos ha ha0
  obtain ⟨B, β, rfl, hB0, hB1⟩ := grid_pos hb hb0
  set m := min α (c - 1 + β) with hm
  have hpb := F32.two_zpow_pos β
  have hB : (0 : ℝ) < B := by exact_mod_cast hB0
  have hA : (0 : ℝ) < A := by exact_mod_cast hA0
  set N : ℤ := A * 2 ^ (α - m).toNat - (2 * k + 1) * B * 2 ^ (c - 1 + β - m).toNat with hN
  have h1 : (2 : ℝ) ^ α = 2 ^ ((α - m).toNat : ℤ) * 2 ^ m := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  have h2 : (2 : ℝ) ^ (c - 1 + β) = 2 ^ ((c - 1 + β - m).toNat : ℤ) * 2 ^ m := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  have hdiff : (A : ℝ) * 2 ^ α / (B * 2 ^ β) - (2 * k + 1) * 2 ^ (c - 1) =
      (N : ℝ) * 2 ^ m / (B * 2 ^ β) := by
    have e2 : (2 : ℝ) ^ (c - 1) * 2 ^ β = 2 ^ (c - 1 + β) := (zpow_add₀ (by norm_num) _ _).symm
    rw [zpow_natCast] at h1 h2
    have hR : (N : ℝ) * 2 ^ m = A * 2 ^ α - (2 * k + 1) * B * (2 ^ (c - 1) * 2 ^ β) := by
      rw [hN, e2, h1, h2]; push_cast; ring
    rw [hR]; field_simp
  have hN0 : N ≠ 0 := by
    intro h0
    apply hne
    have := hdiff
    rw [h0, Int.cast_zero, zero_mul, zero_div] at this
    linarith only [this]
  have hden : 0 < (B : ℝ) * 2 ^ β := mul_pos hB hpb
  rw [hdiff, abs_div, abs_of_pos hden]
  have hge := int_mul_pow_ge hN0 m
  have hm' : m = α ∨ m = c - 1 + β := by rw [hm]; omega
  rcases hm' with hmα | hmc
  · -- `2^α/(B·2^β) = Q/A ≥ Q/2^24`
    refine le_trans (min_le_left _ _) ?_
    rw [div_le_div_iff₀ (by positivity) hden]
    have hAle : (A : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hA1.le
    calc (A : ℝ) * 2 ^ α / (B * 2 ^ β) * (B * 2 ^ β) = A * 2 ^ α := by field_simp
      _ ≤ 2 ^ 24 * 2 ^ α := mul_le_mul_of_nonneg_right hAle (F32.two_zpow_pos α).le
      _ = 2 ^ 24 * 2 ^ m := by rw [hmα]
      _ ≤ |(N : ℝ) * 2 ^ m| * 2 ^ 24 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hge (by positivity)
  · -- `2^(c-1+β)/(B·2^β) = 2^(c-1)/B ≥ 2^(c-1)/2^24`
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by positivity) hden]
    have hBle : (B : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hB1.le
    have e2 : (2 : ℝ) ^ (c - 1 + β) = 2 ^ (c - 1) * 2 ^ β := zpow_add₀ (by norm_num) _ _
    calc (2 : ℝ) ^ (c - 1) * (B * 2 ^ β) = B * (2 ^ (c - 1) * 2 ^ β) := by ring
      _ ≤ 2 ^ 24 * (2 ^ (c - 1) * 2 ^ β) := mul_le_mul_of_nonneg_right hBle (by positivity)
      _ = 2 ^ 24 * 2 ^ m := by rw [hmc, e2]
      _ ≤ |(N : ℝ) * 2 ^ m| * 2 ^ 24 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hge (by positivity)

/-- **Rounding is constant just below `Q`**, when every binary32 midpoint other than `Q` is far
from it. -/
private theorem rn32_const_below {Q : ℝ} (hQ : 0 < Q)
    (hfar : ∀ k c : ℤ, Q ≠ (2 * k + 1) * 2 ^ (c - 1) →
      min (Q / 2 ^ 24) (2 ^ (c - 1) / 2 ^ 24) ≤ |Q - (2 * k + 1) * 2 ^ (c - 1)|)
    {z1 z2 : ℝ} (h1 : Q * (1 - 1 / 2 ^ 50) ≤ z1) (h1' : z1 < Q) (h2 : Q * (1 - 1 / 2 ^ 50) ≤ z2)
    (h2' : z2 < Q) :
    Model.roundAt F32.fmt z1 = Model.roundAt F32.fmt z2 := by
  obtain ⟨E, hE1, hE2⟩ := F32.exists_binade hQ.ne'
  rw [abs_of_pos hQ] at hE1 hE2
  set c : ℤ := max (E - 23) (-149) with hc
  have hc149 : -149 ≤ c := le_max_right _ _
  have hg := F32.two_zpow_pos c
  have hQc : Q < 2 ^ (c + 24) :=
    lt_of_lt_of_le hE2 (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hQlo : c = -149 ∨ (2 : ℝ) ^ (c + 23) ≤ Q := by
    rcases le_total (E - 23) (-149) with h | h
    · left; rw [hc, max_eq_right h]
    · right; rw [hc, max_eq_left h, show E - 23 + 23 = E by ring]; exact hE1
  have e24 : (2 : ℝ) ^ (c + 24) = 2 ^ 24 * 2 ^ c := by rw [zpow_add₀ (by norm_num)]; ring
  have e23 : (2 : ℝ) ^ (c + 23) = 2 ^ 23 * 2 ^ c := by rw [zpow_add₀ (by norm_num)]; ring
  have ec1 : (2 : ℝ) ^ (c - 1) = 2 ^ c / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
  set t := Q / 2 ^ c with ht
  have hQt : Q = t * 2 ^ c := by rw [ht]; field_simp
  have ht0 : 0 < t := div_pos hQ hg
  have ht24 : t < 2 ^ 24 := by rw [ht, div_lt_iff₀ hg, ← e24]; exact hQc
  set K := ⌊t⌋ with hK
  have hK0 : (K : ℝ) ≤ t := Int.floor_le t
  have hK1 : t < K + 1 := Int.lt_floor_add_one t
  have hK0' : 0 ≤ K := Int.floor_nonneg.2 ht0.le
  have hK24 : K < 2 ^ 24 := by
    have : (K : ℝ) < 2 ^ 24 := lt_of_le_of_lt hK0 ht24
    exact_mod_cast this
  have hK23 : c = -149 ∨ 2 ^ 23 ≤ K := by
    rcases hQlo with h | h
    · exact .inl h
    · right
      have : (2 : ℝ) ^ 23 ≤ t := by rw [ht, le_div_iff₀ hg, ← e23]; exact h
      exact Int.le_floor.2 (by exact_mod_cast this)
  -- the width of the interval is small against a step
  have hw : Q / 2 ^ 50 < 2 ^ c / 4 := by
    have : Q / 2 ^ 50 < 2 ^ (c + 24) / 2 ^ 50 := div_lt_div_of_pos_right hQc (by positivity)
    rw [e24] at this; linarith only [this, hg]
  -- every `z` in the interval rounds to `R`
  suffices key : ∃ R : ℝ, ∀ z, Q * (1 - 1 / 2 ^ 50) ≤ z → z < Q → Model.roundAt F32.fmt z = R by
    obtain ⟨R, hR⟩ := key
    rw [hR z1 h1 h1', hR z2 h2 h2']
  have hfarK := hfar K c
  have hμ : ((2 * K + 1 : ℤ) : ℝ) * 2 ^ (c - 1) = (K + 1 / 2) * 2 ^ c := by
    rw [ec1]; push_cast; ring
  have hmin : Q / 2 ^ 49 ≤ min (Q / 2 ^ 24) (2 ^ (c - 1) / 2 ^ 24) := by
    refine le_min (div_le_div_of_nonneg_left hQ.le (by positivity) (by norm_num)) ?_
    rw [ec1, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [e24] at hQc
    nlinarith only [hQc, hg]
  by_cases hmid : t = K + 1 / 2
  · -- `Q` is a midpoint: everything just below rounds down to `K·2^c`
    refine ⟨K * 2 ^ c, fun z hz1 hz2 => ?_⟩
    have hQK : Q - K * 2 ^ c = 2 ^ c / 2 := by rw [hQt, hmid]; ring
    refine Mathri.Hypot.F32.round32_eq hc149 hK0' hK24.le ?_ ?_ ?_
    · rcases hK23 with h | h
      · exact .inl h
      · exact .inr h
    · rw [abs_lt]; constructor <;> nlinarith only [hz1, hz2, hQK, hw, hg]
    · right; right; nlinarith only [hz1, hQK, hw, hg]
  · -- `Q` is not a midpoint
    have hne : Q ≠ ((2 * K + 1 : ℤ) : ℝ) * 2 ^ (c - 1) := by
      rw [hμ, hQt]; intro h
      exact hmid (mul_right_cancel₀ hg.ne' h)
    have hd := hfarK (by exact_mod_cast hne)
    have hμ' : (2 * (K : ℝ) + 1) * 2 ^ (c - 1) = (K + 1 / 2) * 2 ^ c := by rw [ec1]; ring
    rw [hμ'] at hd
    have hd' : Q / 2 ^ 49 ≤ |Q - (K + 1 / 2) * 2 ^ c| := hmin.trans hd
    rcases lt_or_gt_of_ne hmid with hlt | hgt
    · -- below the midpoint: `RN = K·2^c`
      refine ⟨K * 2 ^ c, fun z hz1 hz2 => ?_⟩
      have hneg : Q - (K + 1 / 2) * 2 ^ c < 0 := by rw [hQt]; nlinarith only [hlt, hg]
      rw [abs_of_neg hneg] at hd'
      have hQK0 : 0 ≤ Q - K * 2 ^ c := by rw [hQt]; nlinarith only [hK0, hg]
      refine Mathri.Hypot.F32.round32_eq hc149 hK0' hK24.le ?_ ?_ ?_
      · rcases hK23 with h | h
        · exact .inl h
        · exact .inr h
      · rw [abs_lt]; constructor <;> nlinarith only [hz1, hz2, hd', hQK0, hw, hg, hQ]
      · right; right; nlinarith only [hz1, hQK0, hw, hg]
    · -- above the midpoint: `RN = (K + 1)·2^c`
      refine ⟨(K + 1 : ℤ) * 2 ^ c, fun z hz1 hz2 => ?_⟩
      have hpos : 0 < Q - (K + 1 / 2) * 2 ^ c := by rw [hQt]; nlinarith only [hgt, hg]
      rw [abs_of_pos hpos] at hd'
      have hQK1 : Q - (K + 1) * 2 ^ c < 0 := by rw [hQt]; nlinarith only [hK1, hg]
      refine Mathri.Hypot.F32.round32_eq hc149 (by omega) (by omega) ?_ ?_ ?_
      · rcases hK23 with h | h
        · exact .inl h
        · right; omega
      · push_cast; rw [abs_lt]; constructor <;> nlinarith only [hz1, hz2, hd', hQK1, hw, hg, hQ]
      · rcases hK23 with h | h
        · exact .inl h
        · right; left; omega

/-! ## The binary64 below `q0` -/

/-- A positive binary64 at least `2^-1022` is normal: `q = (2^52 + w mod 2^52)·2^(⌊w/2^52⌋ - 1075)`. -/
theorem word_pos {q : Binary64} (hf : Fin64 q) (hq : (2 : ℝ) ^ (-1022 : ℤ) ≤ val q) :
    ExecFloat.Binary.toNatBits q < 2 ^ 63 ∧ 1 ≤ ExecFloat.Binary.toNatBits q / 2 ^ 52 ∧
      val q = wordAbs (ExecFloat.Binary.toNatBits q) := by
  set w := ExecFloat.Binary.toNatBits q with hw
  have hpos : 0 < val q := lt_of_lt_of_le (F64.two_zpow_pos _) hq
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := q) (by omega)
    rw [abs_of_pos hpos] at this
    exact lt_irrefl _ (lt_of_le_of_lt hq this)
  have hs : w < 2 ^ 63 := by
    by_contra h
    have := (sign_word hf h52).2 (by omega)
    linarith only [this, hpos]
  have hv := val_word hf h52
  rw [← hw, ite_eq_left hs, one_mul, Nat.mod_eq_of_lt hs] at hv
  rw [Nat.mod_eq_of_lt hs] at h52
  exact ⟨hs, by omega, hv⟩

/-- The binary64 below a positive normal `q`: its word less one, within `[q·(1 - 2^-52),
q·(1 - 2^-53)]`. -/
theorem pred_spec {q : Binary64} (hf : Fin64 q) (hq : (2 : ℝ) ^ (-1000 : ℤ) ≤ val q) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ∧
      val q * (1 - 1 / 2 ^ 52) ≤
        val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ≤
        val q * (1 - 1 / 2 ^ 53) := by
  obtain ⟨hs, hE1, hv⟩ := word_pos hf
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hq)
  set w := ExecFloat.Binary.toNatBits q with hw
  have hE2 : 2 ≤ w / 2 ^ 52 := by
    by_contra h
    have hb := (wordAbs_bounds w).2
    rw [← hv] at hb
    have : (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-1000 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (lt_of_le_of_lt hq (lt_of_lt_of_le hb this))
  have hE' : w / 2 ^ 52 ≤ 2046 := by have := (fin_iff_word64 q).1 hf; omega
  obtain ⟨hpf, hpv⟩ := Mathri.Hypot.F32.word_val (v := w - 1) (by omega) (by omega) (by omega)
  refine ⟨hpf, ?_⟩
  rw [hpv, hv]
  unfold wordAbs
  set e : ℤ := ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 with he
  have hp := F64.two_zpow_pos e
  by_cases h0 : w % 2 ^ 52 = 0
  · -- `q = 2^52·2^e`, the one below is `(2^53 - 1)·2^(e-1)`
    have h1 : (w - 1) / 2 ^ 52 = w / 2 ^ 52 - 1 := by omega
    have h2 : (w - 1) % 2 ^ 52 = 2 ^ 52 - 1 := by omega
    rw [h1, h2, h0]
    have e1 : (((w / 2 ^ 52 - 1 : ℕ) : ℤ) - 1075) = e - 1 := by rw [he]; omega
    rw [e1, zpow_sub_one₀ (by norm_num)]
    push_cast
    constructor <;> nlinarith only [hp]
  · have h1 : (w - 1) / 2 ^ 52 = w / 2 ^ 52 := by omega
    have h2 : (w - 1) % 2 ^ 52 = w % 2 ^ 52 - 1 := by omega
    rw [h1, h2, ← he]
    have hlt : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    have hn : ((2 ^ 52 + (w % 2 ^ 52 - 1) : ℕ) : ℝ) = ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) - 1 := by
      rw [show 2 ^ 52 + (w % 2 ^ 52 - 1) = 2 ^ 52 + w % 2 ^ 52 - 1 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hn]
    have hN1 : (2 : ℝ) ^ 52 + 1 ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
      have : 2 ^ 52 + 1 ≤ 2 ^ 52 + w % 2 ^ 52 := by omega
      exact_mod_cast this
    have hN2 : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 53 - 1 := by
      have h : 2 ^ 52 + w % 2 ^ 52 + 1 ≤ 2 ^ 53 := by omega
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast at this ⊢; linarith only [this]
    set n := ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ)
    constructor <;> nlinarith only [hp, hN1, hN2]

/-! ## The tiny branch -/

/-- **The tiny branch**: for positive binary32 values `a ≤ b` with `Q = a/b < 2^-26`, `q0 = RN64(Q)`,
the binary64 below `q0` rounds to binary32 as `atan Q` does. -/
theorem tiny_round {a b : ℝ} (ha : F32.OnGrid a) (hb : F32.OnGrid b) (ha0 : 0 < a) (hb0 : 0 < b)
    (hQ : a / b < 1 / 2 ^ 26) (hQlo : (2 : ℝ) ^ (-300 : ℤ) ≤ a / b) {q : Binary64} (hf : Fin64 q)
    (hqv : val q = Model.roundAt fmt (a / b)) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ∧
      0 ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64) ≤ val q ∧
      Model.roundAt F32.fmt
        (val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits q - 1) : Binary64)) =
      Model.roundAt F32.fmt (Real.arctan (a / b)) := by
  set Q := a / b with hQd
  have hQ0 : 0 < Q := div_pos ha0 hb0
  -- `q` is within `2^-53·Q + η` of `Q`
  have hqe : |val q - Q| ≤ u * Q + η := by
    rw [hqv]; have := roundAt_err Q; rwa [abs_of_pos hQ0] at this
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ Q / 2 ^ 700 := by
    have : η ≤ (2 : ℝ) ^ (-300 : ℤ) / 2 ^ 700 := by norm_num
    exact this.trans (div_le_div_of_nonneg_right hQlo (by positivity))
  have hq1 := (abs_le.1 hqe).1
  have hq2 := (abs_le.1 hqe).2
  rw [hu] at hq1 hq2
  have hqlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ val q := by
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-300 : ℤ) / 2 := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hh : Q / 2 ≤ val q := by
      have : Q / 2 ^ 700 ≤ Q / 4 := div_le_div_of_nonneg_left hQ0.le (by norm_num) (by norm_num)
      linarith only [hq1, hη, this, hQ0]
    exact this.trans ((div_le_div_of_nonneg_right hQlo (by norm_num)).trans hh)
  obtain ⟨hpf, hp1, hp2⟩ := pred_spec hf hqlo
  have hq0 : 0 < val q := lt_of_lt_of_le (F64.two_zpow_pos _) hqlo
  refine ⟨hpf, by nlinarith only [hp1, hq0], by nlinarith only [hp2, hq0], rn32_const_below hQ0 (fun k c h => mid_far ha hb ha0 hb0 k c h) ?_ ?_ ?_ ?_⟩
  · nlinarith only [hp1, hq1, hη, hQ0]
  · nlinarith only [hp2, hq2, hη, hQ0]
  · -- `atan Q ≥ Q/(1 + Q²) ≥ Q·(1 - Q²)`
    have h := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
    have hQ2 : Q ^ 2 ≤ 1 / 2 ^ 52 := by
      have := pow_le_pow_left₀ hQ0.le hQ.le 2; norm_num at this ⊢; linarith only [this]
    have : Q * (1 - 1 / 2 ^ 50) ≤ Q / (1 + Q ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hQ2, hQ0]
    linarith only [this, h]
  · exact Real.arctan_lt_self hQ0

end Mathri.Atan2
