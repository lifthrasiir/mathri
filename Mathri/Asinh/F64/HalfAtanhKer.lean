/-
The half-angle kernel (`Mathri.Asinh.F64.Half`) of the binary64 `atanh` (`atHalf`), and its error
(`atHalf_spec`), for `a = |x|`, `2^-26 ≤ a ≤ 1 - 3·2^-53`:

    n = 1 + a,  D = 1 - a
    kk = (bits n - bits D + C) >> 52                    k = kk - 1023 ≥ 0,  C = (1023 + 1/4)·2^52
    P = 2^k,  s = fma(a, 1 + P, 1 - P)/fma(a, 1 - P, 1 + P)
    haEnd(log 2/2, Q, k, s, s)

`(1 + a)/(1 - a) = 2^k·z` with `z` in `[0.799, 1.751]`, and `s = (z - 1)/(z + 1)`; for `k = 0` it is `a`,
exactly.
-/
module

public import Mathri.Asinh.F64.HalfAtanhSel
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.Log.F64.CR.FastDD
import Mathri.Log2.Red
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `atanh a`, for `a = |x|`. -/
def atHalf (c : Nat) (Q : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let P := haP (atKK (d64 wOne64 + a) (d64 wOne64 - a))
  let s := ExecFloat.Binary.fma a (d64 wOne64 + P) (d64 wOne64 - P) /
    ExecFloat.Binary.fma a (d64 wOne64 - P) (d64 wOne64 + P)
  haEnd c Q (haK (atKK (d64 wOne64 + a) (d64 wOne64 - a))) s s

/-- `1 ± 2^k`, exactly. -/
private theorem one_pm {P : Binary64} {k : ℕ} (fP : Fin64 P) (vP : val P = 2 ^ (k : ℤ)) (hk : k ≤ 52) :
    Fin64 (d64 wOne64 + P) ∧ val (d64 wOne64 + P) = 1 + 2 ^ k ∧
      Fin64 (d64 wOne64 - P) ∧ val (d64 wOne64 - P) = 1 - 2 ^ k := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hp : (2 : ℤ) ^ k ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) hk
  have hp0 : (0 : ℤ) < 2 ^ k := by positivity
  rw [zpow_natCast] at vP
  have hpr : (2 : ℝ) ^ k ≤ 2 ^ 52 := by exact_mod_cast hp
  have hpr0 : (0 : ℝ) < 2 ^ k := by positivity
  have g1 : OnGrid (1 + 2 ^ k) := by
    have := onGrid_int (1 + 2 ^ k) (by rw [abs_lt]; constructor <;> linarith only [hp, hp0])
    push_cast at this; exact this
  have g2 : OnGrid (1 - 2 ^ k) := by
    have := onGrid_int (1 - 2 ^ k) (by rw [abs_lt]; constructor <;> linarith only [hp, hp0])
    push_cast at this; exact this
  obtain ⟨a1, a2⟩ := add_ex f1 fP (by rw [v1, vP]; exact g1) (by
    rw [v1, vP, abs_le]; constructor <;> linarith only [hpr, hpr0])
  obtain ⟨b1, b2⟩ := sub_ex f1 fP (by rw [v1, vP]; exact g2) (by
    rw [v1, vP, abs_le]; constructor <;> linarith only [hpr, hpr0])
  exact ⟨a1, by rw [a2, v1, vP], b1, by rw [b2, v1, vP]⟩

/-- The constant `log 2/2`, good to `0.31·hU`. -/
def wHalfLn2 : Nat := 0x3fd62e42fefa39ef

private theorem half_ln2 : ∃ C : ℚ, decodes wHalfLn2 C = true ∧ 0 ≤ C ∧ C ≤ 1 ∧
    |(C : ℝ) - Real.log 2 / 2| ≤ 31 / 100 * hU * (Real.log 2 / 2) := by
  refine ⟨6243314768165359 / 2 ^ 54, by decide +kernel, by norm_num, by norm_num, ?_⟩
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have h3 : 1 / 2 ^ 53 ≤ hU := by unfold hU; norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h4]

/-- `n` and `D` against `1 ± a`. -/
private theorem at_nD {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 1 - 3 / 2 ^ 53) :
    ∃ k : ℕ, k ≤ 52 ∧ (atKK (d64 wOne64 + a) (d64 wOne64 - a)).toNat = k + 1023 ∧
      799 / 1000 ≤ (1 + val a) / (2 ^ k * (1 - val a)) ∧
      (1 + val a) / (2 ^ k * (1 - val a)) ≤ 1751 / 1000 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hU1 : hU ≤ 1 / 2 ^ 50 := by unfold hU; norm_num
  have hU0 := hU_pos
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hM : 3 / 2 ^ 53 ≤ 1 - val a := by linarith only [h1]
  obtain ⟨fn, vn⟩ := add_ok f1 fa (by rw [v1, abs_of_pos (by linarith only [hA0])]; linarith only [h1])
  obtain ⟨fD, vD⟩ := sub_ok f1 fa (by rw [v1, abs_of_pos (by linarith only [hM])]; linarith only [hA0])
  rw [v1] at vn vD
  have rn := rel_round (x := 1 + val a) (rel_of_small (n := 1) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [hA0])]; linarith only [hA0])))
  have rD := rel_round (x := 1 - val a) (rel_of_small (n := 52) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [hM])]; exact le_trans (by norm_num) hM)))
  rw [← vn, Rel, abs_of_pos (show 0 < 1 + val a by linarith only [hA0])] at rn
  rw [← vD, Rel, abs_of_pos (show 0 < 1 - val a by linarith only [hM])] at rD
  have n0 : 1 ≤ val (d64 wOne64 + a) := by rw [vn]; exact rn_ge onGrid_one (by linarith only [hA0])
  have n1 : val (d64 wOne64 + a) ≤ 2 := by
    rw [vn]; exact rn_le (by simpa using onGrid_int 2 (by norm_num)) (by linarith only [h1])
  have g3 : OnGrid (3 / 2 ^ 53) := by
    obtain ⟨f3, v3⟩ := of_decodes (w := 0x3cb8000000000000) (q := 3 / 2 ^ 53) (by decide +kernel)
    push_cast at v3
    exact v3 ▸ onGrid_val f3
  have D0 : 3 / 2 ^ 53 ≤ val (d64 wOne64 - a) := by rw [vD]; exact rn_ge g3 hM
  have D1 : val (d64 wOne64 - a) ≤ 1 := by rw [vD]; exact rn_le onGrid_one (by linarith only [hA0])
  obtain ⟨k, hk, hk52, z1, z2⟩ := atKK_spec fn fD n0 n1 D0 D1
  refine ⟨k, hk52, hk, ?_⟩
  rw [zpow_natCast] at z1 z2
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hDp : 0 < val (d64 wOne64 - a) := lt_of_lt_of_le (by norm_num) D0
  have hMp : 0 < 1 - val a := lt_of_lt_of_le (by norm_num) hM
  rw [le_div_iff₀ (mul_pos hP hDp)] at z1
  rw [div_le_iff₀ (mul_pos hP hDp)] at z2
  have q1 := mul_le_mul_of_nonneg_left (abs_le.1 rD).1 hP.le
  have q2 := mul_le_mul_of_nonneg_left (abs_le.1 rD).2 hP.le
  have hPM : 0 < 2 ^ k * (1 - val a) := mul_pos hP hMp
  have q3 := mul_le_mul_of_nonneg_right hU1 hPM.le
  have q4 := mul_le_mul_of_nonneg_right hU1 (show 0 ≤ 1 + val a by linarith only [hA0])
  obtain ⟨r1, r2⟩ := abs_le.1 rn
  constructor
  · rw [le_div_iff₀ hPM]; linarith only [z1, q1, q3, q4, r2, hPM, hA0]
  · rw [div_le_iff₀ hPM]; linarith only [z2, q2, q3, q4, r1, hPM, hA0]

/-- The quotient: `s ≈ x1/x2`, from the numerator `x1` and the denominator `x2`. -/
private theorem at_quot {a P : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 1 - 3 / 2 ^ 53)
    {k : ℕ} (hk52 : k ≤ 52) (hz1 : 2 ^ k * (1 - val a) ≤ 13 / 10 * (1 + val a)) (fP : Fin64 P) (vP : val P = 2 ^ (k : ℤ)) {x1 x2 : ℝ}
    (hx1 : x1 = val a * (1 + 2 ^ k) + (1 - 2 ^ k)) (hx2 : x2 = val a * (1 - 2 ^ k) + (1 + 2 ^ k))
    {s : Binary64} (es : s = ExecFloat.Binary.fma a (d64 wOne64 + P) (d64 wOne64 - P) /
      ExecFloat.Binary.fma a (d64 wOne64 - P) (d64 wOne64 + P)) :
    Fin64 s ∧ val s = Model.roundAt fmt (Model.roundAt fmt x1 / Model.roundAt fmt x2) ∧
      |val s - x1 / x2| ≤ 302 / 100 * hU * |x1 / x2| ∧
      (Model.roundAt fmt x1 / Model.roundAt fmt x2 = 0 ∨
        1 / 2 ^ 110 ≤ |Model.roundAt fmt x1 / Model.roundAt fmt x2|) := by
  have hU0 := hU_pos
  have hU1 := hU_le
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hM : 0 < 1 - val a := lt_of_lt_of_le (by norm_num) (by linarith only [h1] : 3 / 2 ^ 53 ≤ 1 - val a)
  obtain ⟨fA, vA, fB, vB⟩ := one_pm fP vP hk52
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hPM : 0 < 2 ^ k * (1 - val a) := mul_pos hP hM
  have e1 : x1 = (1 + val a) - 2 ^ k * (1 - val a) := by rw [hx1]; ring
  have e2 : x2 = (1 + val a) + 2 ^ k * (1 - val a) := by rw [hx2]; ring
  have hx20 : 1 ≤ x2 := by rw [e2]; linarith only [hPM, hA0]
  have hx21 : x2 ≤ 46 / 10 := by rw [e2]; linarith only [hz1, h1]
  have hx11 : |x1| ≤ x2 := by
    rw [e1, e2, abs_le]; constructor <;> linarith only [hPM, hA0]
  have f1 := fma_fin fa fA fB (big64 (by rw [vA, vB, ← hx1]; exact hx11.trans (by linarith only [hx21])))
  have f2 := fma_fin fa fB fA (big64 (by
    rw [vA, vB, ← hx2, abs_of_pos (show 0 < x2 by linarith only [hx20])]; linarith only [hx21]))
  have v1 := fma_val f1
  have v2 := fma_val f2
  rw [vA, vB, ← hx1] at v1
  rw [vA, vB, ← hx2] at v2
  have gx : x1 = 0 ∨ 1 / 2 ^ 78 ≤ |x1| := by
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val fa) (-26) (by
      rw [abs_of_pos hA0]; exact le_of_eq_of_le (by norm_num) h0)
    have e : x1 = ((m * (1 + 2 ^ k) + (1 - 2 ^ k) * 2 ^ 78 : ℤ) : ℝ) * (1 / 2 ^ 78) := by
      rw [hx1, hm, show (-26 : ℤ) - 52 = -78 by norm_num, show (2 : ℝ) ^ (-78 : ℤ) = 1 / 2 ^ 78 by norm_num]
      push_cast; ring
    rw [e]
    by_cases h : (m * (1 + 2 ^ k) + (1 - 2 ^ k) * 2 ^ 78 : ℤ) = 0
    · left; rw [h]; simp
    · right
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 78)]
      have : (1 : ℝ) ≤ |((m * (1 + 2 ^ k) + (1 - 2 ^ k) * 2 ^ 78 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      exact le_mul_of_one_le_left (by norm_num) this
  have r1 : Rel hU _ x1 := rel_round (rel_of_small (n := 78) (by norm_num) gx)
  have r2 : Rel hU _ x2 := rel_round (rel_of_small (n := 1) (by norm_num) (.inr (by
    rw [abs_of_pos (by linarith only [hx20])]; linarith only [hx20])))
  rw [← v1] at r1
  rw [← v2] at r2
  set nu : Binary64 := ExecFloat.Binary.fma a (d64 wOne64 + P) (d64 wOne64 - P)
  set de : Binary64 := ExecFloat.Binary.fma a (d64 wOne64 - P) (d64 wOne64 + P)
  have hde : 1 / 2 ≤ val de := by
    rw [Rel, abs_of_pos (show 0 < x2 by linarith only [hx20])] at r2
    have := mul_le_mul_of_nonneg_right hU1 (show 0 ≤ x2 by linarith only [hx20])
    linarith only [(abs_le.1 r2).1, this, hx20]
  have hdp : 0 < val de := by linarith only [hde]
  have hnu : |val nu| ≤ 2 ^ 22 := by
    have := r1.abs_le
    have h2 := mul_le_mul (show 1 + hU ≤ 2 by linarith only [hU1]) (hx11.trans hx21) (abs_nonneg _) (by norm_num)
    linarith only [this, h2]
  have hnd : |val nu / val de| ≤ 2 ^ 23 := by
    rw [abs_div, abs_of_pos hdp, div_le_iff₀ hdp]
    linarith only [hnu, hde]
  have hde0 : val de ≠ 0 := hdp.ne'
  obtain ⟨fs, vs⟩ := div_ok f1 f2 hde0 (hnd.trans (by norm_num))
  have hq0 : val nu / val de = 0 ∨ 1 / 2 ^ 110 ≤ |val nu / val de| := by
    rcases gx with h | h
    · left
      have := r1.abs_le
      rw [h, abs_zero, mul_zero] at this
      rw [abs_eq_zero.1 (le_antisymm this (abs_nonneg _)), zero_div]
    · right
      have h2 := abs_sub_abs_le_abs_sub x1 (val nu)
      rw [abs_sub_comm] at h2
      have h3 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg x1)
      have h4 : 1 / 2 ^ 79 ≤ |val nu| := by
        have h5 : (1 : ℝ) / 2 ^ 79 = 1 / 2 ^ 78 / 2 := by norm_num
        rw [h5]; linarith only [h2, h3, r1, h]
      have h6 : val de ≤ 2 ^ 22 := by
        have := r2.abs_le
        rw [abs_of_pos (show 0 < x2 by linarith only [hx20])] at this
        have h7 := mul_le_mul (show 1 + hU ≤ 2 by linarith only [hU1]) hx21 (by linarith only [hx20]) (by norm_num)
        linarith only [this, h7, le_abs_self (val de)]
      rw [abs_div, abs_of_pos hdp, le_div_iff₀ hdp]
      have h8 : (1 : ℝ) / 2 ^ 110 * 2 ^ 22 ≤ 1 / 2 ^ 79 := by norm_num
      have h9 := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 110)
      linarith only [h4, h8, h9]
  have rs : Rel hU (val (nu / de)) (val nu / val de) := by
    rw [vs]; exact rel_round (rel_of_small (n := 110) (by norm_num) hq0)
  have hs := rel_div hU0 hU1 (by linarith only [hx20]) r1 r2 rs
  rw [es, ← v1, ← v2]
  exact ⟨fs, vs, hs, hq0⟩

/-- **`atanh`'s kernel**: within `(1.01·ε + 3.9·hU)` of `artanh a`, relatively. -/
theorem atHalf_spec {Q : Binary64 → Binary64} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a ≤ 1 - 3 / 2 ^ 53) :
    Fin64 (atHalf wHalfLn2 Q a) ∧ |val (atHalf wHalfLn2 Q a) - Real.artanh (val a)| ≤
      (101 / 100 * ε + 39 / 10 * hU) * Real.artanh (val a) := by
  have hU0 := hU_pos
  have hU1 := hU_le
  obtain ⟨C, hC, hC0, hC1, hCe⟩ := half_ln2
  obtain ⟨k, hk52, hk, z1, z2⟩ := at_nD fa h0 h1
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hM : 0 < 1 - val a := lt_of_lt_of_le (by norm_num) (by linarith only [h1] : 3 / 2 ^ 53 ≤ 1 - val a)
  obtain ⟨fP, vP, fK, vK⟩ := haPK_spec hk (hk52.trans (by norm_num))
  unfold atHalf
  simp only []
  set kk := atKK (d64 wOne64 + a) (d64 wOne64 - a)
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = val a * (1 + 2 ^ k) + (1 - 2 ^ k) := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2 : ℝ, x2 = val a * (1 - 2 ^ k) + (1 + 2 ^ k) := ⟨_, rfl⟩
  have e1 : x1 = (1 + val a) - 2 ^ k * (1 - val a) := by rw [hx1]; ring
  have e2 : x2 = (1 + val a) + 2 ^ k * (1 - val a) := by rw [hx2]; ring
  have hz1 : 2 ^ k * (1 - val a) ≤ 13 / 10 * (1 + val a) := by
    have h2 := mul_pos hP hM
    rw [le_div_iff₀ h2] at z1
    linarith only [z1, hA0]
  obtain ⟨s, es⟩ : ∃ s : Binary64, s = ExecFloat.Binary.fma a (d64 wOne64 + haP kk) (d64 wOne64 - haP kk) /
    ExecFloat.Binary.fma a (d64 wOne64 - haP kk) (d64 wOne64 + haP kk) := ⟨_, rfl⟩
  obtain ⟨fs, vs, hs, hq0⟩ := at_quot fa h0 h1 hk52 hz1 fP vP hx1 hx2 es
  rw [← es]
  clear es
  -- `z`
  set z := (1 + val a) / (2 ^ k * (1 - val a)) with hz
  have hs0 : x1 / x2 = (z - 1) / (z + 1) := by
    rw [e1, e2, hz]; field_simp
  have hF : Real.artanh (val a) = ((k : ℤ) : ℝ) * Real.log 2 / 2 + Real.artanh (x1 / x2) := by
    rw [hs0, ← half_split (by linarith only [z1]) (k : ℤ), Real.artanh_eq_half_log
      ⟨by linarith only [hA0], by linarith only [hM]⟩, zpow_natCast]
    rw [show 2 ^ k * z = (1 + val a) / (1 - val a) by rw [hz]; field_simp]; ring
  have hs2 : |x1 / x2| ≤ 2733 / 10000 := by
    rw [hs0, abs_le]
    have : 0 < z + 1 := by linarith only [z1]
    constructor
    · rw [le_div_iff₀ this]; linarith only [z1]
    · rw [div_le_iff₀ this]; linarith only [z2]
  have vL : val s = 1 * val s := (one_mul _).symm
  have hsη := mul_le_mul_of_nonneg_right (show 302 / 100 * hU ≤ 1 / 2 ^ 18 by linarith only [hU1])
    (abs_nonneg (x1 / x2))
  have hs3 : |val s| ≤ 2735 / 10000 := by
    have := abs_sub_abs_le_abs_sub (val s) (x1 / x2)
    linarith only [this, hs, hsη, hs2]
  have hs4 : val s = 0 ∨ 1 / 2 ^ 200 ≤ |val s| := by
    rcases hq0 with h | h
    · left; rw [vs, h]; exact roundAt_of_onGrid onGrid_zero
    · right
      have h2 := rel_round (rel_of_small (n := 110) (by norm_num) (.inr h))
      rw [← vs] at h2
      have h4 := abs_sub_abs_le_abs_sub (Model.roundAt fmt x1 / Model.roundAt fmt x2) (val s)
      rw [abs_sub_comm] at h4
      have h3 := mul_le_mul_of_nonneg_right hU1 (abs_nonneg (Model.roundAt fmt x1 / Model.roundAt fmt x2))
      have h5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 110 / 2 := by norm_num
      linarith only [h2, h3, h5, h4, h]
  obtain ⟨fi, bi, ei⟩ := haInner hQ le_rfl one_le_two fs fs vL hs4 hs3
  have hκ0 : 0 ≤ ε + 132 / 100 * hU := by positivity
  have hκ1 : ε + 132 / 100 * hU ≤ 1 / 2 ^ 12 := by linarith only [hε, hU1]
  have hF0 : 0 ≤ Real.artanh (val a) := by
    have := le_artanh hA0.le (by linarith only [hM]); linarith only [this, hA0]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- `s = a`
    subst hk0
    have x1a : x1 = 2 * val a := by rw [hx1]; norm_num; ring
    have x2a : x2 = 2 := by rw [hx2]; norm_num
    have n1 : Model.roundAt fmt x1 = 2 * val a := by
      rw [x1a]; exact roundAt_of_onGrid (onGrid_two_mul (onGrid_val fa))
    have d1 : Model.roundAt fmt x2 = 2 := by
      rw [x2a]; exact roundAt_of_onGrid (by simpa using onGrid_int 2 (by norm_num))
    have sa : val s = val a := by
      rw [vs, n1, d1, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact roundAt_of_onGrid (onGrid_val fa)
    rw [sa] at hs3 ei
    rw [abs_of_pos hA0] at hs3
    have hi := (abs_le.1 (ei)).1
    have la := le_artanh hA0.le (by linarith only [hM])
    have h5 : 1 / 2 ^ 100 ≤ |((0 : ℕ) : ℝ) * C + val (ExecFloat.Binary.fma (s * (s * s)) (Q (s * s)) s)| := by
      rw [Nat.cast_zero, zero_mul, zero_add]
      refine le_trans ?_ (le_abs_self _)
      rw [abs_of_pos hA0] at hi
      have h6 := mul_le_mul_of_nonneg_right hκ1 hA0.le
      have h7 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 26 / 2 := by norm_num
      linarith only [hi, h6, la, h0, h7]
    obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (by norm_num) fi bi h5
    refine ⟨fy, ?_⟩
    rw [Nat.cast_zero] at ry
    have := half_zero hU0 hU1 hκ0 hκ1 (le_refl (0 : ℝ)) (by norm_num) zero_le_one hA0.le
      (s := val a) (s0 := val a) (by
        have e : val a = (z - 1) / (z + 1) := by rw [← hs0, x1a, x2a]; ring
        have := (abs_le.1 hs2).2
        rwa [hs0, ← e] at this) (one_mul _).symm (by simp) (fun _ => ei) ry
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hF0)
    linarith only [hε0, hU0]
  · have hkZ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk0
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have h5 : 1 / 2 ^ 100 ≤ |(k : ℝ) * C + val (ExecFloat.Binary.fma (s * (s * s)) (Q (s * s)) s)| := by
      refine le_trans ?_ (le_abs_self _)
      have hl := Real.log_two_gt_d9
      have c1 : 34 / 100 ≤ (C : ℝ) := by
        have h6 := mul_le_mul_of_nonneg_right hU1 (by linarith only [hl] : 0 ≤ Real.log 2 / 2)
        have h7 := Real.log_two_lt_d9
        linarith only [(abs_le.1 hCe).1, h6, hl, h7]
      have c2 := mul_le_mul_of_nonneg_right hk1 (by linarith only [c1] : (0 : ℝ) ≤ C)
      have a1 := artanh_abs_le (hs3.trans (by norm_num))
      have a2 := mul_le_mul hκ1 (show 1 * |val s| ≤ 1 by linarith only [hs3])
        (by rw [one_mul]; exact abs_nonneg _) (by norm_num)
      have h7 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 100 := by norm_num
      linarith only [c1, c2, a1, a2, hs3, (abs_le.1 ei).1, (abs_le.1 a1).1, h7]
    obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (hk52.trans (by norm_num)) fi bi h5
    refine ⟨fy, ?_⟩
    have := half_atanh (k := (k : ℤ)) (z := z) (s0 := x1 / x2) hU0 hU1 hκ0 hκ1
      (by positivity : 0 ≤ 302 / 100 * hU) (by linarith only [hU1]) hkZ z1 z2 hs0 hF hCe hs
      (fun _ => ei) (by rw [Int.cast_natCast]; exact ry)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hF0)
    linarith only [hε0, hU0]

end Mathri.Asinh
