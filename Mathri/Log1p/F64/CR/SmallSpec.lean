/-
**The accurate path of the binary64 `log1p_cr` for `2^-54 ≤ |x| < 2^-26` rounds right**
(`lpSmall_spec`, axiom `Mathri.TMD.log1p_tmd_small`): `N` is within `2^-161·|log1p x|·2^224` of
`|log1p x|·2^224` (`Mathri.Log1p.lpS_series`), and `c64Bits` gives `±RN(N/2^224)`.
-/
module

public import Mathri.Log1p.F64.CR.Small
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Log1p.Real
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of a finite `x` with `2^-54 ≤ |x| < 2^-26`. -/
theorem lpS_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    969 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 996 ∧
      (lpSu (ExecFloat.Binary.toNatBits x) : ℝ) = |val x| * 2 ^ 106 ∧
      val x = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |val x| := by
  obtain ⟨-, hE0, -, hxa, -, hsg⟩ :=
    arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 54).trans hlo)
  set w := ExecFloat.Binary.toNatBits x with hw
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  have hE1 : 969 ≤ arcE w := by
    by_contra h
    have hE : (arcE w : ℤ) = 968 := by omega
    rw [hE] at hxa
    have : (arcM w : ℝ) < 2 ^ 53 := by exact_mod_cast hM2
    have e : (2 : ℝ) ^ ((968 : ℤ) - 1075) = 1 / 2 ^ 107 := by norm_num
    rw [e] at hxa
    have : |val x| < 1 / 2 ^ 54 := by
      rw [hxa]; have := mul_lt_mul_of_pos_right this (by norm_num : (0 : ℝ) < 1 / 2 ^ 107)
      linarith only [this]
    linarith only [this, hlo]
  have hE2 : arcE w ≤ 996 := by
    by_contra h
    have k1 : (2 : ℝ) ^ 52 * 2 ^ ((arcE w : ℤ) - 1075) ≤ |val x| := by
      rw [hxa]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) (by positivity)
    have k2 : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ 52 * 2 ^ ((arcE w : ℤ) - 1075) := by
      rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
        show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]
      have hb : (997 : ℤ) ≤ arcE w := by exact_mod_cast (show 997 ≤ arcE w by omega)
      exact zpow_le_zpow_right₀ (by norm_num) (by
        generalize ((arcE w : ℕ) : ℤ) = E at hb ⊢; linarith only [hb])
    linarith only [k1, k2, hhi]
  refine ⟨hE1, hE2, ?_, hsg⟩
  unfold lpSu
  rw [hxa]
  push_cast
  rw [← zpow_natCast, Nat.cast_sub hE1, mul_assoc]
  congr 1
  rw [show (2 : ℝ) ^ 106 = 2 ^ (106 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; push_cast; ring

/-- `±RN(u)` with the sign as a factor. -/
private theorem lpS_roundAt_sgn (s : Bool) (u : ℝ) :
    (if s then -1 else 1) * Model.roundAt fmt u = Model.roundAt fmt ((if s then -1 else 1) * u) := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

/-- `N` against `|log1p x|·2^224`, signed. -/
private theorem lpSN_err {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    |(if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * (lpSN (ExecFloat.Binary.toNatBits x) : ℝ) -
        Real.log (1 + val x) * 2 ^ 224| ≤ |Real.log (1 + val x)| * 2 ^ 224 / 2 ^ 161 := by
  obtain ⟨-, -, hu, hsg⟩ := lpS_word hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set a := |val x| with had
  have ha : 0 ≤ a := abs_nonneg _
  set u := lpSu w with hud
  have h3 := lpSA_bd (k := 3) (by norm_num) hu ha
  have h4 := lpSA_bd (k := 4) (by norm_num) hu ha
  have h5 := lpSA_bd (k := 5) (by norm_num) hu ha
  have h6 := lpSA_bd (k := 6) (by norm_num) hu ha
  have h7 := lpSA_bd (k := 7) (by norm_num) hu ha
  simp only [Nat.cast_ofNat] at h3 h4 h5 h6 h7
  obtain ⟨sp, sn⟩ := lpS_series hlo hhi h3 h4 h5 h6 h7
  have hP : (lpSP u : ℝ) = a * 2 ^ 224 + lpSA u 3 + lpSA u 5 + lpSA u 7 := by
    unfold lpSP; push_cast; rw [hu]; ring
  have hQ : (lpSQ u : ℝ) = a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6 := by
    unfold lpSQ; push_cast; rw [hu]; ring
  by_cases hs : arcS w
  · have hN : lpSN w = lpSP u + lpSQ u := by unfold lpSN; rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hx' : val x = -a := by rw [hsg, hs]; simp
    rw [hs, ite_eq_left_of_eq_true _ _ (eq_true rfl), hN, hx']
    push_cast
    rw [hP, hQ, show -1 * (a * 2 ^ 224 + (lpSA u 3 : ℝ) + lpSA u 5 + lpSA u 7 +
        (a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6)) - Real.log (1 + -a) * 2 ^ 224 =
        -(((a * 2 ^ 224 + (lpSA u 3 : ℝ) + lpSA u 5 + lpSA u 7) +
        (a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6)) - -Real.log (1 + -a) * 2 ^ 224) by ring, abs_neg]
    exact sn
  · have hs' : arcS w = false := by simpa using hs
    have hx' : val x = a := by rw [hsg, hs']; simp
    obtain ⟨-, -, -, -, -, -, p2⟩ := lpS_pows ha hhi
    obtain ⟨p3, p4, p5, p6, -, -, -⟩ := lpS_pows ha hhi
    have hQP : (lpSQ u : ℝ) ≤ lpSP u := by
      rw [hP, hQ]
      have z3 : (0 : ℝ) ≤ lpSA u 3 := Nat.cast_nonneg _
      have z5 : (0 : ℝ) ≤ lpSA u 5 := Nat.cast_nonneg _
      have z7 : (0 : ℝ) ≤ lpSA u 7 := Nat.cast_nonneg _
      have q2 := mul_le_mul_of_nonneg_right p2 (by norm_num : (0 : ℝ) ≤ 2 ^ 223)
      have q4 := mul_le_mul_of_nonneg_right p4 (by norm_num : (0 : ℝ) ≤ 2 ^ 224 / 4)
      have q6 := mul_le_mul_of_nonneg_right p6 (by norm_num : (0 : ℝ) ≤ 2 ^ 224 / 6)
      have e4 : a ^ 4 * 2 ^ 224 / 4 = a ^ 4 * (2 ^ 224 / 4) := by ring
      have e6 : a ^ 6 * 2 ^ 224 / 6 = a ^ 6 * (2 ^ 224 / 6) := by ring
      have hs : a / 2 ^ 26 * 2 ^ 223 + a / 2 ^ 52 * (2 ^ 224 / 4) + a / 2 ^ 52 * (2 ^ 224 / 6) ≤
          a * 2 ^ 224 := by nlinarith only [ha]
      linarith only [z3, z5, z7, q2, q4, q6, h4.2, h6.2, e4, e6, hs]
    have hQP' : lpSQ u ≤ lpSP u := by exact_mod_cast hQP
    have hN : lpSN w = lpSP u - lpSQ u := by unfold lpSN; rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    rw [hs', hN, hx', Nat.cast_sub hQP', hP, hQ]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact sp

/-- **`N` is in the range of `c64Bits`**: `2^162 ≤ N < 2^225`. -/
theorem lpSN_range {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    2 ^ 162 ≤ lpSN (ExecFloat.Binary.toNatBits x) ∧ lpSN (ExecFloat.Binary.toNatBits x) < 2 ^ 225 := by
  have hE := lpSN_err hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set L := Real.log (1 + val x) with hLd
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  -- `|L|` in `[2^-55, 2^-25]`
  have hL1 : |val x| / 2 ≤ |L| :=
    log1p_abs_ge (by have := neg_abs_le (val x); linarith only [this, hhi]) (abs_nonneg _) le_rfl
      (by linarith only [hhi])
  have hL2 : |L| ≤ 2 * |val x| := by
    have k := log1p_lin (x := val x) (by linarith only [hhi])
    have k2 : (val x) ^ 2 ≤ |val x| / 2 ^ 26 := by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left hhi.le (abs_nonneg _) |>.trans_eq (by ring)
    have := abs_sub_abs_le_abs_sub L (val x)
    have h0 := abs_nonneg (val x)
    linarith only [k, k2, this, h0]
  -- the range of `N`
  have hNN : |(lpSN w : ℝ) - |L| * 2 ^ 224| ≤ |L| * 2 ^ 224 / 2 ^ 161 := by
    have k := abs_abs_sub_abs_le_abs_sub (σ * (lpSN w : ℝ)) (L * 2 ^ 224)
    rw [abs_mul, hσ1, one_mul, Nat.abs_cast, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 224)] at k
    exact k.trans hE
  obtain ⟨n1, n2⟩ := abs_le.1 hNN
  have hNlo : 2 ^ 162 ≤ lpSN w := by
    have : (2 : ℝ) ^ 162 ≤ lpSN w := by
      have := mul_le_mul_of_nonneg_right (hlo.trans (by linarith only [hL1] : |val x| ≤ 2 * |L|))
        (by norm_num : (0 : ℝ) ≤ 2 ^ 224)
      have hL0 := abs_nonneg L
      nlinarith only [this, n1, hL0]
    exact_mod_cast this
  have hNhi : lpSN w < 2 ^ 225 := by
    have : (lpSN w : ℝ) < 2 ^ 225 := by
      have k : |L| < 1 / 2 ^ 25 := by linarith only [hL2, hhi]
      have hL0 := abs_nonneg L
      nlinarith only [k, n2, hL0]
    exact_mod_cast this
  exact ⟨hNlo, hNhi⟩

/-- **The accurate path for `2^-54 ≤ |x| < 2^-26` is `RN(log1p x)`** (axiom
`Mathri.TMD.log1p_tmd_small`). -/
theorem lpSmall_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpSmall (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpSmall (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.log (1 + val x)) := by
  have hE := lpSN_err hx hlo hhi
  obtain ⟨hNlo, hNhi⟩ := lpSN_range hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set L := Real.log (1 + val x) with hLd
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  obtain ⟨hf, hv⟩ := c64Bits_spec hNlo hNhi (arcS w)
  refine ⟨hf, ?_⟩
  unfold lpSmall
  rw [hv, lpS_roundAt_sgn]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log1pBs; positivity)
    (Mathri.TMD.log1p_tmd_small x hx hlo hhi) ?_
  unfold Mathri.TMD.log1pBs
  rw [← hLd, ← hσ, show σ * ((lpSN w : ℝ) / 2 ^ 224) - L = (σ * (lpSN w : ℝ) - L * 2 ^ 224) / 2 ^ 224 by
    ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 224), div_le_iff₀ (by norm_num)]
  refine hE.trans ?_
  have := abs_nonneg L
  have e : |L| * 2 ^ 224 / 2 ^ 161 = |L| / 2 ^ 160 * 2 ^ 224 / 2 := by ring
  rw [e]
  linarith only [this]

end Mathri.Log1p
