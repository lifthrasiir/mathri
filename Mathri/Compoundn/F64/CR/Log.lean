/-
`log2(1 + x)·2^320` as `(S1, S2)` for the accurate path of `compoundn_cr` (`cnLog`), at `pow`'s
precision, from the words of `x` (`2^-126 ≤ |x|`, `x > -1`), of `X = RN(1 + x)` and
`T = 1 + x - X` (`Mathri.Log1p.log1pT`), and `qw`, the word of `q0 = 2/m` (`m` the significand of
`X`):

    arm C   |x| < 2^-76:          U = |x|·2^288 (exact), M = cnHs(x < 0, U)
    arm B   2^-76 ≤ |x| ≤ 2^-8:   a = |x|·2^128 (exact), M = ⌊a·l64Hor(x < 0, a, C)/2^96⌋ (`pow`'s
                                  `paLog` near 1, `Mathri.Pow.paM_spec` with `w = x`)
            C, B: S1 = 2049·2^320 + [x > 0]·M, S2 = 2049·2^320 + [x < 0]·M
    arm A   |x| > 2^-8:           (S1, S2) = paLog D (word of X); for T ≠ 0,
                                  U = ⌊mT·rcp(mX·2^11, qw)/2^min(34 + eX - eT, 511)⌋ ≈ |T/X|·2^288,
                                  M2 = cnHs(T < 0, U) added to S1 (T > 0) or S2 (T < 0)

`T`'s error in `paToff` is `N·|S1 - S2 - L·2^320|/2^64 + 1` for `N = |n|`; each arm keeps
`N·|S1 - S2 - L·2^320| ≤ 2^65` wherever `N ≤ 2^63` and `N·|L| ≤ 1100` (`cnLog_err`), so `Toff` is
within `3` units (`cnToff_err`) and `pow`'s `paAcc_near_t` applies.
-/
module

public import Mathri.Compoundn.F64.CR.Hs
public import Mathri.Rootn.F64.CR.Rcp
public import Mathri.Pow.F64.CR.AccSpec
public import Mathri.Log1p.F64.P0.Fn
import Mathri.Compoundn.F64.CR.Hs
import Mathri.Log1p.F64.P0.Red
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.Pow.F64.CR.AccLog

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The biased exponent field of a word. -/
def cnBe (w : ℕ) : ℕ := w / 2 ^ 52 % 2048

/-- The integer significand of the word of a normal binary64. -/
def cnMx (w : ℕ) : ℕ := 2 ^ 52 + w % 2 ^ 52

/-- `M` near 1 (arms C and B), from the word `xw` of `x`. -/
def cnM1 (D : PAccData) (xw : ℕ) : ℕ :=
  let neg := decide (2 ^ 63 ≤ xw)
  if cnBe xw < 947 then cnHs D neg (cnMx xw * 2 ^ (cnBe xw - 787))
  else
    let a := cnMx xw * 2 ^ (cnBe xw - 947)
    a * l64Hor neg a D.C / 2 ^ 96

/-- `U ≈ |T/X|·2^288` from the words of `X`, `T` and `q0`. -/
def cnU (Xw Tw qw : ℕ) : ℕ :=
  cnMx Tw * Mathri.Rootn.rcp (cnMx Xw * 2 ^ 11) qw / 2 ^ min (34 + cnBe Xw - cnBe Tw) 511

/-- **`(S1, S2)`**: `log2(1 + x) ≈ (S1 - S2)/2^320`. -/
def cnLog (D : PAccData) (xw Xw Tw qw : ℕ) : ℕ × ℕ :=
  if xw % 2 ^ 63 ≤ 0x3f70000000000000 then
    let M := cnM1 D xw
    if 2 ^ 63 ≤ xw then (2049 * 2 ^ 320, 2049 * 2 ^ 320 + M) else
        (2049 * 2 ^ 320 + M, 2049 * 2 ^ 320)
  else
    let S := paLog D Xw
    if Tw % 2 ^ 63 = 0 then S
    else
      let M2 := cnHs D (decide (2 ^ 63 ≤ Tw)) (cnU Xw Tw qw)
      if 2 ^ 63 ≤ Tw then (S.1, S.2 + M2) else (S.1 + M2, S.2)

/-- What `X`, `T` and `qw` are for `x`: `log1pT`'s pair and `q0 = RN(2^64/RN(mX·2^11))`. -/
def CnWords (x : Binary64) (Xw Tw qw : ℕ) : Prop :=
  Xw = ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1 ∧
    Tw = ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2 ∧
    Mathri.Rootn.RcpQ0 (cnMx Xw * 2 ^ 11) qw

/-- The value of a normal binary64 from its word, with `cnMx` and `cnBe`. -/
private theorem val_cn {y : Binary64} (hy : Fin64 y)
    (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63) :
    val y = (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y then -1 else 1) *
        (cnMx (ExecFloat.Binary.toNatBits y) : ℝ) *
        (2 : ℝ) ^ ((cnBe (ExecFloat.Binary.toNatBits y) : ℤ) - 1075) ∧
      1 ≤ cnBe (ExecFloat.Binary.toNatBits y) := by
  have hw := toNatBits_lt64 y
  have he : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≠ 0 := by omega
  refine ⟨?_, by unfold cnBe; omega⟩
  rw [val_of_word y hy he]
  unfold cnMx cnBe
  have e : ExecFloat.Binary.toNatBits y / 2 ^ 63 = 1 ↔ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits y := by
    omega
  simp only [e]

/-- A word below `2^52` in absolute value is below `2^-1022`. -/
private theorem normal_of_abs {y : Binary64} (hy : Fin64 y) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y|) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
  by_contra hc
  have h1 := (word_cmp hy (c := 2 ^ 52) le_rfl).1 (by omega)
  have h2 : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
  rw [h2] at h1
  linarith only [h1, h]

/-- `cnBe` from two-sided bounds on the value. -/
private theorem abs_cn {y : Binary64} (hy : Fin64 y)
    (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63) :
    |val y| = (cnMx (ExecFloat.Binary.toNatBits y) : ℝ) *
        (2 : ℝ) ^ ((cnBe (ExecFloat.Binary.toNatBits y) : ℤ) - 1075) ∧
      2 ^ 52 ≤ cnMx (ExecFloat.Binary.toNatBits y) ∧
      cnMx (ExecFloat.Binary.toNatBits y) < 2 ^ 53 := by
  have hm : 2 ^ 52 ≤ cnMx (ExecFloat.Binary.toNatBits y) ∧
      cnMx (ExecFloat.Binary.toNatBits y) < 2 ^ 53 := by unfold cnMx; omega
  refine ⟨?_, hm.1, hm.2⟩
  rw [(val_cn hy h).1, abs_mul, abs_mul, Nat.abs_cast,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((cnBe _ : ℤ) - 1075))]
  split_ifs <;> norm_num

/-- `|log(1 + x)| ≥ |x|/(1 + |x|)`. -/
private theorem abs_log_ge {x : ℝ} (h : -1 < x) : |x| / (1 + |x|) ≤ |Real.log (1 + x)| := by
  have h1 : 0 < 1 + x := by linarith only [h]
  rcases le_or_gt 0 x with hx | hx
  · have h2 := Real.one_sub_inv_le_log_of_pos h1
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [e] at h2
    have h3 : 0 ≤ x / (1 + x) := div_nonneg hx h1.le
    rw [abs_of_nonneg hx, abs_of_nonneg (h3.trans h2)]
    exact h2
  · have h2 := Real.log_le_sub_one_of_pos h1
    have h3 : Real.log (1 + x) ≤ x := by linarith only [h2]
    rw [abs_of_neg hx, abs_of_neg (h3.trans_lt hx)]
    have h4 : -x / (1 + -x) ≤ -x := div_le_self (by linarith only [hx]) (by linarith only [hx])
    linarith only [h3, h4]

/-- Arms C and B: `M` against `log2(1 + x)`. -/
private theorem cnM1_err {D : PAccData} (hD : PAccOK D) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 < val x) (h2 : 1 / 2 ^ 126 ≤ |val x|) (h3 : |val x| ≤ 1 / 256) {N : ℕ}
    (hN : N ≤ 2 ^ 63) (hNL : (N : ℝ) * |Real.logb 2 (1 + val x)| ≤ 1100) :
    (N : ℝ) * |(if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
          then -(cnM1 D (ExecFloat.Binary.toNatBits x) : ℝ)
          else (cnM1 D (ExecFloat.Binary.toNatBits x) : ℝ)) -
        Real.logb 2 (1 + val x) * 2 ^ 320| ≤ 2 ^ 65 := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := normal_of_abs hx (le_trans (by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)) h2)
  obtain ⟨hv, -⟩ := val_cn hx hn
  obtain ⟨hav, hm1, hm2⟩ := abs_cn hx hn
  set w := ExecFloat.Binary.toNatBits x with hwd
  set be := cnBe w with hbed
  set mx := cnMx w with hmxd
  have hm1' : (2 : ℝ) ^ 52 ≤ mx := by exact_mod_cast hm1
  have hm2' : (mx : ℝ) < 2 ^ 53 := by exact_mod_cast hm2
  have hP : (0 : ℝ) < 2 ^ ((be : ℤ) - 1075) := by positivity
  have hbe : 897 ≤ be := by
    by_contra hc
    have hz : (2 : ℝ) ^ ((be : ℤ) - 1075) ≤ 2 ^ (-179 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : |val x| < 2 ^ 53 * 2 ^ (-179 : ℤ) := by
      rw [hav]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hm2' hP)
        (mul_le_mul_of_nonneg_left hz (by positivity))
    have e : (2 : ℝ) ^ 53 * 2 ^ (-179 : ℤ) = 1 / 2 ^ 126 := by norm_num
    rw [e] at h4
    linarith only [h4, h2]
  have hx0 : val x ≠ 0 := by
    rw [← abs_pos]; exact lt_of_lt_of_le (by positivity) h2
  have hxneg : val x < 0 ↔ 2 ^ 63 ≤ w := by
    have hs := val_word_sign x hx
    constructor
    · intro h
      by_contra hc
      have := hs.1 (by omega)
      linarith only [h, this]
    · intro h
      exact lt_of_le_of_ne (hs.2.1 h) hx0
  set L := Real.logb 2 (1 + val x) with hLd
  have hl : 0 < Real.log 2 := Mathri.Real.log2_pos
  have h1x : 0 < 1 + val x := by linarith only [h1]
  have hLsign : (val x < 0 → L < 0) ∧ (0 < val x → 0 < L) := by
    constructor
    · intro h
      exact div_neg_of_neg_of_pos (Real.log_neg h1x (by linarith only [h])) hl
    · intro h
      exact div_pos (Real.log_pos (by linarith only [h])) hl
  -- it is enough to bound the error of `M` against `|L|`
  have key : ∀ M : ℕ, |(if 2 ^ 63 ≤ w then -(M : ℝ) else (M : ℝ)) - L * 2 ^ 320| =
      |(M : ℝ) - |L| * 2 ^ 320| := by
    intro M
    by_cases hs : 2 ^ 63 ≤ w
    · have hL0 := hLsign.1 (hxneg.2 hs)
      rw [ite_eq_left hs, abs_of_neg hL0, ← abs_neg]; ring_nf
    · have hx1 : 0 < val x := lt_of_le_of_ne (not_lt.1 (mt hxneg.1 hs)) hx0.symm
      rw [ite_eq_right hs, abs_of_pos (hLsign.2 hx1)]
  rw [key]
  unfold cnM1
  simp only [← hbed, ← hmxd]
  by_cases hC : be < 947
  · rw [ite_eq_left hC]
    set U := mx * 2 ^ (be - 787) with hUd
    have hU : (U : ℝ) = |val x| * 2 ^ 288 := by
      have e : (2 : ℝ) ^ (be - 787) = 2 ^ ((be : ℤ) - 1075) * 2 ^ 288 := by
        rw [← zpow_natCast (2 : ℝ) (be - 787), ← zpow_natCast (2 : ℝ) 288,
          ← zpow_add₀ (by norm_num)]
        congr 1; push_cast [show 787 ≤ be by omega]; ring
      rw [hUd, hav]; push_cast; rw [e]; ring
    have hsmall : |val x| ≤ 1 / 2 ^ 76 := by
      have hz : (2 : ℝ) ^ ((be : ℤ) - 1075) ≤ 2 ^ (-129 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h4 : |val x| ≤ 2 ^ 53 * 2 ^ (-129 : ℤ) := by
        rw [hav]
        exact mul_le_mul hm2'.le hz hP.le (by positivity)
      have e : (2 : ℝ) ^ 53 * 2 ^ (-129 : ℤ) = 1 / 2 ^ 76 := by norm_num
      rwa [e] at h4
    have hU236 : U ≤ 2 ^ 236 := by
      have h4 : (U : ℝ) ≤ 1 / 2 ^ 76 * 2 ^ 288 := by
        rw [hU]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      have : (U : ℝ) ≤ 2 ^ 236 := h4.trans (by norm_num)
      exact_mod_cast this
    have h := cnHs_err hD (decide (2 ^ 63 ≤ w)) hU236
    have eu : (if decide (2 ^ 63 ≤ w) then (-1 : ℝ) else 1) * (U : ℝ) / 2 ^ 288 = val x := by
      rw [hU]
      by_cases hs : 2 ^ 63 ≤ w
      · have := hxneg.2 hs
        rw [decide_eq_true hs, ite_eq_left rfl, abs_of_neg this]; ring
      · have hx1 : 0 < val x := lt_of_le_of_ne (not_lt.1 (mt hxneg.1 hs)) hx0.symm
        rw [decide_eq_false hs, ite_eq_right Bool.false_ne_true, abs_of_pos hx1]; ring
    rw [eu, ← hLd] at h
    have h5 : 4 * (U : ℝ) / 2 ^ 223 ≤ 1 / 2 ^ 9 := by
      have h4 : (U : ℝ) ≤ 1 / 2 ^ 76 * 2 ^ 288 := by
        rw [hU]; exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      have : 4 * (U : ℝ) / 2 ^ 223 ≤ 4 * (1 / 2 ^ 76 * 2 ^ 288) / 2 ^ 223 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (by positivity)
      exact this.trans (by norm_num)
    have hN' : (N : ℝ) ≤ 2 ^ 63 := by exact_mod_cast hN
    have := mul_le_mul hN' (h.trans (add_le_add h5 le_rfl)) (abs_nonneg _) (by positivity)
    exact this.trans (by norm_num)
  · rw [ite_eq_right hC]
    set a := mx * 2 ^ (be - 947) with had
    have ha : (a : ℝ) = |val x| * 2 ^ 128 := by
      have e : (2 : ℝ) ^ (be - 947) = 2 ^ ((be : ℤ) - 1075) * 2 ^ 128 := by
        rw [← zpow_natCast (2 : ℝ) (be - 947), ← zpow_natCast (2 : ℝ) 128,
          ← zpow_add₀ (by norm_num)]
        congr 1; push_cast [show 947 ≤ be by omega]; ring
      rw [had, hav]; push_cast; rw [e]; ring
    have h := paM_spec (D := D) hD.coef (w := val x) h3 ha (decide (2 ^ 63 ≤ w)) (by
      rw [decide_eq_true_eq]; exact hxneg.symm)
    have h' : |(if 2 ^ 63 ≤ w then -((a * l64Hor (decide (2 ^ 63 ≤ w)) a D.C / 2 ^ 96 : ℕ) : ℝ)
        else ((a * l64Hor (decide (2 ^ 63 ≤ w)) a D.C / 2 ^ 96 : ℕ) : ℝ)) - L * 2 ^ 320| ≤
        |val x| * 2 ^ 50 + 1 := by
      simp only [decide_eq_true_eq] at h
      rw [mul_comm L, hLd]; exact h
    rw [key] at h'
    have hxL : |val x| ≤ |L| := by
      have h4 := abs_log_ge h1
      have hl2 : Real.log 2 ≤ 7 / 10 := by
        have := Real.log_two_lt_d9; linarith only [this]
      have h5 : |val x| * (256 / 257) ≤ |val x| / (1 + |val x|) := by
        rw [le_div_iff₀ (by positivity)]
        have : |val x| * (1 + |val x|) ≤ |val x| * (257 / 256) :=
          mul_le_mul_of_nonneg_left (by linarith only [h3]) (abs_nonneg _)
        linarith only [this]
      have eL : |L| = |Real.log (1 + val x)| / Real.log 2 := by
        rw [hLd, Mathri.Real.logb2_eq, abs_div, abs_of_pos hl]
      rw [eL, le_div_iff₀ hl]
      have h6 : |val x| * Real.log 2 ≤ |val x| * (7 / 10) :=
        mul_le_mul_of_nonneg_left hl2 (abs_nonneg _)
      have h7 := abs_nonneg (val x)
      linarith only [h4, h5, h6, h7]
    have hNx : (N : ℝ) * |val x| ≤ 1100 :=
      (mul_le_mul_of_nonneg_left hxL (Nat.cast_nonneg _)).trans hNL
    have hN' : (N : ℝ) ≤ 2 ^ 63 := by exact_mod_cast hN
    have h6 := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) N)
    have e : (N : ℝ) * (|val x| * 2 ^ 50 + 1) = (N : ℝ) * |val x| * 2 ^ 50 + N := by ring
    have h7 : (N : ℝ) * |val x| * 2 ^ 50 ≤ 1100 * 2 ^ 50 :=
      mul_le_mul_of_nonneg_right hNx (by positivity)
    have h8 : (1100 : ℝ) * 2 ^ 50 + 2 ^ 63 ≤ 2 ^ 65 := by norm_num
    linarith only [h6, e, h7, hN', h8]

/-- `x = m·2^(e - 1075)` with `e ≥ k` is an integer multiple of `2^(k - 1075)`. -/
private theorem val_mult {y : Binary64} (hy : Fin64 y)
    (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63) {k : ℕ}
    (hk : k ≤ cnBe (ExecFloat.Binary.toNatBits y)) :
    ∃ z : ℤ, val y = z * (2 : ℝ) ^ ((k : ℤ) - 1075) := by
  obtain ⟨hv, -⟩ := val_cn hy h
  set w := ExecFloat.Binary.toNatBits y
  have e : (2 : ℝ) ^ ((cnBe w : ℤ) - 1075) = 2 ^ (cnBe w - k) * 2 ^ ((k : ℤ) - 1075) := by
    rw [← zpow_natCast (2 : ℝ) (cnBe w - k), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [hk]; ring
  refine ⟨(if 2 ^ 63 ≤ w then -1 else 1) * cnMx w * 2 ^ (cnBe w - k), ?_⟩
  rw [hv, e]
  push_cast
  split_ifs <;> ring

/-- **`U` of arm A**: within `2` of `|T/X|·2^288`, and at most `2^236`. -/
theorem cnU_bound {X T : Binary64} (hX : Fin64 X)
    (hT : Fin64 T) (hXn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X % 2 ^ 63) (hX0 : 0 < val X)
    (hTn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits T % 2 ^ 63) (hTX : |val T| ≤ val X / 2 ^ 52)
    {qw : ℕ}
    (hq : Mathri.Rootn.RcpQ0 (cnMx (ExecFloat.Binary.toNatBits X) * 2 ^ 11) qw) :
    |(cnU (ExecFloat.Binary.toNatBits X) (ExecFloat.Binary.toNatBits T) qw : ℝ) -
        |val T / val X| * 2 ^ 288| ≤ 2 ∧
      cnU (ExecFloat.Binary.toNatBits X) (ExecFloat.Binary.toNatBits T) qw ≤ 2 ^ 236 := by
  obtain ⟨hvX, -⟩ := val_cn hX hXn
  obtain ⟨hvT, -⟩ := val_cn hT hTn
  obtain ⟨haX, hX1, hX2⟩ := abs_cn hX hXn
  obtain ⟨haT, hT1, hT2⟩ := abs_cn hT hTn
  set wX := ExecFloat.Binary.toNatBits X
  set wT := ExecFloat.Binary.toNatBits T
  set eX := cnBe wX
  set eT := cnBe wT
  set mX := cnMx wX
  set mT := cnMx wT
  rw [abs_of_pos hX0] at haX
  have hmX0 : (0 : ℝ) < mX := by
    have : 0 < mX := lt_of_lt_of_le (by positivity) hX1
    exact_mod_cast this
  have hD1 : 2 ^ 62 ≤ mX * 2 ^ 11 := by
    have := Nat.mul_le_mul_right (2 ^ 11) hX1
    exact le_trans (by norm_num) this
  have hD2 : mX * 2 ^ 11 < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hX2 (show 0 < 2 ^ 11 by positivity)
    exact this.trans_eq (by norm_num)
  obtain ⟨hV1, hV2⟩ := Mathri.Rootn.rcp_spec hD1 hD2 hq
  set V := Mathri.Rootn.rcp (mX * 2 ^ 11) qw
  -- `eT + 52 ≤ eX`
  have heT : eT + 52 ≤ eX := by
    by_contra hc
    have hz : (2 : ℝ) ^ ((eX : ℤ) - 1075) * 2 ^ (-51 : ℤ) ≤ 2 ^ ((eT : ℤ) - 1075) := by
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ 52 * (2 ^ ((eX : ℤ) - 1075) * 2 ^ (-51 : ℤ)) ≤ |val T| := by
      rw [haT]
      exact mul_le_mul (by exact_mod_cast hT1) hz (by positivity) (Nat.cast_nonneg _)
    have h2 : val X / 2 ^ 52 < 2 ^ ((eX : ℤ) - 1075) * 2 := by
      rw [div_lt_iff₀ (by positivity), haX]
      have : (mX : ℝ) < 2 ^ 53 := by exact_mod_cast hX2
      have := mul_lt_mul_of_pos_right this
        (show (0 : ℝ) < 2 ^ ((eX : ℤ) - 1075) by positivity)
      exact this.trans_eq (by ring)
    have e : (2 : ℝ) ^ 52 * (2 ^ ((eX : ℤ) - 1075) * 2 ^ (-51 : ℤ)) =
        2 ^ ((eX : ℤ) - 1075) * 2 := by
      rw [show (2 : ℝ) ^ (-51 : ℤ) = 2 / 2 ^ 52 by norm_num]; field_simp
    have h4 := h1.trans hTX
    linarith only [h4, h2, e]
  set s0 := 34 + eX - eT with hs0
  have hs86 : 86 ≤ s0 := by omega
  -- `|T/X|·2^288 = mT·(2^322/mX)/2^s0`
  have hr : |val T / val X| * 2 ^ 288 = mT * (2 ^ 322 / mX) / 2 ^ s0 := by
    have e : (2 : ℝ) ^ ((eT : ℤ) - 1075) * 2 ^ s0 = 2 ^ ((eX : ℤ) - 1075) * 2 ^ 34 := by
      rw [← zpow_natCast (2 : ℝ) s0, ← zpow_natCast (2 : ℝ) 34,
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [hs0, show eT ≤ 34 + eX by omega]; ring
    have hP : (0 : ℝ) < 2 ^ ((eX : ℤ) - 1075) := by positivity
    have e2 : (2 : ℝ) ^ 322 = 2 ^ 34 * 2 ^ 288 := by rw [← pow_add]
    rw [abs_div, abs_of_pos hX0, haT, haX, e2, eq_div_iff (by positivity)]
    field_simp
    linear_combination e
  have hratio : |val T / val X| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0, div_mul_eq_mul_div, one_mul]
    exact hTX
  set U := cnU wX wT qw with hUd
  have hUdef : U = mT * V / 2 ^ min s0 511 := rfl
  have hmT : (mT : ℝ) < 2 ^ 53 := by exact_mod_cast hT2
  have hV2' : (V : ℝ) < 2 ^ 272 := by exact_mod_cast hV2
  have hU : |(U : ℝ) - |val T / val X| * 2 ^ 288| ≤ 2 ∧ U ≤ 2 ^ 236 := by
    have hflo : (U : ℝ) ≤ mT * V / 2 ^ min s0 511 := by
      rw [le_div_iff₀ (by positivity), hUdef]
      exact_mod_cast Nat.div_mul_le_self (mT * V) (2 ^ min s0 511)
    have hfhi : (mT : ℝ) * V / 2 ^ min s0 511 < U + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := mT * V) (show 0 < 2 ^ min s0 511 by positivity)
      rw [← hUdef] at this
      have h : mT * V < (U + 1) * 2 ^ min s0 511 := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h
    by_cases hbig : 511 < s0
    · have hm : min s0 511 = 511 := by omega
      have hU0 : U = 0 := by
        rw [hUdef, hm]
        refine Nat.div_eq_of_lt ?_
        calc mT * V < 2 ^ 53 * 2 ^ 272 := Nat.mul_lt_mul'' hT2 hV2
          _ ≤ 2 ^ 511 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have hr1 : |val T / val X| * 2 ^ 288 ≤ 1 := by
        rw [hr, div_le_one (by positivity)]
        have h2 : (2 : ℝ) ^ 322 / mX ≤ 2 ^ 270 := by
          rw [div_le_iff₀ hmX0]
          have : (2 : ℝ) ^ 52 ≤ mX := by exact_mod_cast hX1
          have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 ^ 270 by positivity)
          exact le_trans (by rw [← pow_add]) this
        have h3 := mul_le_mul hmT.le h2 (by positivity) (by positivity)
        refine h3.trans ?_
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hU0]
      refine ⟨?_, Nat.zero_le _⟩
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      exact hr1.trans (by norm_num)
    · have hm : min s0 511 = s0 := by omega
      rw [hm] at hflo hfhi
      have hVr : |(V : ℝ) - 2 ^ 322 / mX| ≤ 2 := by
        have e : (2 : ℝ) ^ 333 / ((mX * 2 ^ 11 : ℕ) : ℝ) = 2 ^ 322 / mX := by
          push_cast
          field_simp
          ring
        rwa [e] at hV1
      have hsmall : (mT : ℝ) * 2 / 2 ^ s0 ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ^ 86 ≤ 2 ^ s0 := pow_le_pow_right₀ (by norm_num) hs86
        have h3 : (mT : ℝ) * 2 / 2 ^ s0 ≤ 2 ^ 53 * 2 / 2 ^ 86 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hmT.le (by norm_num))
            (by positivity) h2
        exact h3.trans (by norm_num)
      have hd : |(mT : ℝ) * V / 2 ^ s0 - mT * (2 ^ 322 / mX) / 2 ^ s0| ≤ 1 / 2 := by
        have e : (mT : ℝ) * V / 2 ^ s0 - mT * (2 ^ 322 / mX) / 2 ^ s0 =
            mT / 2 ^ s0 * (V - 2 ^ 322 / mX) := by ring
        rw [e, abs_mul, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left hVr (by positivity)).trans ?_
        rw [div_mul_eq_mul_div]
        exact hsmall
      have d := abs_le.1 hd
      rw [hr]
      refine ⟨by rw [abs_le]; constructor <;> linarith only [hflo, hfhi, d.1, d.2], ?_⟩
      have h4 : (mT : ℝ) * (2 ^ 322 / mX) / 2 ^ s0 ≤ 2 ^ 236 := by
        rw [← hr]
        refine (mul_le_mul_of_nonneg_right hratio (by positivity)).trans_eq ?_
        rw [show (2 : ℝ) ^ 288 = 2 ^ 236 * 2 ^ 52 by rw [← pow_add]]
        field_simp
      have h5 : (U : ℝ) < ((2 ^ 236 + 1 : ℕ) : ℝ) := by
        push_cast
        linarith only [hflo, d.2, h4]
      have h6 : U < 2 ^ 236 + 1 := by exact_mod_cast h5
      omega
  exact hU

/-- Arm A: `T/X` against `log2(1 + T/X)`. -/
private theorem cnM2_err {D : PAccData} (hD : PAccOK D) {X T : Binary64} (hX : Fin64 X)
    (hT : Fin64 T) (hXn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X % 2 ^ 63) (hX0 : 0 < val X)
    (hTn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits T % 2 ^ 63) (hTX : |val T| ≤ val X / 2 ^ 52)
    {qw : ℕ}
    (hq : Mathri.Rootn.RcpQ0 (cnMx (ExecFloat.Binary.toNatBits X) * 2 ^ 11) qw) :
    |(if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits T
          then -(cnHs D (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits T))
            (cnU (ExecFloat.Binary.toNatBits X) (ExecFloat.Binary.toNatBits T) qw) : ℝ)
          else (cnHs D (decide (2 ^ 63 ≤ ExecFloat.Binary.toNatBits T))
            (cnU (ExecFloat.Binary.toNatBits X) (ExecFloat.Binary.toNatBits T) qw) : ℝ)) -
        Real.logb 2 (1 + val T / val X) * 2 ^ 320| ≤ 2 ^ 35 := by
  obtain ⟨hvX, -⟩ := val_cn hX hXn
  obtain ⟨hvT, -⟩ := val_cn hT hTn
  obtain ⟨haX, hX1, hX2⟩ := abs_cn hX hXn
  obtain ⟨haT, hT1, hT2⟩ := abs_cn hT hTn
  set wX := ExecFloat.Binary.toNatBits X
  set wT := ExecFloat.Binary.toNatBits T
  set eX := cnBe wX
  set eT := cnBe wT
  set mX := cnMx wX
  set mT := cnMx wT
  rw [abs_of_pos hX0] at haX
  have hmX0 : (0 : ℝ) < mX := by
    have : 0 < mX := lt_of_lt_of_le (by positivity) hX1
    exact_mod_cast this
  have hD1 : 2 ^ 62 ≤ mX * 2 ^ 11 := by
    have := Nat.mul_le_mul_right (2 ^ 11) hX1
    exact le_trans (by norm_num) this
  have hD2 : mX * 2 ^ 11 < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hX2 (show 0 < 2 ^ 11 by positivity)
    exact this.trans_eq (by norm_num)
  obtain ⟨hV1, hV2⟩ := Mathri.Rootn.rcp_spec hD1 hD2 hq
  set V := Mathri.Rootn.rcp (mX * 2 ^ 11) qw
  -- `eT + 52 ≤ eX`
  have heT : eT + 52 ≤ eX := by
    by_contra hc
    have hz : (2 : ℝ) ^ ((eX : ℤ) - 1075) * 2 ^ (-51 : ℤ) ≤ 2 ^ ((eT : ℤ) - 1075) := by
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ 52 * (2 ^ ((eX : ℤ) - 1075) * 2 ^ (-51 : ℤ)) ≤ |val T| := by
      rw [haT]
      exact mul_le_mul (by exact_mod_cast hT1) hz (by positivity) (Nat.cast_nonneg _)
    have h2 : val X / 2 ^ 52 < 2 ^ ((eX : ℤ) - 1075) * 2 := by
      rw [div_lt_iff₀ (by positivity), haX]
      have : (mX : ℝ) < 2 ^ 53 := by exact_mod_cast hX2
      have := mul_lt_mul_of_pos_right this
        (show (0 : ℝ) < 2 ^ ((eX : ℤ) - 1075) by positivity)
      exact this.trans_eq (by ring)
    have e : (2 : ℝ) ^ 52 * (2 ^ ((eX : ℤ) - 1075) * 2 ^ (-51 : ℤ)) =
        2 ^ ((eX : ℤ) - 1075) * 2 := by
      rw [show (2 : ℝ) ^ (-51 : ℤ) = 2 / 2 ^ 52 by norm_num]; field_simp
    have h4 := h1.trans hTX
    linarith only [h4, h2, e]
  set s0 := 34 + eX - eT with hs0
  have hs86 : 86 ≤ s0 := by omega
  -- `|T/X|·2^288 = mT·(2^322/mX)/2^s0`
  have hr : |val T / val X| * 2 ^ 288 = mT * (2 ^ 322 / mX) / 2 ^ s0 := by
    have e : (2 : ℝ) ^ ((eT : ℤ) - 1075) * 2 ^ s0 = 2 ^ ((eX : ℤ) - 1075) * 2 ^ 34 := by
      rw [← zpow_natCast (2 : ℝ) s0, ← zpow_natCast (2 : ℝ) 34,
        ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [hs0, show eT ≤ 34 + eX by omega]; ring
    have hP : (0 : ℝ) < 2 ^ ((eX : ℤ) - 1075) := by positivity
    have e2 : (2 : ℝ) ^ 322 = 2 ^ 34 * 2 ^ 288 := by rw [← pow_add]
    rw [abs_div, abs_of_pos hX0, haT, haX, e2, eq_div_iff (by positivity)]
    field_simp
    linear_combination e
  have hratio : |val T / val X| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0, div_mul_eq_mul_div, one_mul]
    exact hTX
  have hU := cnU_bound hX hT hXn hX0 hTn hTX hq
  set U := cnU wX wT qw with hUd
  obtain ⟨hU1, hU2⟩ := hU
  set neg := decide (2 ^ 63 ≤ wT) with hneg
  have h := cnHs_err hD neg hU2
  set u : ℝ := (if neg then (-1 : ℝ) else 1) * (U : ℝ) / 2 ^ 288 with hud
  set v : ℝ := val T / val X with hvd
  have hTsign : (val T < 0 → 2 ^ 63 ≤ wT) ∧ (2 ^ 63 ≤ wT → val T ≤ 0) := by
    have hs := val_word_sign T hT
    refine ⟨fun h => ?_, hs.2.1⟩
    by_contra hc
    have := hs.1 (show wT < 2 ^ 63 by omega)
    linarith only [h, this]
  have hv : v = (if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1) * |v| := by
    by_cases hs : 2 ^ 63 ≤ wT
    · have : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hTsign.2 hs) hX0.le
      rw [ite_eq_left hs, abs_of_nonpos this]; ring
    · have : 0 ≤ v := div_nonneg (not_lt.1 (mt hTsign.1 hs)) hX0.le
      rw [ite_eq_right hs, abs_of_nonneg this]; ring
  have hsg : (if neg then (-1 : ℝ) else 1) = (if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1) := by
    simp only [hneg, decide_eq_true_eq]
  have huv : |u - v| ≤ 2 / 2 ^ 288 := by
    have e : u - v = (if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1) *
        (((U : ℝ) - |v| * 2 ^ 288) / 2 ^ 288) := by
      rw [hud, hsg]
      conv_lhs => rw [hv]
      ring
    have e1 : |(if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [e, abs_mul, e1, one_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 288)]
    exact div_le_div_of_nonneg_right hU1 (by positivity)
  have hau : |u| ≤ 1 / 2 ^ 52 := by
    have e1 : |(if neg then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [hud, abs_div, abs_mul, e1, one_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 288), div_le_iff₀ (by positivity)]
    have : (U : ℝ) ≤ 2 ^ 236 := by exact_mod_cast hU2
    refine this.trans_eq ?_
    rw [show (2 : ℝ) ^ 288 = 2 ^ 236 * 2 ^ 52 by rw [← pow_add]]
    field_simp
  -- `log2(1 + u)` against `log2(1 + v)`
  have h52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 4 := by norm_num
  have hu1 : 3 / 4 ≤ 1 + u := by
    have := (abs_le.1 hau).1; linarith only [this, h52]
  have hv1 : 3 / 4 ≤ 1 + v := by
    have := (abs_le.1 hratio).1; linarith only [this, h52]
  have hlog : |Real.log (1 + u) - Real.log (1 + v)| ≤ |u - v| * (4 / 3) := by
    have key : ∀ a b : ℝ, 3 / 4 ≤ a → 3 / 4 ≤ b → Real.log a - Real.log b ≤ |a - b| * (4 / 3) := by
      intro a b ha hb
      have ha0 : 0 < a := by linarith only [ha]
      have hb0 : 0 < b := by linarith only [hb]
      rw [← Real.log_div ha0.ne' hb0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
      have e : a / b - 1 = (a - b) / b := by field_simp
      rw [e, div_le_iff₀ hb0]
      have h1 : |a - b| * 1 ≤ |a - b| * (4 / 3 * b) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb]) (abs_nonneg _)
      linarith only [h1, le_abs_self (a - b)]
    have e : (1 + u) - (1 + v) = u - v := by ring
    rw [abs_le]
    have k1 := key _ _ hu1 hv1
    have k2 := key _ _ hv1 hu1
    rw [e] at k1
    rw [abs_sub_comm, e] at k2
    constructor <;> linarith only [k1, k2]
  have hl2 := Mathri.Real.log2_gt
  have hl : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hlb : |Real.logb 2 (1 + u) - Real.logb 2 (1 + v)| * 2 ^ 320 ≤ 2 ^ 34 := by
    rw [Mathri.Real.logb2_eq, Mathri.Real.logb2_eq, ← sub_div, abs_div, abs_of_pos hl]
    have h1 := hlog.trans (mul_le_mul_of_nonneg_right huv (by norm_num))
    have h2 : |Real.log (1 + u) - Real.log (1 + v)| / Real.log 2 ≤
        2 / 2 ^ 288 * (4 / 3) * (3 / 2) := by
      rw [div_le_iff₀ hl]
      have : (2 : ℝ) / 2 ^ 288 * (4 / 3) * 1 ≤ 2 / 2 ^ 288 * (4 / 3) * (3 / 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hl2]) (by positivity)
      linarith only [h1, this]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    norm_num
  -- the signed `M2`
  set M2 := cnHs D neg U
  have hsign : (if 2 ^ 63 ≤ wT then -(M2 : ℝ) else (M2 : ℝ)) =
      (if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1) * M2 := by split_ifs <;> ring
  have hLu : Real.logb 2 (1 + u) =
      (if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1) * |Real.logb 2 (1 + u)| := by
    have hu0 : (2 ^ 63 ≤ wT → u ≤ 0) ∧ (¬ 2 ^ 63 ≤ wT → 0 ≤ u) := by
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · rw [hud, hsg, ite_eq_left hs]
        exact div_nonpos_of_nonpos_of_nonneg (by
          have : (0 : ℝ) ≤ U := Nat.cast_nonneg _
          linarith only [this]) (by positivity)
      · rw [hud, hsg, ite_eq_right hs, one_mul]; positivity
    have hu34 : 0 < 1 + u := by linarith only [hu1]
    by_cases hs : 2 ^ 63 ≤ wT
    · have h1 : Real.logb 2 (1 + u) ≤ 0 := by
        rw [Mathri.Real.logb2_eq]
        exact div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos hu34.le (by linarith only [hu0.1 hs])) hl.le
      rw [ite_eq_left hs, abs_of_nonpos h1]; ring
    · have h1 : 0 ≤ Real.logb 2 (1 + u) := by
        rw [Mathri.Real.logb2_eq]
        exact div_nonneg (Real.log_nonneg (by linarith only [hu0.2 hs])) hl.le
      rw [ite_eq_right hs, abs_of_nonneg h1]; ring
  have hM : |(if 2 ^ 63 ≤ wT then -(M2 : ℝ) else (M2 : ℝ)) - Real.logb 2 (1 + u) * 2 ^ 320| ≤
      4 * (U : ℝ) / 2 ^ 223 + 1 := by
    have e1 : |(if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    have e : (if 2 ^ 63 ≤ wT then -(M2 : ℝ) else (M2 : ℝ)) - Real.logb 2 (1 + u) * 2 ^ 320 =
        (if 2 ^ 63 ≤ wT then (-1 : ℝ) else 1) * (M2 - |Real.logb 2 (1 + u)| * 2 ^ 320) := by
      rw [hsign]
      conv_lhs => rw [hLu]
      ring
    rw [e, abs_mul, e1, one_mul]
    exact h
  have h4 : 4 * (U : ℝ) / 2 ^ 223 ≤ 2 ^ 15 := by
    have : (U : ℝ) ≤ 2 ^ 236 := by exact_mod_cast hU2
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 4 by
      norm_num)) (show (0 : ℝ) ≤ 2 ^ 223 by positivity)
    exact this.trans (by norm_num)
  have h5 := abs_sub_le (if 2 ^ 63 ≤ wT then -(M2 : ℝ) else (M2 : ℝ))
    (Real.logb 2 (1 + u) * 2 ^ 320) (Real.logb 2 (1 + v) * 2 ^ 320)
  have h6 : |Real.logb 2 (1 + u) * 2 ^ 320 - Real.logb 2 (1 + v) * 2 ^ 320| ≤ 2 ^ 34 := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320)]
    exact hlb
  have h7 : (2 : ℝ) ^ 15 + 1 + 2 ^ 34 ≤ 2 ^ 35 := by norm_num
  exact h5.trans ((add_le_add (hM.trans (add_le_add h4 le_rfl)) h6).trans h7)

/-- On a normal positive binary64, the word that `log2`'s accurate path takes is its own. -/
private theorem cn_accW {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (h : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    l64AccW x = ExecFloat.Binary.toNatBits x := by
  have hw := toNatBits_lt64 x
  have h2 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, hpos]
  have e : wMinN.toNat = 2 ^ 52 := rfl
  have hc : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, e]; omega
  unfold l64AccW l64Pre
  rw [ite_eq_right hc]
  simp only [BitVec.or_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hw

/-- What `X = RN(1 + x)` and `T = 1 + x - X` are: `X` positive and normal, `|T| ≤ X/2^52`, the
exponent of `T` at most `X`'s, and, past `2^-8`, `T` normal unless it is zero. -/
theorem cn_facts {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (h2 : 1 / 2 ^ 126 ≤ |val x|)
    {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    ∃ X T : Binary64, Fin64 X ∧ Fin64 T ∧ Xw = ExecFloat.Binary.toNatBits X ∧
      Tw = ExecFloat.Binary.toNatBits T ∧ val X + val T = 1 + val x ∧ 0 < val X ∧
      |val T| ≤ val X / 2 ^ 52 ∧ 2 ^ 52 ≤ Xw % 2 ^ 63 ∧ Xw < 2 ^ 63 ∧ cnBe Tw ≤ cnBe Xw ∧
      970 ≤ cnBe Xw ∧ (1 / 256 < |val x| → Tw % 2 ^ 63 ≠ 0 → 2 ^ 52 ≤ Tw % 2 ^ 63) := by
  obtain ⟨hXw, hTw, hq⟩ := hw
  have h126 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 126 := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := normal_of_abs hx (h126.trans h2)
  -- `X + T = 1 + x`
  have hx1 : -1 + 1 / 2 ^ 53 ≤ val x := by
    have hav := (abs_cn hx hn)
    by_cases hneg : val x < 0
    · have hlt : |val x| < 1 := by rw [abs_of_neg hneg]; linarith only [h1]
      -- a binary64 above `-1` is at least `-1 + 2^-53`
      obtain ⟨ha, hm1, hm2⟩ := hav
      set mx := cnMx (ExecFloat.Binary.toNatBits x)
      set be := cnBe (ExecFloat.Binary.toNatBits x)
      have hbe : be ≤ 1022 := by
        by_contra hc
        have hz : (2 : ℝ) ^ (-52 : ℤ) ≤ 2 ^ ((be : ℤ) - 1075) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have := mul_le_mul (show (2 : ℝ) ^ 52 ≤ mx by exact_mod_cast hm1) hz (by positivity)
          (Nat.cast_nonneg _)
        have e : (2 : ℝ) ^ 52 * 2 ^ (-52 : ℤ) = 1 := by norm_num
        linarith only [this, e, ha, hlt]
      have hz : (2 : ℝ) ^ ((be : ℤ) - 1075) = 1 / 2 ^ (1075 - be) := by
        rw [one_div, ← zpow_natCast, ← zpow_neg]
        congr 1; push_cast [show be ≤ 1075 by omega]; ring
      have hlt' : mx < 2 ^ (1075 - be) := by
        rw [ha, hz, mul_one_div, div_lt_one (by positivity)] at hlt
        exact_mod_cast hlt
      have hle : (mx : ℝ) + 1 ≤ 2 ^ (1075 - be) := by exact_mod_cast hlt'
      have h53 : (2 : ℝ) ^ (1075 - be) * 1 ≥ 2 ^ 53 :=
        by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : |val x| ≤ 1 - 1 / 2 ^ (1075 - be) := by
        rw [ha, hz]
        have h5 : (mx : ℝ) * (1 / 2 ^ (1075 - be)) ≤
            (2 ^ (1075 - be) - 1) * (1 / 2 ^ (1075 - be)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hle]) (by positivity)
        refine h5.trans_eq ?_
        field_simp
      have hbe' : 1 ≤ 1075 - be := by omega
      -- the finer bound
      rcases Nat.lt_or_ge be 1022 with hb | hb
      · have hz2 : (2 : ℝ) ^ ((be : ℤ) - 1075) ≤ 2 ^ (-54 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have := mul_le_mul (show (mx : ℝ) ≤ 2 ^ 53 by exact_mod_cast hm2.le) hz2 (by positivity)
          (by positivity)
        have e : (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 := by norm_num
        have e2 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
        rw [abs_of_neg hneg] at ha
        rw [e] at this
        linarith only [this, e2, ha]
      · have hb' : be = 1022 := by omega
        rw [hb', show 1075 - 1022 = 53 by norm_num, abs_of_neg hneg] at h4
        linarith only [h4]
    · have : (-1 : ℝ) + 1 / 2 ^ 53 ≤ 0 := by norm_num
      linarith only [this, not_lt.1 hneg]
  obtain ⟨fX, fT, hXT, hX53, hTX⟩ := Mathri.Log1p.log1pT_spec hx hx1 hn
  set X := (Mathri.Log1p.log1pT x).1 with hXd
  set T := (Mathri.Log1p.log1pT x).2 with hTd
  clear_value X T
  have hX0 : 0 < val X := lt_of_lt_of_le (by positivity) hX53
  have h1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 105 := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-105 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have h53 : (1 : ℝ) / 2 ^ 105 ≤ 1 / 2 ^ 53 := by norm_num
  have hXn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X % 2 ^ 63 := by
    refine normal_of_abs fX ?_
    rw [abs_of_pos hX0]
    exact h1022.trans (h53.trans hX53)
  have hXlt : ExecFloat.Binary.toNatBits X < 2 ^ 63 := by
    have h64 := toNatBits_lt64 X
    by_contra hc
    have := (val_word_sign X fX).2.1 (by omega)
    linarith only [this, hX0]
  have hBe : cnBe (ExecFloat.Binary.toNatBits T) ≤ cnBe (ExecFloat.Binary.toNatBits X) := by
    by_cases hTs : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits T % 2 ^ 63
    · obtain ⟨haT, hT1, -⟩ := abs_cn fT hTs
      obtain ⟨haX, -, hX2⟩ := abs_cn fX hXn
      rw [abs_of_pos hX0] at haX
      by_contra hc
      have hz : (2 : ℝ) ^ ((cnBe (ExecFloat.Binary.toNatBits X) : ℤ) - 1075) ≤
          2 ^ ((cnBe (ExecFloat.Binary.toNatBits T) : ℤ) - 1075) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have k1 := mul_le_mul (show (2 : ℝ) ^ 52 ≤ (cnMx (ExecFloat.Binary.toNatBits T) : ℝ) by
        exact_mod_cast hT1) hz (by positivity) (Nat.cast_nonneg _)
      have k2 := mul_lt_mul_of_pos_right (show (cnMx (ExecFloat.Binary.toNatBits X) : ℝ) < 2 ^ 53 by
        exact_mod_cast hX2) (show (0 : ℝ) <
          2 ^ ((cnBe (ExecFloat.Binary.toNatBits X) : ℤ) - 1075) by positivity)
      rw [← haT] at k1
      rw [← haX] at k2
      have k3 : val X / 2 ^ 52 < 2 ^ 1 *
          2 ^ ((cnBe (ExecFloat.Binary.toNatBits X) : ℤ) - 1075) := by
        rw [div_lt_iff₀ (by positivity)]
        exact k2.trans_eq (by ring)
      have k4 : (2 : ℝ) ^ 1 ≤ 2 ^ 52 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have k5 := mul_le_mul_of_nonneg_right k4
        (show (0 : ℝ) ≤ 2 ^ ((cnBe (ExecFloat.Binary.toNatBits X) : ℤ) - 1075) by positivity)
      linarith only [k1, k3, k5, hTX]
    · have : cnBe (ExecFloat.Binary.toNatBits T) = 0 := by unfold cnBe; omega
      omega
  have hbX : 970 ≤ cnBe (ExecFloat.Binary.toNatBits X) := by
    obtain ⟨ha, -, hm2⟩ := abs_cn fX hXn
    rw [abs_of_pos hX0] at ha
    by_contra hc
    have hz : (2 : ℝ) ^ ((cnBe (ExecFloat.Binary.toNatBits X) : ℤ) - 1075) ≤ 2 ^ (-106 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_lt_mul_of_pos_right (show (cnMx (ExecFloat.Binary.toNatBits X) : ℝ) < 2 ^ 53 by
      exact_mod_cast hm2) (show (0 : ℝ) <
        2 ^ ((cnBe (ExecFloat.Binary.toNatBits X) : ℤ) - 1075) by positivity)
    have h4 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have e : (2 : ℝ) ^ 53 * 2 ^ (-106 : ℤ) = 1 / 2 ^ 53 := by norm_num
    refine absurd (lt_of_lt_of_le this h4) (not_lt.2 ?_)
    rw [e, ← ha]; exact hX53
  refine ⟨X, T, fX, fT, hXw, hTw, hXT, hX0, hTX, by rw [hXw]; exact hXn, by rw [hXw]; exact hXlt,
    by rw [hXw, hTw]; exact hBe, by rw [hXw]; exact hbX, fun h3 hT0 => ?_⟩
  rw [hTw] at hT0 ⊢
  have hT : val T ≠ 0 := (val_word_sign T fT).2.2.1 hT0
  have h1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 105 := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-105 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  refine normal_of_abs fT (h1022.trans ?_)
  have hbx : 1014 ≤ cnBe (ExecFloat.Binary.toNatBits x) := by
    obtain ⟨ha, -, hm2⟩ := abs_cn hx hn
    by_contra hc
    have hz : (2 : ℝ) ^ ((cnBe (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) ≤ 2 ^ (-62 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul (show (cnMx (ExecFloat.Binary.toNatBits x) : ℝ) ≤ 2 ^ 53 by
      exact_mod_cast hm2.le) hz (by positivity) (by positivity)
    have e : (2 : ℝ) ^ 53 * 2 ^ (-62 : ℤ) ≤ 1 / 256 := by norm_num
    exact absurd h3 (not_lt.2 (ha.trans_le (this.trans e)))
  obtain ⟨zx, hzx⟩ := val_mult hx hn (k := 970) (le_trans (by norm_num) hbx)
  obtain ⟨zX, hzX⟩ := val_mult fX hXn (k := 970) hbX
  have e105 : (2 : ℝ) ^ (((970 : ℕ) : ℤ) - 1075) = 1 / 2 ^ 105 := by norm_num
  rw [e105] at hzx hzX
  have hTz : val T = ((2 ^ 105 + zx - zX : ℤ) : ℝ) * (1 / 2 ^ 105) := by
    have e : val T = 1 + val x - val X := by linarith only [hXT]
    rw [e, hzx, hzX]; push_cast; ring
  have hz0 : (2 ^ 105 + zx - zX : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_mul] at hTz
    exact hT hTz
  have h1z : (1 : ℝ) ≤ |((2 ^ 105 + zx - zX : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  rw [hTz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 105)]
  exact le_mul_of_one_le_left (by positivity) h1z

/-- **The logarithm's error**: for `2^-126 ≤ |x|`, `-1 < x`, and any `N ≤ 2^63` with
`N·|log2(1 + x)| ≤ 1100`, `N·|S1 - S2 - log2(1 + x)·2^320| ≤ 2^65`. -/
theorem cnLog_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (h2 : 1 / 2 ^ 126 ≤ |val x|)
    {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) {N : ℕ} (hN : N ≤ 2 ^ 63)
    (hNL : (N : ℝ) * |Real.logb 2 (1 + val x)| ≤ 1100) :
    (N : ℝ) * |((cnLog D (ExecFloat.Binary.toNatBits x) Xw Tw qw).1 : ℝ) -
        (cnLog D (ExecFloat.Binary.toNatBits x) Xw Tw qw).2 -
        Real.logb 2 (1 + val x) * 2 ^ 320| ≤ 2 ^ 65 := by
  obtain ⟨hXw, hTw, hq⟩ := hw
  have h126 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 126 := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := normal_of_abs hx (h126.trans h2)
  have h8 : wordAbs 0x3f70000000000000 = 1 / 256 := by unfold wordAbs; norm_num
  have hcmp := word_cmp hx (c := 0x3f70000000000000) (by norm_num)
  rw [h8] at hcmp
  unfold cnLog
  by_cases hsm : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3f70000000000000
  · rw [ite_eq_left hsm]
    have h3 : |val x| ≤ 1 / 256 := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3f70000000000000 with h | h
      · exact (hcmp.1 h).le
      · exact (hcmp.2.1 (le_antisymm hsm h)).le
    have h := cnM1_err hD hx h1 h2 h3 hN hNL
    dsimp only
    by_cases hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
    · rw [ite_eq_left hs] at h ⊢
      refine le_trans (le_of_eq ?_) h
      dsimp only; push_cast; ring_nf
    · rw [ite_eq_right hs] at h ⊢
      refine le_trans (le_of_eq ?_) h
      dsimp only; push_cast; ring_nf
  rw [ite_eq_right hsm]
  have h3 : 1 / 256 < |val x| := hcmp.2.2 (by omega)
  obtain ⟨X, T, fX, fT, hXw, hTw, hXT, hX0, hTX, hXn, -, -, -, hTn0⟩ :=
    cn_facts hx h1 h2 (qw := qw) ⟨hXw, hTw, hq⟩
  rw [hXw] at hXn
  have haW : paLog D Xw = paLog D (l64AccW X) := by rw [cn_accW fX hX0 hXn, hXw]
  have hpl := paLog_err hI hDL hD hRn fX hX0
  rw [← haW] at hpl
  have h1x : 0 < 1 + val x := by linarith only [h1]
  set v : ℝ := val T / val X with hvd
  have hv1 : 1 + val x = val X * (1 + v) := by
    rw [hvd, ← hXT]; field_simp
  have hratio : |v| ≤ 1 / 2 ^ 52 := by
    rw [hvd, abs_div, abs_of_pos hX0, div_le_iff₀ hX0, div_mul_eq_mul_div, one_mul]
    exact hTX
  have h52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 4 := by norm_num
  have hv0 : 0 < 1 + v := by
    have := (abs_le.1 hratio).1; linarith only [this, h52]
  have hL : Real.logb 2 (1 + val x) = Real.logb 2 (val X) + Real.logb 2 (1 + v) := by
    rw [hv1, Real.logb_mul hX0.ne' hv0.ne']
  have hl : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hl2 := Mathri.Real.log2_gt
  have hLv : |Real.logb 2 (1 + v)| ≤ 1 / 2 ^ 50 := by
    have h4 := Real.abs_log_sub_add_sum_range_le (x := -v)
      (by rw [abs_neg]; exact (hratio.trans h52).trans_lt (by norm_num)) 0
    simp only [Finset.sum_range_zero, zero_add, abs_neg, sub_neg_eq_add, pow_one] at h4
    have h5 : |v| / (1 - |v|) ≤ 1 / 2 ^ 52 * 2 := by
      have h6 : (1 : ℝ) / 2 ≤ 1 - |v| := by linarith only [hratio, h52]
      rw [div_le_iff₀ (by linarith only [h6])]
      have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 1 / 2 ^ 52 * 2 by positivity)
      linarith only [this, hratio]
    have h7 := h4.trans h5
    rw [Mathri.Real.logb2_eq, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    refine h7.trans ?_
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith only [hl2])
      (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
    exact le_trans (by norm_num) this
  -- `|L| ≥ 1/200`, so `N < 2^18`
  have hLlo : 1 / 200 ≤ |Real.logb 2 (1 + val x)| := by
    have h4 := abs_log_ge h1
    have h5 : 1 / 257 ≤ |val x| / (1 + |val x|) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h3]
    have hl3 : Real.log 2 ≤ 7 / 10 := by
      have := Real.log_two_lt_d9; linarith only [this]
    rw [Mathri.Real.logb2_eq, abs_div, abs_of_pos hl, le_div_iff₀ hl]
    linarith only [h4, h5, hl3]
  have hN18 : (N : ℝ) ≤ 2 ^ 18 := by
    have := (mul_le_mul_of_nonneg_left hLlo (Nat.cast_nonneg (α := ℝ) N)).trans hNL
    have e : (1100 : ℝ) * 200 ≤ 2 ^ 18 := by norm_num
    linarith only [this, e]
  -- `pow`'s logarithm of `X`
  have hA : (N : ℝ) * |((paLog D Xw).1 : ℝ) - (paLog D Xw).2 - Real.logb 2 (val X) * 2 ^ 320| ≤
      2 ^ 62 := by
    have hNX : (N : ℝ) * |Real.logb 2 (val X)| ≤ 1101 := by
      have h4 : |Real.logb 2 (val X)| ≤ |Real.logb 2 (1 + val x)| + 1 / 2 ^ 50 := by
        have e : Real.logb 2 (val X) =
            Real.logb 2 (1 + val x) - Real.logb 2 (1 + v) := by rw [hL]; ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add le_rfl hLv)
      have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) N)
      have h6 : (N : ℝ) * (1 / 2 ^ 50) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hN18 (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
        exact this.trans (by norm_num)
      rw [mul_add] at h5
      linarith only [h5, h6, hNL]
    rcases hpl with h | ⟨-, h⟩
    · have h4 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)
      have e : (N : ℝ) * (|Real.logb 2 (val X)| * 2 ^ 320 / 2 ^ 270 + 1) =
          N * |Real.logb 2 (val X)| * 2 ^ 50 + N := by
        rw [show (2 : ℝ) ^ 320 = 2 ^ 50 * 2 ^ 270 by rw [← pow_add], ← mul_assoc,
          mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ 270 ≠ 0)]
        ring
      have h5 := mul_le_mul_of_nonneg_right hNX (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
      have h6 : (1101 : ℝ) * 2 ^ 50 + 2 ^ 18 ≤ 2 ^ 62 := by norm_num
      exact (h4.trans_eq e).trans ((add_le_add h5 hN18).trans h6)
    · have := mul_le_mul hN18 h (abs_nonneg _) (by positivity)
      exact this.trans (by norm_num)
  have h62 : (2 : ℝ) ^ 62 ≤ 2 ^ 65 := by norm_num
  dsimp only
  by_cases hT0 : Tw % 2 ^ 63 = 0
  · rw [ite_eq_left hT0]
    have hT : val T = 0 := (val_word_sign T fT).2.2.2 (by rw [← hTw]; exact hT0)
    have hv : v = 0 := by rw [hvd, hT, zero_div]
    rw [hL, hv, add_zero, Real.logb_one, add_zero]
    exact hA.trans h62
  rw [ite_eq_right hT0]
  have hT : val T ≠ 0 := (val_word_sign T fT).2.2.1 (by rw [← hTw]; exact hT0)
  have hTn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits T % 2 ^ 63 := by
    rw [← hTw]; exact hTn0 h3 hT0
  have hM := cnM2_err hD fX fT hXn hX0 hTn hTX (qw := qw) (by rw [← hXw]; exact hq)
  rw [← hXw, ← hTw, ← hvd] at hM
  set M2 := cnHs D (decide (2 ^ 63 ≤ Tw)) (cnU Xw Tw qw) with hM2d
  set S := paLog D Xw with hSd
  clear_value M2 S
  have hsum : (N : ℝ) * (|(S.1 : ℝ) - S.2 - Real.logb 2 (val X) * 2 ^ 320| +
      |(if 2 ^ 63 ≤ Tw then -(M2 : ℝ) else (M2 : ℝ)) - Real.logb 2 (1 + v) * 2 ^ 320|) ≤
      2 ^ 65 := by
    have h4 := mul_le_mul hN18 hM (abs_nonneg _) (by positivity)
    have h5 : (2 : ℝ) ^ 18 * 2 ^ 35 + 2 ^ 62 ≤ 2 ^ 65 := by norm_num
    rw [mul_add]
    linarith only [hA, h4, h5]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hsum
  refine le_trans (le_of_eq ?_) (abs_add_le _ _)
  congr 1
  rw [hL]
  split_ifs <;> push_cast <;> ring

/-- **The exponent**: with `S1 - S2` as `cnLog_err` gives it, `paToff S1 S2 N E` (`E = 1075`,
plus `2048` for `n < 0`) is within `3` units of `(2048 + n·L)·2^256`, and `T < 2^267`. -/
theorem cnToff_err {S1 S2 N : ℕ} {nneg : Bool} {L : ℝ} (_hN : N ≤ 2 ^ 63) (hNL :
    (N : ℝ) * |L| ≤ 1100)
    (hS : (N : ℝ) * |(S1 : ℝ) - S2 - L * 2 ^ 320| ≤ 2 ^ 65) :
    |(paToff S1 S2 N (if nneg then 3123 else 1075) : ℝ) -
        (2048 + (if nneg then -1 else 1) * (N : ℝ) * L) * 2 ^ 256| ≤ 3 ∧
      paTAbs S1 S2 N (if nneg then 3123 else 1075) < 2 ^ 267 := by
  set E := if nneg then 3123 else 1075 with hE
  set S := if S1 < S2 then S2 - S1 else S1 - S2 with hSd
  set D : ℝ := (S1 : ℝ) - S2 with hDd
  have hSD : (S : ℝ) = |D| := by
    rw [hSd, hDd]
    split_ifs with h
    · have h' : (S1 : ℝ) < S2 := by exact_mod_cast h
      rw [Nat.cast_sub h.le, abs_of_neg (by linarith only [h'])]; ring
    · have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast not_lt.1 h
      rw [Nat.cast_sub (not_lt.1 h), abs_of_nonneg (by linarith only [h'])]
  set T := paTAbs S1 S2 N E with hTd
  have hsh : 1139 - E % 2048 = 64 := by rw [hE]; cases nneg <;> rfl
  have hT : T = N * S / 2 ^ 64 := by rw [hTd, paTAbs, hsh]
  have hT1 : (T : ℝ) ≤ N * |D| / 2 ^ 64 := by
    rw [← hSD, le_div_iff₀ (by positivity), hT]
    exact_mod_cast Nat.div_mul_le_self (N * S) (2 ^ 64)
  have hT2 : (N : ℝ) * |D| / 2 ^ 64 < T + 1 := by
    rw [← hSD, div_lt_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := N * S) (show 0 < 2 ^ 64 by positivity)
    rw [← hT] at this
    have h : N * S < (T + 1) * 2 ^ 64 := by rw [add_mul, one_mul]; exact this
    exact_mod_cast h
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hdiff : |(N : ℝ) * (D - L * 2 ^ 320) / 2 ^ 64| ≤ 2 := by
    rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64),
      div_le_iff₀ (by positivity)]
    exact hS.trans (by norm_num)
  have hTle0 : (T : ℝ) ≤ 1101 * 2 ^ 256 := by
    have h2 : |D| ≤ |L * 2 ^ 320| + |D - L * 2 ^ 320| := by
      have := abs_add_le (L * 2 ^ 320) (D - L * 2 ^ 320); rwa [add_sub_cancel] at this
    have h3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hN0)
      (show (0 : ℝ) ≤ 2 ^ 64 by positivity)
    have e : (N : ℝ) * (|L * 2 ^ 320| + |D - L * 2 ^ 320|) / 2 ^ 64 =
        N * |L| * 2 ^ 256 + N * |D - L * 2 ^ 320| / 2 ^ 64 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 320),
        show (2 : ℝ) ^ 320 = 2 ^ 256 * 2 ^ 64 by rw [← pow_add], mul_add, add_div]
      congr 1
      field_simp
    have h4 : (N : ℝ) * |D - L * 2 ^ 320| / 2 ^ 64 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; exact hS.trans (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right hNL (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
    have h6 : (1100 : ℝ) * 2 ^ 256 + 2 ≤ 1101 * 2 ^ 256 := by norm_num
    linarith only [hT1, h3, e, h4, h5, h6]
  have hTle : T ≤ 2048 * 2 ^ 256 := by
    have : (T : ℝ) ≤ 2048 * 2 ^ 256 := hTle0.trans (by norm_num)
    exact_mod_cast this
  have hT267 : T < 2 ^ 267 := by
    have : (T : ℝ) < 2 ^ 267 := hTle0.trans_lt (by norm_num)
    exact_mod_cast this
  refine ⟨?_, hT267⟩
  obtain ⟨ε, hε, hTo, hyD⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (paToff S1 S2 N E : ℝ) = 2048 * 2 ^ 256 + ε * T ∧
        (if nneg then (-1 : ℝ) else 1) * D = ε * |D| := by
    have hEb : decide (E / 2048 % 2 = 1) = nneg := by rw [hE]; cases nneg <;> rfl
    have key : ∀ (b c : Bool), decide (S1 < S2) = b → nneg = c →
        (paToff S1 S2 N E : ℝ) = 2048 * 2 ^ 256 + (if b != c then (-1 : ℝ) else 1) * T := by
      intro b c hb hc
      unfold paToff paTNeg
      rw [← hTd, hEb, hb, hc]
      split_ifs
      · rw [Nat.cast_sub hTle]; push_cast; ring
      · push_cast; ring
    refine ⟨if decide (S1 < S2) != nneg then -1 else 1, by split_ifs <;> simp,
      key _ _ rfl rfl, ?_⟩
    have hD : D = (if decide (S1 < S2) then (-1 : ℝ) else 1) * |D| := by
      rcases Nat.lt_or_ge S1 S2 with h | h
      · have h' : (S1 : ℝ) < S2 := by exact_mod_cast h
        rw [decide_eq_true h, ite_eq_left rfl, abs_of_neg (by rw [hDd]; linarith only [h'])]; ring
      · have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast h
        rw [decide_eq_false (not_lt.2 h), ite_eq_right Bool.false_ne_true,
          abs_of_nonneg (by rw [hDd]; linarith only [h'])]
        ring
    generalize decide (S1 < S2) = b at hD ⊢
    conv_lhs => rw [hD]
    cases b <;> cases nneg <;> simp
  have hσ : |ε * T - (if nneg then (-1 : ℝ) else 1) * (N : ℝ) * D / 2 ^ 64| ≤ 1 := by
    have e : (if nneg then (-1 : ℝ) else 1) * (N : ℝ) * D = ε * (N * |D|) := by
      calc (if nneg then (-1 : ℝ) else 1) * (N : ℝ) * D
          = N * ((if nneg then (-1 : ℝ) else 1) * D) := by ring
        _ = ε * (N * |D|) := by rw [hyD]; ring
    rw [e, mul_div_assoc]
    rcases hε with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;>
      linarith only [hT1, hT2]
  have e : (paToff S1 S2 N E : ℝ) -
        (2048 + (if nneg then -1 else 1) * (N : ℝ) * L) * 2 ^ 256 =
      (ε * T - (if nneg then (-1 : ℝ) else 1) * (N : ℝ) * D / 2 ^ 64) +
        (if nneg then (-1 : ℝ) else 1) * ((N : ℝ) * (D - L * 2 ^ 320) / 2 ^ 64) := by
    rw [hTo, show (2 : ℝ) ^ 320 = 2 ^ 256 * 2 ^ 64 by rw [← pow_add]]
    field_simp
    ring
  rw [e]
  have h1 : |(if nneg then (-1 : ℝ) else 1)| = 1 := by cases nneg <;> simp
  have := abs_add_le (ε * T - (if nneg then (-1 : ℝ) else 1) * (N : ℝ) * D / 2 ^ 64)
    ((if nneg then (-1 : ℝ) else 1) * ((N : ℝ) * (D - L * 2 ^ 320) / 2 ^ 64))
  rw [abs_mul (if nneg then (-1 : ℝ) else 1), h1, one_mul] at this
  linarith only [this, hσ, hdiff]

end Mathri.Compoundn
