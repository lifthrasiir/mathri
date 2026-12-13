/-
Both inputs of the correctly rounded binary64 `hypot` subnormal: words `a, b < 2^52`, values
`a·2^-1074` and `b·2^-1074`, and `h = H·2^-1074` with `H = √(a² + b²) < 2^52.5`. The result is the
word `K'` of the integer nearest `H` (`denK_spec`):

    A = cvt(a), B = cvt(b), th = √(A·A + B·B)        within 1.42 of H
    K = round(th) (bits of th + 2^52 when th < 2^52, else of th itself)
    4H² - (2K ± 1)², exactly modulo 2^64            → K' = K + 1, K or K - 1

`4(a² + b²)` is even and `(2K ± 1)²` odd, so `H` is never a half-integer: no ties.
-/
module

public import Mathri.Hypot.F64.CR.TinyRoot

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A word as the image of its value. -/
theorem bv_cast {b : BitVec 64} {n : ℕ} (h : b.toNat = n) : b = ((n : ℤ) : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_intCast, h]
  have := b.isLt
  omega

/-- `4a² + 4b² - (2K ± 1)²` modulo `2^64`. -/
private theorem den_res {wM wm k : BitVec 64} {a b K : ℕ} (ha : wM.toNat = a) (hb : wm.toNat = b)
    (hk : k.toNat = K) :
    4#64 * wM * wM + 4#64 * wm * wm - (k + k + 1#64) * (k + k + 1#64) =
        ((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K + 1) ^ 2 : ℤ) : BitVec 64) ∧
      4#64 * wM * wM + 4#64 * wm * wm - (k + k - 1#64) * (k + k - 1#64) =
        ((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K - 1) ^ 2 : ℤ) : BitVec 64) := by
  rw [bv_cast ha, bv_cast hb, bv_cast hk]
  constructor <;>
  · push_cast
    simp only [show (1#64) = (1 : BitVec 64) from rfl, show (2#64) = (2 : BitVec 64) from rfl,
      show (4#64) = (4 : BitVec 64) from rfl]
    ring

/-- The residues are odd. -/
private theorem den_odd (a b K : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    4 * a ^ 2 + 4 * b ^ 2 - (2 * K + s) ^ 2 ≠ 0 := by
  have : 4 * a ^ 2 + 4 * b ^ 2 - (2 * K + s) ^ 2 =
      2 * (2 * a ^ 2 + 2 * b ^ 2 - 2 * K ^ 2 - 2 * K * s) - s ^ 2 := by ring
  rw [this]
  generalize 2 * a ^ 2 + 2 * b ^ 2 - 2 * K ^ 2 - 2 * K * s = m
  rcases hs with rfl | rfl <;> omega

/-- **The correction**: from the signs of `4H² - (2K ± 1)²`, the integer nearest `H`. -/
private theorem den_fix {H : ℝ} {K : ℕ} (hH1 : 1 ≤ H) (hK : |(K : ℝ) - H| ≤ 146 / 100) :
    (0 < 4 * H ^ 2 - (2 * K + 1) ^ 2 → |((K + 1 : ℕ) : ℝ) - H| < 1 / 2) ∧
      (4 * H ^ 2 - (2 * K + 1) ^ 2 < 0 → 0 < 4 * H ^ 2 - (2 * K - 1) ^ 2 →
        |(K : ℝ) - H| < 1 / 2) ∧
      (4 * H ^ 2 - (2 * K - 1) ^ 2 < 0 → 1 ≤ K ∧ |((K - 1 : ℕ) : ℝ) - H| < 1 / 2) := by
  have hK' := abs_le.1 hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨fun hp => ?_, fun hp hm => ?_, fun hm => ?_⟩
  · have : 2 * (K : ℝ) + 1 < 2 * H := by
      have := abs_lt_of_sq_lt_sq (show (2 * (K : ℝ) + 1) ^ 2 < (2 * H) ^ 2 by linarith only [hp])
        (by linarith only [hH1])
      exact (abs_lt.1 this).2
    push_cast; rw [abs_lt]; constructor <;> linarith only [this, hK'.1, hK'.2]
  · have h1 : 2 * H < 2 * (K : ℝ) + 1 := by
      have := abs_lt_of_sq_lt_sq (show (2 * H) ^ 2 < (2 * (K : ℝ) + 1) ^ 2 by linarith only [hp])
        (by linarith only [hK0])
      exact (abs_lt.1 this).2
    have h2 : 2 * (K : ℝ) - 1 < 2 * H := by
      have := abs_lt_of_sq_lt_sq (show (2 * (K : ℝ) - 1) ^ 2 < (2 * H) ^ 2 by linarith only [hm])
        (by linarith only [hH1])
      exact (abs_lt.1 this).2
    rw [abs_lt]; constructor <;> linarith only [h1, h2]
  · have h1 : 2 * H < |2 * (K : ℝ) - 1| := by
      have := abs_lt_of_sq_lt_sq (show (2 * H) ^ 2 < |2 * (K : ℝ) - 1| ^ 2 by
        rw [sq_abs]; linarith only [hm]) (abs_nonneg _)
      exact lt_of_le_of_lt (le_abs_self _) this
    have h2 : 2 * H < 2 * (K : ℝ) - 1 := by
      rcases abs_cases (2 * (K : ℝ) - 1) with ⟨he, -⟩ | ⟨he, hn⟩
      · rw [he] at h1; exact h1
      · rw [he] at h1; linarith only [h1, hn, hK0, hH1]
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ K := by linarith only [h2, hH1]
      exact_mod_cast this
    refine ⟨hK1, ?_⟩
    rw [Nat.cast_sub hK1]; push_cast
    rw [abs_lt]; constructor <;> linarith only [h2, hK'.1, hK'.2]

set_option maxRecDepth 8000 in
/-- **The subnormal path is correctly rounded.** -/
theorem denK_spec {wM wm : BitVec 64} (h1 : 1 ≤ wm.toNat) (h2 : wm.toNat ≤ wM.toNat)
    (h3 : wM.toNat < 2 ^ 52) :
    Fin64 (denK wM wm) ∧ val (denK wM wm) = Model.roundAt fmt
      (Real.sqrt (((wM.toNat : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((wm.toNat : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2)) := by
  obtain ⟨fth, th0, th1, thlt, thall⟩ := den_th h1 h2 h3
  obtain ⟨k53, khalf, keq⟩ := roundW_spec fth th0 th1
  unfold denK
  generalize ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm) = th at *
  generalize roundW th = k at *
  generalize hK : k.toNat = K at k53 khalf keq
  generalize ha : wM.toNat = a at h1 h2 h3 thlt thall
  generalize hb : wm.toNat = b at h1 h2 h3 thlt thall
  set H := Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) with hHdef
  have hH2 : H ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hH1 : 1 ≤ H := by
    rw [hHdef]; exact Real.le_sqrt_of_sq_le (by nlinarith only [ha1, sq_nonneg (b : ℝ)])
  have hHb : H < 2 ^ 53 - 1 := by
    have hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < (2 ^ 53 - 1) ^ 2 := by
      have hA : (a : ℝ) < 2 ^ 52 := by exact_mod_cast h3
      have hB : (b : ℝ) < 2 ^ 52 := by exact_mod_cast (show b < 2 ^ 52 by omega)
      nlinarith only [hA, hB, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    exact (abs_lt_of_sq_lt_sq (hH2 ▸ hab) (by norm_num)).trans_le' (le_abs_self _)
  -- `K` within `1.46` of `H`
  have hKH : |(K : ℝ) - H| ≤ 146 / 100 := by
    by_cases hc : val th < 2 ^ 52
    · have := thlt hc
      have := abs_sub_le (K : ℝ) (val th) H
      linarith only [this, khalf, thlt hc]
    · rw [keq (not_lt.1 hc)]; exact thall
  obtain ⟨fx1, fx2, fx3⟩ := den_fix hH1 hKH
  obtain ⟨rp, rm⟩ := den_res ha hb hK
  rw [rp, rm]
  -- the residues are within `2^63`
  have hres : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      |4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K + s) ^ 2| < 2 ^ 63 ∧
        ((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K + s) ^ 2 : ℤ) : ℝ) =
          4 * H ^ 2 - (2 * K + s) ^ 2 := by
    intro s hs
    have he : ((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K + s) ^ 2 : ℤ) : ℝ) =
        4 * H ^ 2 - (2 * K + s) ^ 2 := by rw [hH2]; push_cast; ring
    refine ⟨?_, he⟩
    have hs' : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hd : |2 * H - 2 * K - s| ≤ 4 := by
      have := abs_sub (2 * H - 2 * K) (s : ℝ)
      have h4 : |2 * H - 2 * (K : ℝ)| ≤ 2 * (146 / 100) := by
        rw [show 2 * H - 2 * (K : ℝ) = -(2 * ((K : ℝ) - H)) by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hKH]
      linarith only [this, h4, hs']
    have hsum : |2 * H + 2 * K + s| ≤ 2 ^ 55 := by
      have hK' := abs_le.1 hKH
      have hs'' := abs_le.1 hs'.le
      rw [abs_le]; constructor <;> linarith only [hK'.1, hK'.2, hs''.1, hs''.2, hHb, hH1]
    have : |((4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K + s) ^ 2 : ℤ) : ℝ)| < 2 ^ 63 := by
      rw [he, show 4 * H ^ 2 - (2 * K + s) ^ 2 = (2 * H - 2 * K - s) * (2 * H + 2 * K + s) by ring,
        abs_mul]
      calc |2 * H - 2 * K - s| * |2 * H + 2 * K + s| ≤ 4 * 2 ^ 55 :=
            mul_le_mul hd hsum (abs_nonneg _) (by norm_num)
        _ < 2 ^ 63 := by norm_num
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  obtain ⟨bp, ep⟩ := hres 1 (.inl rfl)
  obtain ⟨bm, em⟩ := hres (-1) (.inr rfl)
  push_cast at ep em
  rw [show (2 * (K : ℤ) + -1) = 2 * K - 1 by ring] at bm
  rw [show (2 * (K : ℝ) + -1) = 2 * K - 1 by ring] at em
  obtain ⟨-, sp⟩ := dsign bp
  obtain ⟨-, sm⟩ := dsign bm
  have op := den_odd a b K 1 (.inl rfl)
  have om := den_odd a b K (-1) (.inr rfl)
  rw [show (2 * (K : ℤ) + -1) = 2 * K - 1 by ring] at om
  -- the result: a word `r` with `|r - H| < 1/2`
  have fin_r : ∀ r : ℕ, |(r : ℝ) - H| < 1 / 2 →
      Fin64 (ExecFloat.Binary.ofNatBits r : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits r : Binary64) = Model.roundAt fmt
          (Real.sqrt (((a : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((b : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2)) := by
    intro r hr
    have hr' := abs_lt.1 hr
    have hr53 : r < 2 ^ 53 := by
      have : (r : ℝ) < 2 ^ 53 := by linarith only [hr'.2, hHb]
      exact_mod_cast this
    obtain ⟨f, v⟩ := val_int_word hr53
    refine ⟨f, ?_⟩
    rw [v]
    have hp := two_zpow_pos (-1074 : ℤ)
    have hh : Real.sqrt (((a : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((b : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2) =
        H * 2 ^ (-1074 : ℤ) := by
      rw [show ((a : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 + ((b : ℝ) * 2 ^ (-1074 : ℤ)) ^ 2 =
          ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (2 ^ (-1074 : ℤ)) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hp.le]
    rw [hh]
    symm
    have g : OnGrid ((r : ℝ) * 2 ^ (-1074 : ℤ)) := by
      have := onGrid_of_int r (-1074) (by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hr53) le_rfl
      push_cast at this; exact this
    refine rn_near g ?_
    rw [← sub_mul, abs_mul, abs_of_pos hp, abs_sub_comm,
      show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * 2 ^ (-1074 : ℤ) by
        rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num]
    exact mul_lt_mul_of_pos_right hr hp
  by_cases hcp : 0 ≤ 4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K + 1) ^ 2
  · rw [ite_eq_left (sp.2 hcp)]
    have hpos : (0 : ℝ) < 4 * H ^ 2 - (2 * K + 1) ^ 2 := by
      rw [← ep]; exact_mod_cast lt_of_le_of_ne hcp (Ne.symm op)
    have hw : (k + 1#64).toNat = K + 1 := by
      rw [BitVec.toNat_add, hK, show (1#64).toNat = 1 by norm_num]; omega
    rw [hw]; exact fin_r _ (fx1 hpos)
  rw [ite_eq_right (fun h => hcp (sp.1 h))]
  have hneg : 4 * H ^ 2 - (2 * K + 1) ^ 2 < (0 : ℝ) := by
    rw [← ep]; exact_mod_cast lt_of_not_ge hcp
  by_cases hcm : 0 ≤ 4 * (a : ℤ) ^ 2 + 4 * (b : ℤ) ^ 2 - (2 * K - 1) ^ 2
  · rw [ite_eq_left (sm.2 hcm)]
    have hpos : (0 : ℝ) < 4 * H ^ 2 - (2 * K - 1) ^ 2 := by
      rw [← em]; exact_mod_cast lt_of_le_of_ne hcm (Ne.symm om)
    exact fin_r _ (fx2 hneg hpos)
  rw [ite_eq_right (fun h => hcm (sm.1 h))]
  have hneg' : 4 * H ^ 2 - (2 * K - 1) ^ 2 < (0 : ℝ) := by
    rw [← em]; exact_mod_cast lt_of_not_ge hcm
  obtain ⟨hK1, hr⟩ := fx3 hneg'
  have hw : (k - 1#64).toNat = K - 1 := by
    rw [BitVec.toNat_sub, hK, show (1#64).toNat = 1 by norm_num]; omega
  rw [hw]; exact fin_r _ hr

end Mathri.Hypot.F64
