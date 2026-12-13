/-
The accurate path of the correctly rounded binary64 `sinh` on `[2^-26, 1/16]`, against `sinh a`:
`S = shAccSV w` lies within `2^-120·sinh a` of `F·sinh a` (`shAccSV_real`).

Every truncation and the coefficients cost below `2/F` in all (`U` within `1/F` of `a²`, Horner's
scheme within `2/F` of `P(U/F)`, `P` `1/4`-Lipschitz, `⌊A·U/F⌋` and the last product within `1/F`),
which is below `2^-163·a`; Taylor's remainder after `a^17` is below `a^19·20/(19!·19) ≤ 2^-128·a`
(`shCR_taylor`, from `Real.exp_bound`).
-/
module

public import Mathri.Sinh.F64.CR.SinhAccS
public import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Finset
open Mathri.Atan (aF arcA)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `a + a³·P(a²)` is Taylor's polynomial of `sinh` to `a^17`: within `2^-128·a` on `[0, 1/16]`. -/
private theorem shCR_taylor {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 16) :
    |Real.sinh a - (a + a ^ 3 * shCRP 0 8 (a ^ 2))| ≤ a / 2 ^ 128 := by
  have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have e1 := Real.exp_bound (x := a) ha1 (n := 19) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg]; exact ha1) (n := 19) (by norm_num)
  rw [abs_neg] at e2
  have hs : ∑ i ∈ range 19, a ^ i / (i.factorial : ℝ) - ∑ i ∈ range 19, (-a) ^ i / (i.factorial : ℝ) =
      2 * (a + a ^ 3 * shCRP 0 8 (a ^ 2)) := by
    simp only [sum_range_succ, sum_range_zero, shCRP, Nat.factorial]
    push_cast
    ring
  have hr : |a| ^ 19 * ((Nat.succ 19 : ℕ) / ((Nat.factorial 19 : ℕ) * (19 : ℕ)) : ℝ) ≤ a / 2 ^ 128 := by
    rw [abs_of_nonneg h0]
    have h18 : a ^ 18 ≤ (1 / 16) ^ 18 := pow_le_pow_left₀ h0 h1 18
    have hc : ((Nat.succ 19 : ℕ) / ((Nat.factorial 19 : ℕ) * (19 : ℕ)) : ℝ) * (1 / 16) ^ 18 ≤
        1 / 2 ^ 128 := by
      simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast; norm_num
    have hc0 : (0 : ℝ) ≤ ((Nat.succ 19 : ℕ) / ((Nat.factorial 19 : ℕ) * (19 : ℕ)) : ℝ) := by
      positivity
    have := mul_le_mul_of_nonneg_left h18 (mul_nonneg h0 hc0)
    rw [show a ^ 19 = a * a ^ 18 by ring]
    nlinarith only [this, hc, h0]
  rw [Real.sinh_eq]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> linarith only [l1, r1, l2, r2, hs, hr]

/-- A truncated quotient by `F`, scaled by `F`: `⌊x/F⌋/F` within `1/F` below `x/F²`. -/
private theorem shCR_fl (x : ℕ) : ((x / aF : ℕ) : ℝ) / 2 ^ 190 ≤ (x : ℝ) / 2 ^ 190 / 2 ^ 190 ∧
    (x : ℝ) / 2 ^ 190 / 2 ^ 190 < ((x / aF : ℕ) : ℝ) / 2 ^ 190 + 1 / 2 ^ 190 := by
  have h1 := shCR_nd_le x
  have h2 := shCR_nd_gt x
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  constructor
  · rw [div_le_div_iff_of_pos_right hF, le_div_iff₀ hF]; exact h1
  · rw [← add_div, div_lt_div_iff_of_pos_right hF, div_lt_iff₀ hF]; linarith only [h2]

/-- **The accurate path on `[2^-26, 1/16]`**, on real numbers: for `A = a·F`, `S` within
`2^-120·sinh a` of `F·sinh a`, and in `[2^134, 2^192)`. -/
theorem shAccSV_real {w : ℕ} {a : ℝ} (hA : (arcA w : ℝ) = a * 2 ^ 190) (ha0 : 1 / 2 ^ 26 ≤ a)
    (ha1 : a ≤ 1 / 16) :
    2 ^ 134 ≤ shAccSV w ∧ shAccSV w < 2 ^ 192 ∧
      |(shAccSV w : ℝ) / 2 ^ 190 - Real.sinh a| ≤ Real.sinh a / 2 ^ 120 := by
  have hF : (0 : ℝ) < 2 ^ 190 := by positivity
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨A, hAd⟩ : ∃ A, A = arcA w := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = A * A / aF := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = shCRHor U (shCRCs 0 8) := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = A * U / aF := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V, V = W * H / aF := ⟨_, rfl⟩
  have hS : shAccSV w = A + V := by rw [hVd, hWd, hHd, hUd, hAd]; rfl
  rw [← hAd] at hA
  -- `u = U/F` against `a²`
  have fU := shCR_fl (A * A)
  rw [← hUd, show ((A * A : ℕ) : ℝ) / 2 ^ 190 / 2 ^ 190 = a ^ 2 by
    push_cast; rw [hA]; field_simp] at fU
  obtain ⟨hU1, hU2⟩ := fU
  have hU0 : (0 : ℝ) ≤ (U : ℝ) / 2 ^ 190 := by positivity
  have ha2 : a ^ 2 ≤ 1 / 256 := by nlinarith only [ha, ha1]
  have hu256 : U * 256 ≤ aF := by
    have : (U : ℝ) * 256 ≤ 2 ^ 190 := by
      have := hU1.trans ha2; rw [div_le_iff₀ hF] at this; linarith only [this]
    exact_mod_cast this
  -- Horner's scheme
  obtain ⟨hH1, hH2⟩ := shCRHor_err hu256 7 0
  rw [← hHd] at hH1 hH2
  obtain ⟨u, hud⟩ : ∃ u, u = (U : ℝ) / 2 ^ 190 := ⟨_, rfl⟩
  rw [← hud] at hU1 hU2 hU0 hH1
  obtain ⟨hP0, hP1, -⟩ := shCRP_bnd 8 0 hU0 le_rfl ((hU1.trans ha2).trans (by norm_num))
  obtain ⟨-, -, hPl⟩ := shCRP_bnd 8 0 hU0 hU1 (ha2.trans (by norm_num))
  have hHr : |(H : ℝ) / 2 ^ 190 - shCRP 0 8 u| ≤ 2 / 2 ^ 190 := by
    rw [show (H : ℝ) / 2 ^ 190 - shCRP 0 8 u = ((H : ℝ) - 2 ^ 190 * shCRP 0 8 u) / 2 ^ 190 by
      field_simp, abs_div, abs_of_pos hF]
    exact div_le_div_of_nonneg_right hH1 hF.le
  have hHb : (H : ℝ) / 2 ^ 190 ≤ 1 / 5 := by
    rw [div_le_iff₀ hF]; linarith only [hH2]
  have hH0 : (0 : ℝ) ≤ (H : ℝ) / 2 ^ 190 := by positivity
  -- `W/F` against `a·u`
  have fW := shCR_fl (A * U)
  rw [← hWd, show ((A * U : ℕ) : ℝ) / 2 ^ 190 / 2 ^ 190 = a * u by
    push_cast; rw [hA, hud]; field_simp] at fW
  obtain ⟨hW1, hW2⟩ := fW
  -- `V/F` against `(W/F)·(H/F)`
  have fV := shCR_fl (W * H)
  rw [← hVd, show ((W * H : ℕ) : ℝ) / 2 ^ 190 / 2 ^ 190 =
    (W : ℝ) / 2 ^ 190 * ((H : ℝ) / 2 ^ 190) by push_cast; field_simp] at fV
  obtain ⟨hV1, hV2⟩ := fV
  -- the products
  have hau : a * u ≤ 1 / 4096 := by
    have : a * u ≤ a * a ^ 2 := mul_le_mul_of_nonneg_left hU1 ha.le
    nlinarith only [this, ha2, ha1, ha]
  have hau0 : 0 ≤ a * u := mul_nonneg ha.le hU0
  set h := (H : ℝ) / 2 ^ 190
  set Wr := (W : ℝ) / 2 ^ 190
  set p := shCRP 0 8 u
  set q := shCRP 0 8 (a ^ 2)
  have k1 : |Wr * h - a * u * p| ≤ 1 / 5 / 2 ^ 190 + 2 / 4096 / 2 ^ 190 := by
    have e : Wr * h - a * u * p = (Wr - a * u) * h + a * u * (h - p) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hH0, abs_of_nonneg hau0]
    have t1 : |Wr - a * u| * h ≤ 1 / 2 ^ 190 * (1 / 5) := by
      refine mul_le_mul ?_ hHb hH0 (by positivity)
      rw [abs_le]; constructor <;> linarith only [hW1, hW2]
    have t2 : a * u * |h - p| ≤ 1 / 4096 * (2 / 2 ^ 190) :=
      mul_le_mul hau hHr (abs_nonneg _) (by norm_num)
    linarith only [t1, t2]
  have k2 : |a * u * p - a ^ 3 * q| ≤ a / 5 / 2 ^ 190 + a / 4 / 2 ^ 190 := by
    have e : a * u * p - a ^ 3 * q = a * ((u - a ^ 2) * p + a ^ 2 * (p - q)) := by ring
    rw [e, abs_mul, abs_of_pos ha]
    have hd : |u - a ^ 2| ≤ 1 / 2 ^ 190 := by rw [abs_le]; constructor <;> linarith only [hU1, hU2]
    have t : |(u - a ^ 2) * p + a ^ 2 * (p - q)| ≤ 1 / 5 / 2 ^ 190 + 1 / 4 / 2 ^ 190 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hP0, abs_of_nonneg (sq_nonneg a)]
      have t1 : |u - a ^ 2| * p ≤ 1 / 2 ^ 190 * (1 / 5) :=
        mul_le_mul hd hP1 hP0 (by positivity)
      have hpq : |p - q| ≤ 1 / 4 / 2 ^ 190 := by
        rw [abs_sub_comm]
        refine hPl.trans ?_
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have := abs_le.1 hd; nlinarith only [this.1]
      have t2 : a ^ 2 * |p - q| ≤ 1 * (1 / 4 / 2 ^ 190) :=
        mul_le_mul (by linarith only [ha2]) hpq (abs_nonneg _) (by norm_num)
      linarith only [t1, t2]
    calc a * |(u - a ^ 2) * p + a ^ 2 * (p - q)| ≤ a * (1 / 5 / 2 ^ 190 + 1 / 4 / 2 ^ 190) :=
          mul_le_mul_of_nonneg_left t ha.le
      _ = a / 5 / 2 ^ 190 + a / 4 / 2 ^ 190 := by ring
  have kV : |(V : ℝ) / 2 ^ 190 - a ^ 3 * q| ≤ 2 / 2 ^ 190 := by
    have c1 := abs_le.1 k1
    have c2 := abs_le.1 k2
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, hV1, hV2, ha1, ha]
  have kT := shCR_taylor ha.le ha1
  have hs := Real.self_le_sinh_iff.2 ha.le
  have hSr : (shAccSV w : ℝ) / 2 ^ 190 = a + (V : ℝ) / 2 ^ 190 := by
    rw [hS]; push_cast; rw [hA]; field_simp
  have h163 : (2 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 163 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [ha0]
  have hSb : |(shAccSV w : ℝ) / 2 ^ 190 - Real.sinh a| ≤ Real.sinh a / 2 ^ 120 := by
    rw [hSr]
    have c1 := abs_le.1 kV
    have c2 := abs_le.1 kT
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, h163, hs, ha]
  refine ⟨?_, ?_, hSb⟩
  · have : (2 : ℝ) ^ 134 ≤ A := by rw [hA]; nlinarith only [ha0]
    have : 2 ^ 134 ≤ A := by exact_mod_cast this
    rw [hS]; omega
  · have hsh : Real.sinh a ≤ 1 := by
      have := abs_le.1 (Mathri.Real.sinh_taylor9 ha.le (ha1.trans (by norm_num)))
      have p3 : a ^ 3 ≤ 1 := pow_le_one₀ ha.le (by linarith only [ha1])
      have p5 : a ^ 5 ≤ 1 := pow_le_one₀ ha.le (by linarith only [ha1])
      have p7 : a ^ 7 ≤ 1 := pow_le_one₀ ha.le (by linarith only [ha1])
      have p9 : a ^ 9 ≤ 1 := pow_le_one₀ ha.le (by linarith only [ha1])
      have p11 : a ^ 11 ≤ 1 := pow_le_one₀ ha.le (by linarith only [ha1])
      linarith only [this.2, ha1, p3, p5, p7, p9, p11]
    have c := abs_le.1 hSb
    have : (shAccSV w : ℝ) < 2 ^ 192 := by
      have : (shAccSV w : ℝ) / 2 ^ 190 < 4 := by linarith only [c.2, hsh, hs, ha]
      rw [div_lt_iff₀ hF] at this; linarith only [this]
    exact_mod_cast this

end Mathri.Sinh
