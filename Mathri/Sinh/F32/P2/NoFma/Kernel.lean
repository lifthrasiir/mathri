module

public import Mathri.Sinh.F32.P2.Kernel
import Mathri.F32.Decode

@[expose] public section

/-!
The kernel of `Mathri.Sinh.shT` without FMA (`shTn`): a product and a sum for each FMA, and
`V = (w - w·r) + r` for `fma(1 - w, r, w)`, and its rounding errors (`shTn_spec`).
-/

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-! ## The kernel -/

/-- `T` from `r` and `w`, on the coefficients `e2 … e6`. -/
def shTn (e2 e3 e4 e5 e6 r w : Binary32) : Binary32 :=
  (one32 + w) * (r * r) * (r * r * (r * r * e6 + e4) + e2) +
    ((one32 - w) * r * (r * r) * (r * r * e5 + e3) + (w - w * r + r))

/-! ## A product and a sum -/

/-- The error of `a·b + c` on operands within `ea`, `eb`, `ec` of `A`, `B`, `C`. -/
noncomputable def fn (A ea B eb C ec : ℝ) : ℝ := fe (A * B) (fe A ea B eb 0 0) 1 0 C ec

theorem fn_nonneg {A ea B eb C ec : ℝ} (ha : 0 ≤ ea) (hb : 0 ≤ eb) (hc : 0 ≤ ec) :
    0 ≤ fn A ea B eb C ec :=
  fe_nonneg (fe_nonneg ha hb le_rfl) le_rfl hc

theorem madd_step {a b c : Binary32} {A B C ea eb ec : ℝ} (ha : Fin32 a) (hb : Fin32 b)
    (hc : Fin32 c) (hea : |val a - A| ≤ ea) (heb : |val b - B| ≤ eb) (hec : |val c - C| ≤ ec)
    (hs : |A * B + 0| + fx A ea B eb 0 ≤ 2 ^ (127 : ℤ))
    (hs' : |A * B * 1 + C| + fx (A * B) (fe A ea B eb 0 0) 1 0 ec ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a * b + c) ∧ |val (a * b + c) - (A * B + C)| ≤ fn A ea B eb C ec := by
  obtain ⟨fm, em⟩ := mul_step ha hb hea heb hs
  exact add_step fm hc em hec hs'

/-- One level of crude bounds, as `fe_lvl`. -/
theorem fn_lvl {A ea B eb C ec L : ℝ} (hA : |A| ≤ 4) (hB : |B| ≤ 4) (hC : |C| ≤ 4)
    (hP : |A * B| ≤ 4) (h1 : ea ≤ L) (h2 : eb ≤ L) (h3 : ec ≤ L) (h1' : 0 ≤ ea) (h2' : 0 ≤ eb)
    (hL0 : 1 / 2 ^ 20 ≤ L) (hL1 : L ≤ 1 / 16) :
    fn A ea B eb C ec ≤ 16 * L ∧ |A * B + 0| + fx A ea B eb 0 ≤ 2 ^ (127 : ℤ) ∧
      |A * B * 1 + C| + fx (A * B) (fe A ea B eb 0 0) 1 0 ec ≤ 2 ^ (127 : ℤ) := by
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  have hL : (0 : ℝ) ≤ L := le_trans (by norm_num) hL0
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have m0 : |(0 : ℝ)| ≤ 0 := by rw [abs_zero]
  have m1 : |(1 : ℝ)| ≤ 1 := by rw [abs_one]
  have hfx : fx A ea B eb 0 ≤ 9 * L := by
    have k := fx_mono (ec := 0) (z := 0) hA hB h1 h2 le_rfl h1' h2'
    nlinarith only [k, hL1, hL]
  have hfx0 : 0 ≤ fx A ea B eb 0 := fx_nonneg h1' h2' le_rfl
  have s1 : |A * B + 0| + fx A ea B eb 0 ≤ 16 := by
    rw [add_zero]; linarith only [hP, hfx, hL1]
  have s1' : |A * B + 0| + fx A ea B eb 0 ≤ 2 ^ (127 : ℤ) := s1.trans (by norm_num)
  have hm : fe A ea B eb 0 0 ≤ 10 * L := by
    have k := mul_le_mul_of_nonneg_left (show |A * B + 0| + fx A ea B eb 0 ≤ 6 by
      rw [add_zero]; linarith only [hP, hfx, hL1]) (show (0 : ℝ) ≤ u by positivity)
    unfold fe; rw [hu] at k ⊢; linarith only [k, hη, hfx, hL0]
  have hm0 : 0 ≤ fe A ea B eb 0 0 := fe_nonneg h1' h2' le_rfl
  have hfx' : fx (A * B) (fe A ea B eb 0 0) 1 0 ec = fe A ea B eb 0 0 + ec := by
    unfold fx; rw [abs_one]; ring
  have s2 : |A * B * 1 + C| ≤ 8 := by
    rw [mul_one]; exact (abs_add_le _ _).trans ((add_le_add hP hC).trans (by norm_num))
  refine ⟨?_, s1', ?_⟩
  · have k := mul_le_mul_of_nonneg_left (show |A * B * 1 + C| + (fe A ea B eb 0 0 + ec) ≤ 10 by
      linarith only [s2, hm, h3, hL1]) (show (0 : ℝ) ≤ u by positivity)
    unfold fn
    rw [fe.eq_def (A * B), hfx']
    rw [hu] at k ⊢
    linarith only [k, hη, hm, h3, hL0]
  · rw [hfx']
    exact (show |A * B * 1 + C| + (fe A ea B eb 0 0 + ec) ≤ 32 by
      linarith only [s2, hm, h3, hL1]).trans (by norm_num)

/-! ## The errors -/

section
variable (E2 E3 E4 E5 E6 R W ecP ecM : ℝ)

/-- Of `s·E6 + E4`. -/
noncomputable def shnT1 : ℝ := fn (R * R) (shES R) E6 0 E4 0
/-- Of `qo`. -/
noncomputable def shnQO : ℝ := fn (R * R) (shES R) ((R * R) * E6 + E4) (shnT1 E4 E6 R) E2 0
/-- Of `e35`. -/
noncomputable def shn35 : ℝ := fn (R * R) (shES R) E5 0 E3 0
/-- Of `w·r`. -/
noncomputable def shnP : ℝ := fe W 0 R 0 0 0
/-- Of `w - w·r`. -/
noncomputable def shnD : ℝ := fe (W * R) (shnP R W) (-1) 0 W 0
/-- Of `V`. -/
noncomputable def shnV : ℝ := fe (W - W * R) (shnD R W) 1 0 R 0
/-- Of `X`. -/
noncomputable def shnX : ℝ :=
  fn (((1 - W) * R) * (R * R)) (shEG R W ecM) ((R * R) * E5 + E3) (shn35 E3 E5 R)
    ((1 - W) * R + W) (shnV R W)
/-- Of `T`. -/
noncomputable def shKEn : ℝ :=
  fn ((1 + W) * (R * R)) (shECPS R W ecP) ((R * R) * ((R * R) * E6 + E4) + E2)
    (shnQO E2 E4 E6 R) ((((1 - W) * R) * (R * R)) * ((R * R) * E5 + E3) + ((1 - W) * R + W))
    (shnX E3 E5 R W ecM)

end

private theorem abs_le_of {x : ℝ} {a : ℝ} (h1 : -a ≤ x) (h2 : x ≤ a) : |x| ≤ a := abs_le.2 ⟨h1, h2⟩

/-- **The kernel's rounding error**, on `|r| ≤ 1/2`, `|w| ≤ 1`, coefficients at most `1` in
magnitude and `cP`, `cM` within `2^-20` of `1 + w`, `1 - w`. -/
theorem shTn_spec {e2 e3 e4 e5 e6 r w : Binary32} {E2 E3 E4 E5 E6 ecP ecM : ℝ}
    (f2 : Fin32 e2 ∧ val e2 = E2) (f3 : Fin32 e3 ∧ val e3 = E3) (f4 : Fin32 e4 ∧ val e4 = E4)
    (f5 : Fin32 e5 ∧ val e5 = E5) (f6 : Fin32 e6 ∧ val e6 = E6)
    (b2 : |E2| ≤ 1) (b3 : |E3| ≤ 1) (b4 : |E4| ≤ 1) (b5 : |E5| ≤ 1) (b6 : |E6| ≤ 1)
    (hr : Fin32 r) (hR : |val r| ≤ 1 / 2) (hw : Fin32 w) (hW : |val w| ≤ 1)
    (hcP : Fin32 (one32 + w) ∧ |val (one32 + w) - (1 + val w)| ≤ ecP)
    (hcM : Fin32 (one32 - w) ∧ |val (one32 - w) - (1 - val w)| ≤ ecM)
    (hecP : ecP ≤ 1 / 2 ^ 20) (hecM : ecM ≤ 1 / 2 ^ 20) (hecP0 : 0 ≤ ecP) (hecM0 : 0 ≤ ecM) :
    Fin32 (shTn e2 e3 e4 e5 e6 r w) ∧
      |val (shTn e2 e3 e4 e5 e6 r w) - shTT E2 E3 E4 E5 E6 (val r) (val w)| ≤
        shKEn E2 E3 E4 E5 E6 (val r) (val w) ecP ecM := by
  obtain ⟨f2, v2⟩ := f2; obtain ⟨f3, v3⟩ := f3; obtain ⟨f4, v4⟩ := f4
  obtain ⟨f5, v5⟩ := f5; obtain ⟨f6, v6⟩ := f6
  set R := val r with hRd
  set W := val w with hWd
  have hR' := abs_le.1 hR
  have hW' := abs_le.1 hW
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  -- the magnitudes
  have mR : |R| ≤ 4 := hR.trans (by norm_num)
  have mW : |W| ≤ 4 := hW.trans (by norm_num)
  have m0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have m1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have m2 : |E2| ≤ 4 := b2.trans (by norm_num)
  have m3 : |E3| ≤ 4 := b3.trans (by norm_num)
  have m4 : |E4| ≤ 4 := b4.trans (by norm_num)
  have m5 : |E5| ≤ 4 := b5.trans (by norm_num)
  have m6 : |E6| ≤ 4 := b6.trans (by norm_num)
  have hS0 : 0 ≤ R * R := mul_self_nonneg R
  have hS1 : R * R ≤ 1 / 4 := by nlinarith only [hR'.1, hR'.2]
  have mS : |R * R| ≤ 4 := abs_le_of (by linarith only [hS0]) (by linarith only [hS1])
  have mCP : |1 + W| ≤ 4 := abs_le_of (by linarith only [hW'.1]) (by linarith only [hW'.2])
  have mCM : |1 - W| ≤ 4 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
  have mT1 : |R * R * E6 + E4| ≤ 4 := by
    have : |R * R * E6| ≤ 1 / 4 * 1 := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b6 (abs_nonneg _)
        (by norm_num)
    have := abs_add_le (R * R * E6) E4; linarith only [this, ‹|R * R * E6| ≤ 1 / 4 * 1›, b4]
  have mQO : |R * R * (R * R * E6 + E4) + E2| ≤ 4 := by
    have h1 : |R * R * E6 + E4| ≤ 5 / 4 := by
      have : |R * R * E6| ≤ 1 / 4 * 1 := by
        rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b6 (abs_nonneg _)
          (by norm_num)
      have := abs_add_le (R * R * E6) E4; linarith only [this, ‹|R * R * E6| ≤ 1 / 4 * 1›, b4]
    have : |R * R * (R * R * E6 + E4)| ≤ 1 / 4 * (5 / 4) := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) h1 (abs_nonneg _)
        (by norm_num)
    have := abs_add_le (R * R * (R * R * E6 + E4)) E2
    linarith only [this, ‹|R * R * (R * R * E6 + E4)| ≤ 1 / 4 * (5 / 4)›, b2]
  have mE35 : |R * R * E5 + E3| ≤ 4 := by
    have : |R * R * E5| ≤ 1 / 4 * 1 := by
      rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b5 (abs_nonneg _)
        (by norm_num)
    have := abs_add_le (R * R * E5) E3; linarith only [this, ‹|R * R * E5| ≤ 1 / 4 * 1›, b3]
  have mCMR : |(1 - W) * R| ≤ 4 := by
    rw [abs_mul]
    have : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
    nlinarith only [this, hR, abs_nonneg (1 - W), abs_nonneg R]
  have mG : |(1 - W) * R * (R * R)| ≤ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hS0]
    have : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
    have k := mul_le_mul this hR (abs_nonneg _) (by norm_num)
    nlinarith only [k, hS1, hS0, abs_nonneg (1 - W), abs_nonneg R]
  have mV : |(1 - W) * R + W| ≤ 4 := by
    have k : |(1 - W) * R| ≤ 2 * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])) hR
        (abs_nonneg _) (by norm_num)
    have := abs_add_le ((1 - W) * R) W; linarith only [this, k, hW]
  have mCPS : |(1 + W) * (R * R)| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hS0]
    have : |1 + W| ≤ 2 := abs_le_of (by linarith only [hW'.1]) (by linarith only [hW'.2])
    nlinarith only [this, hS1, hS0, abs_nonneg (1 + W)]
  have mX : |(1 - W) * R * (R * R) * (R * R * E5 + E3) + ((1 - W) * R + W)| ≤ 4 := by
    have k1 : |(1 - W) * R * (R * R)| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hS0]
      have : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
      have k := mul_le_mul this hR (abs_nonneg _) (by norm_num)
      nlinarith only [k, hS1, hS0, abs_nonneg (1 - W), abs_nonneg R]
    have k2 : |R * R * E5 + E3| ≤ 5 / 4 := by
      have : |R * R * E5| ≤ 1 / 4 * 1 := by
        rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg hS0]; exact hS1) b5 (abs_nonneg _)
          (by norm_num)
      have := abs_add_le (R * R * E5) E3; linarith only [this, ‹|R * R * E5| ≤ 1 / 4 * 1›, b3]
    have k3 : |(1 - W) * R * (R * R) * (R * R * E5 + E3)| ≤ 1 / 4 * (5 / 4) := by
      rw [abs_mul]; exact mul_le_mul k1 k2 (abs_nonneg _) (by norm_num)
    have k4 : |(1 - W) * R + W| ≤ 2 := by
      have k : |(1 - W) * R| ≤ 2 * (1 / 2) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])) hR
          (abs_nonneg _) (by norm_num)
      have := abs_add_le ((1 - W) * R) W; linarith only [this, k, hW]
    have := abs_add_le ((1 - W) * R * (R * R) * (R * R * E5 + E3)) ((1 - W) * R + W)
    linarith only [this, k3, k4]
  -- the levels of the errors
  have L1a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 20 := le_rfl
  have L1b : (1 : ℝ) / 2 ^ 20 ≤ 1 / 16 := by norm_num
  have L2a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 16 := by norm_num
  have L2b : (1 : ℝ) / 2 ^ 16 ≤ 1 / 16 := by norm_num
  have L3a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 12 := by norm_num
  have L3b : (1 : ℝ) / 2 ^ 12 ≤ 1 / 16 := by norm_num
  have L4a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 8 := by norm_num
  have L4b : (1 : ℝ) / 2 ^ 8 ≤ 1 / 16 := by norm_num
  have L5a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 4 := by norm_num
  have L5b : (1 : ℝ) / 2 ^ 4 ≤ 1 / 16 := by norm_num
  have z20 : (0 : ℝ) ≤ 1 / 2 ^ 20 := by norm_num
  have z16 : (0 : ℝ) ≤ 1 / 2 ^ 16 := by norm_num
  have z12 : (0 : ℝ) ≤ 1 / 2 ^ 12 := by norm_num
  have q16 : (16 : ℝ) * (1 / 2 ^ 20) = 1 / 2 ^ 16 := by norm_num
  have q12 : (16 : ℝ) * (1 / 2 ^ 16) = 1 / 2 ^ 12 := by norm_num
  have q8 : (16 : ℝ) * (1 / 2 ^ 12) = 1 / 2 ^ 8 := by norm_num
  have q4 : (16 : ℝ) * (1 / 2 ^ 8) = 1 / 2 ^ 4 := by norm_num
  have hecP' : ecP ≤ 1 / 2 ^ 16 := hecP.trans (by norm_num)
  have hecM' : ecM ≤ 1 / 2 ^ 16 := hecM.trans (by norm_num)
  have hecP'' : ecP ≤ 1 / 2 ^ 12 := hecP.trans (by norm_num)
  -- `s`
  obtain ⟨lS, sS⟩ := fe_lvl mR mR m0 z20 z20 z20 h0 h0 L1a L1b
  obtain ⟨fS, eS⟩ := mul_step hr hr (exact_le rfl) (exact_le rfl) sS
  have eS' : |val (r * r) - R * R| ≤ shES R := eS
  have pS : 0 ≤ shES R := fe_nonneg h0 h0 h0
  have lS' : shES R ≤ 1 / 2 ^ 16 := by rw [← q16]; exact lS
  have mSE6 : |R * R * E6| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (show |R * R| ≤ 1 by rw [abs_of_nonneg hS0]; linarith only [hS1]) b6
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  -- `s·E6 + E4`
  obtain ⟨lT1, sT1, sT1'⟩ := fn_lvl mS m6 m4 mSE6 lS' z16 z16 pS h0 L2a L2b
  obtain ⟨fT1, eT1⟩ := madd_step fS f6 f4 eS' (exact_le v6) (exact_le v4) sT1 sT1'
  have pT1 : 0 ≤ shnT1 E4 E6 R := fn_nonneg pS h0 h0
  have lT1' : shnT1 E4 E6 R ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lT1
  -- `qo`
  have mP2 : |R * R * (R * R * E6 + E4)| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (show |R * R| ≤ 1 by rw [abs_of_nonneg hS0]; linarith only [hS1]) mT1
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨lQO, sQO, sQO'⟩ := fn_lvl mS mT1 m2 mP2 (lS'.trans (by norm_num)) lT1' z12 pS pT1 L3a
    L3b
  obtain ⟨fQO, eQO⟩ := madd_step fS fT1 f2 eS' eT1 (exact_le v2) sQO sQO'
  have pQO : 0 ≤ shnQO E2 E4 E6 R := fn_nonneg pS pT1 h0
  have lQO' : shnQO E2 E4 E6 R ≤ 1 / 2 ^ 8 := by rw [← q8]; exact lQO
  -- `e35`
  have mSE5 : |R * R * E5| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (show |R * R| ≤ 1 by rw [abs_of_nonneg hS0]; linarith only [hS1]) b5
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨l35, s35, s35'⟩ := fn_lvl mS m5 m3 mSE5 lS' z16 z16 pS h0 L2a L2b
  obtain ⟨f35, e35⟩ := madd_step fS f5 f3 eS' (exact_le v5) (exact_le v3) s35 s35'
  have p35 : 0 ≤ shn35 E3 E5 R := fn_nonneg pS h0 h0
  have l35' : shn35 E3 E5 R ≤ 1 / 2 ^ 12 := by rw [← q12]; exact l35
  -- `w·r`
  have mWR : |W * R| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hW hR (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨lP, sP⟩ := fe_lvl mW mR m0 z20 z20 z20 h0 h0 L1a L1b
  obtain ⟨fP, eP⟩ := mul_step hw hr (exact_le rfl) (exact_le rfl) sP
  have pP : 0 ≤ shnP R W := fe_nonneg h0 h0 h0
  have lP' : shnP R W ≤ 1 / 2 ^ 16 := by rw [← q16]; exact lP
  -- `w - w·r`
  have mWRa : |W * R| ≤ 4 := mWR.trans (by norm_num)
  have mm1 : |(-1 : ℝ)| ≤ 4 := by norm_num
  obtain ⟨lD, sD⟩ := fe_lvl mWRa mm1 mW lP' z16 z16 pP h0 L2a L2b
  obtain ⟨fD, eD⟩ := sub_step fP hw eP (exact_le rfl) sD
  have pD : 0 ≤ shnD R W := fe_nonneg pP h0 h0
  have lD' : shnD R W ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lD
  -- `V = (w - w·r) + r`
  have mD : |W - W * R| ≤ 4 :=
    (abs_sub _ _).trans ((add_le_add hW mWR).trans (by norm_num))
  obtain ⟨lV, sV⟩ := fe_lvl mD m1 mR lD' z12 z12 pD h0 L3a L3b
  obtain ⟨fV, eV⟩ := add_step fD hr eD (exact_le rfl) sV
  have eV' : |val (w - w * r + r) - ((1 - W) * R + W)| ≤ shnV R W := by
    rw [show (1 - W) * R + W = W - W * R + R by ring]; exact eV
  have pV : 0 ≤ shnV R W := fe_nonneg pD h0 h0
  have lV' : shnV R W ≤ 1 / 2 ^ 8 := by rw [← q8]; exact lV
  -- `cM·r`
  obtain ⟨lCMR, sCMR⟩ := fe_lvl mCM mR m0 hecM' z16 z16 hecM0 h0 L2a L2b
  obtain ⟨fCMR, eCMR⟩ := mul_step hcM.1 hr hcM.2 (exact_le rfl) sCMR
  have pCMR : 0 ≤ shECMR R W ecM := fe_nonneg hecM0 h0 h0
  have lCMR' : shECMR R W ecM ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lCMR
  -- `G`
  obtain ⟨lG, sG⟩ := fe_lvl mCMR mS m0 lCMR' (lS'.trans (by norm_num)) z12 pCMR pS
    L3a L3b
  obtain ⟨fG, eG⟩ := mul_step fCMR fS eCMR eS' sG
  have pG : 0 ≤ shEG R W ecM := fe_nonneg pCMR pS h0
  have lG' : shEG R W ecM ≤ 1 / 2 ^ 8 := by rw [← q8]; exact lG
  -- `X`
  have mGE : |(1 - W) * R * (R * R) * (R * R * E5 + E3)| ≤ 4 := by
    rw [abs_mul]
    have h1 : |(1 - W) * R * (R * R)| ≤ 1 := by
      rw [abs_mul, abs_mul (1 - W), abs_of_nonneg hS0]
      have h2 : |1 - W| ≤ 2 := abs_le_of (by linarith only [hW'.2]) (by linarith only [hW'.1])
      have k := mul_le_mul h2 hR (abs_nonneg _) (by norm_num)
      exact (mul_le_mul k hS1 hS0 (by norm_num)).trans (by norm_num)
    exact (mul_le_mul h1 mE35 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨lX, sX, sX'⟩ := fn_lvl mG mE35 mV mGE lG' (l35'.trans (by norm_num)) lV' pG p35 L4a L4b
  obtain ⟨fX, eX⟩ := madd_step fG f35 fV eG e35 eV' sX sX'
  have pX : 0 ≤ shnX E3 E5 R W ecM := fn_nonneg pG p35 pV
  have lX' : shnX E3 E5 R W ecM ≤ 1 / 2 ^ 4 := by rw [← q4]; exact lX
  -- `cP·s`
  obtain ⟨lCPS, sCPS⟩ := fe_lvl mCP mS m0 hecP' lS' z16 hecP0 pS L2a L2b
  obtain ⟨fCPS, eCPS⟩ := mul_step hcP.1 fS hcP.2 eS' sCPS
  have pCPS : 0 ≤ shECPS R W ecP := fe_nonneg hecP0 pS h0
  have lCPS' : shECPS R W ecP ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lCPS
  -- `T`
  have mCQ : |(1 + W) * (R * R) * ((R * R) * ((R * R) * E6 + E4) + E2)| ≤ 4 := by
    rw [abs_mul]
    have h1 : |(1 + W) * (R * R)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hS0]
      have h2 : |1 + W| ≤ 2 := abs_le_of (by linarith only [hW'.1]) (by linarith only [hW'.2])
      exact (mul_le_mul h2 hS1 hS0 (by norm_num)).trans (by norm_num)
    exact (mul_le_mul h1 mQO (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨-, sT, sT'⟩ := fn_lvl mCPS mQO mX mCQ (lCPS'.trans (by norm_num))
    (lQO'.trans (by norm_num)) lX' pCPS pQO L5a L5b
  obtain ⟨fT, eT⟩ := madd_step fCPS fQO fX eCPS eQO eX sT sT'
  exact ⟨fT, eT⟩

end Mathri.Sinh
