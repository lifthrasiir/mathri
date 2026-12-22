module

public import Mathri.Sinh.F32.P2.Red
public import Mathri.F32.EFT
import Mathri.F32.IntWord
import Mathri.F32.Decode
import Mathri.Real.Exp2

@[expose] public section

/-!
The reduction of `mathri_coshf_p2` without FMA: `t = a·IL2E + 1.5·2^23` as a product and a sum,
`r = (a - n·LN2H) - n·LN2L` with `LN2H` short enough that `a - n·LN2H` is exact.
-/

namespace Mathri.Sinh

open Mathri.F32 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `0x1.62e4p-1`, the head of `log 2`, `15` bits. -/
def cHn : Binary32 := ExecFloat.Binary.ofNatBits 0x3f317200

/-- `0x1.7f7d1cp-20`, its tail. -/
def cLn : Binary32 := ExecFloat.Binary.ofNatBits 0x35bfbe8e

/-- `r = (x - n·LN2H) - n·LN2L` with `n = t - 1.5·2^23`. -/
def shRn (x t : Binary32) : Binary32 :=
  x - (t - Mathri.Pi.c15) * cHn - (t - Mathri.Pi.c15) * cLn

theorem cHn_dec : Fin32 cHn ∧ val cHn = 22713 / 32768 := by
  have h := Mathri.F32.of_decodes (w := 0x3f317200) (q := 22713 / 32768) (by decide +kernel)
  push_cast at h; exact h

theorem cLn_dec : Fin32 cLn ∧ val cLn = 6283079 / 4398046511104 := by
  have h := Mathri.F32.of_decodes (w := 0x35bfbe8e) (q := 6283079 / 4398046511104)
    (by decide +kernel)
  push_cast at h; exact h

/-- The split of `log 2`. -/
theorem ln2_split_nf :
    |22713 / 32768 + 6283079 / 4398046511104 - Real.log 2| ≤ 1 / 2 ^ 43 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h2, h1]

/-- **The reduction**: `t = 1.5·2^23 + n` from `y = RN(x·IL2E)`, `0 ≤ n ≤ 126`, and `r` within
`2^-26 + 2^-35` of `x - n·log 2`, `|r| ≤ 0.3466`. -/
theorem shRedN {x y t : Binary32} (hx : Fin32 x) (hx0 : 0 ≤ val x) (h : val x < 87)
    (_hy : Fin32 y) (hyv : val y = Model.roundAt fmt (val x * (12102203 / 8388608)))
    (ht : Fin32 t) (htv : val t = Model.roundAt fmt (val y + 12582912)) :
    ∃ n : ℤ, 0 ≤ n ∧ n ≤ 126 ∧ val t = 12582912 + n ∧
      Fin32 (shRn x t) ∧ |val (shRn x t) - (val x - n * Real.log 2)| ≤ 1 / 2 ^ 26 + 1 / 2 ^ 35 ∧
      |val (shRn x t)| ≤ 1733 / 5000 := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hHf, hHv⟩ := cHn_dec
  obtain ⟨hCf, hCv⟩ := cLn_dec
  obtain ⟨hIL, -, hL1, hL2⟩ := log2_facts'
  have hLs := ln2_split_nf
  set L := Real.log 2 with hLd
  set X := val x with hXd
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  -- `y`
  have hXI0 : 0 ≤ X * (12102203 / 8388608) := by positivity
  have hXI : X * (12102203 / 8388608) ≤ 87 * (12102203 / 8388608) :=
    mul_le_mul_of_nonneg_right h.le (by norm_num)
  have hye : |val y - X * (12102203 / 8388608)| ≤ 1 / 2 ^ 17 := by
    rw [hyv]
    refine (round_err _).trans ?_
    rw [abs_of_nonneg hXI0, hu]
    have : (1 : ℝ) / 2 ^ 24 * (87 * (12102203 / 8388608)) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 17 := by
      norm_num
    have := mul_le_mul_of_nonneg_left hXI (show (0 : ℝ) ≤ 1 / 2 ^ 24 by norm_num)
    linarith only [this, hη, ‹_ + _ ≤ (1 : ℝ) / 2 ^ 17›]
  have hye' := abs_le.1 hye
  have hXI126 : X * (12102203 / 8388608) ≤ 126 - 1 / 4 := hXI.trans (by norm_num)
  obtain ⟨m, hm, hd, -, -⟩ := Mathri.Pi.round_int (y := val y + 12582912) 0
    le_rfl (by norm_num; linarith only [hye'.1, hXI0]) (by norm_num; linarith only [hye'.2, hXI126])
  rw [zpow_zero, mul_one, mul_one] at hm
  have htv' : val t = m := by rw [htv, hm]
  set n : ℤ := m - 12582912 with hnd
  have hnr : (n : ℝ) = m - 12582912 := by rw [hnd]; push_cast; ring
  have hd' := abs_le.1 hd
  have hny : |val y - n| ≤ 1 / 2 := by
    rw [abs_le, hnr]; constructor <;> linarith only [hd'.1, hd'.2]
  have hny' := abs_le.1 hny
  have hn0 : 0 ≤ n := by
    have : (-1 : ℝ) < n := by linarith only [hny'.2, hye'.1, hXI0]
    have : (-1 : ℤ) < n := by exact_mod_cast this
    omega
  have hn126 : n ≤ 126 := by
    have : (n : ℝ) < 127 := by linarith only [hny'.1, hye'.2, hXI126]
    have : n < 127 := by exact_mod_cast this
    omega
  have hn0R : (0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnR : (n : ℝ) ≤ 126 := by exact_mod_cast hn126
  have hnX : |X * (12102203 / 8388608) - n| ≤ 1 / 2 + 1 / 2 ^ 17 := by
    rw [abs_le]; constructor <;> linarith only [hny'.1, hny'.2, hye'.1, hye'.2]
  have hnX' := abs_le.1 hnX
  -- `t - 1.5·2^23 = n`
  set nn := t - Mathri.Pi.c15 with hnnd
  have hnab : |(n : ℝ)| ≤ 126 := by rw [abs_of_nonneg hn0R]; exact hnR
  have hnnf : Fin32 nn := sub_fin ht c15f (by
    rw [htv', c15v, show (m : ℝ) - 12582912 = n by rw [hnr]]
    exact hnab.trans (by norm_num))
  have hnnv : val nn = n := by
    have hg := onGrid_of_int n 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [hnnd, sub_exact hnnf (by rw [htv', c15v, ← hnr]; exact hg), htv', c15v, hnr]
  -- `n·LN2H`, exact
  set np := nn * cHn with hnpd
  have hnpg : OnGrid (val nn * val cHn) := by
    have e : val nn * val cHn = ((n * 22713 : ℤ) : ℝ) * 2 ^ (-15 : ℤ) := by
      rw [hnnv, hHv]; push_cast; norm_num; ring
    rw [e]
    exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)
  have hnpb : |val nn * val cHn| ≤ 88 := by
    rw [hnnv, hHv, abs_mul, abs_of_nonneg hn0R, abs_of_pos (by norm_num : (0 : ℝ) < 22713 / 32768)]
    exact (mul_le_mul_of_nonneg_right hnR (by norm_num)).trans (by norm_num)
  have hnpf : Fin32 np := mul_fin hnnf hHf (hnpb.trans (by norm_num))
  have hnpv : val np = n * (22713 / 32768) := by
    rw [hnpd, mul_val hnpf, roundAt_of_onGrid hnpg, hnnv, hHv]
  -- `x - n·log 2`
  have hrt : |X - n * L| ≤ 34659 / 100000 := by
    have e : X - n * L = X * (1 - 12102203 / 8388608 * L) +
        L * (X * (12102203 / 8388608) - n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L), abs_of_nonneg hx0]
    have h1 : X * |1 - 12102203 / 8388608 * L| ≤ 87 * (1 / 2 ^ 26) :=
      mul_le_mul h.le hIL (abs_nonneg _) (by norm_num)
    have h2 : L * |X * (12102203 / 8388608) - n| ≤
        693148 / 1000000 * (1 / 2 + 1 / 2 ^ 17) :=
      mul_le_mul hL2 hnX (abs_nonneg _) (by norm_num)
    have : (87 : ℝ) * (1 / 2 ^ 26) + 693148 / 1000000 * (1 / 2 + 1 / 2 ^ 17) ≤
        34659 / 100000 := by norm_num
    linarith only [h1, h2, this]
  -- `r1 = x - n·LN2H`, exact
  have hHn : |(n : ℝ) * (22713 / 32768 - L)| ≤ 1 / 2 ^ 12 := by
    have hLH : |22713 / 32768 - L| ≤ 1 / 2 ^ 19 := by
      have hc : |(6283079 / 4398046511104 : ℝ)| ≤ 1 / 2 ^ 19 - 1 / 2 ^ 43 := by
        norm_num [abs_le]
      have e : (22713 / 32768 - L : ℝ) =
          (22713 / 32768 + 6283079 / 4398046511104 - L) - 6283079 / 4398046511104 := by ring
      rw [e]; refine (abs_sub _ _).trans ?_
      linarith only [hLs, hc]
    rw [abs_mul, abs_of_nonneg hn0R]
    calc (n : ℝ) * |22713 / 32768 - L| ≤ 126 * (1 / 2 ^ 19) :=
          mul_le_mul hnR hLH (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 12 := by norm_num
  have hr1b : |X - n * (22713 / 32768)| ≤ 7 / 20 := by
    have e : X - n * (22713 / 32768) = (X - n * L) - n * (22713 / 32768 - L) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    have : (34659 : ℝ) / 100000 + 1 / 2 ^ 12 ≤ 7 / 20 := by norm_num
    linarith only [hrt, hHn, this]
  have hgrid : OnGrid (X - n * (22713 / 32768)) := by
    by_cases hx4 : 1 / 4 ≤ |X|
    · obtain ⟨k, hk⟩ := exists_int_of_le (onGrid_val hx) (-2) (by norm_num; exact hx4)
      have e : X - n * (22713 / 32768) = ((k - n * 23258112 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
        rw [hXd, hk]; push_cast; norm_num; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by norm_num)
      have hb := hr1b
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-25 : ℤ))] at hb
      have : |((k - n * 23258112 : ℤ) : ℝ)| < 2 ^ 24 := by
        have e2 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
        rw [e2] at hb
        generalize |((k - n * 23258112 : ℤ) : ℝ)| = z at hb ⊢
        have h7 := mul_le_mul_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2 ^ 25)
        rw [mul_assoc, show (1 / 2 ^ 25 * 2 ^ 25 : ℝ) = 1 by norm_num] at h7
        linarith only [h7]
      exact_mod_cast this
    · push Not at hx4
      have hn0' : n = 0 := by
        have hx4' := abs_lt.1 hx4
        have h1 : (n : ℝ) < 1 := by
          have : X * (12102203 / 8388608) ≤ 1 / 4 * (12102203 / 8388608) :=
            mul_le_mul_of_nonneg_right hx4'.2.le (by norm_num)
          linarith only [hnX'.1, this]
        have h1' : n < 1 := by exact_mod_cast h1
        omega
      rw [hn0']; simpa using onGrid_val hx
  set r1 := x - np with hr1d
  have hr1e : val x - val np = X - n * (22713 / 32768) := by rw [hnpv, hXd]
  have hr1f : Fin32 r1 := sub_fin hx hnpf (by rw [hr1e]; exact hr1b.trans (by norm_num))
  have hr1v : val r1 = X - n * (22713 / 32768) := by
    rw [hr1d, sub_exact hr1f (by rw [hr1e]; exact hgrid), hr1e]
  -- `n·LN2L`
  set nl := nn * cLn with hnld
  have hnlb : |val nn * val cLn| ≤ 1 / 2 ^ 12 := by
    rw [hnnv, hCv, abs_mul, abs_of_nonneg hn0R,
      abs_of_pos (by norm_num : (0 : ℝ) < 6283079 / 4398046511104)]
    exact (mul_le_mul_of_nonneg_right hnR (by norm_num)).trans (by norm_num)
  have hnlf : Fin32 nl := mul_fin hnnf hCf (hnlb.trans (by norm_num))
  have hnle : |val nl - n * (6283079 / 4398046511104)| ≤ 1 / 2 ^ 36 + 1 / 2 ^ 100 := by
    rw [hnld, mul_val hnlf]
    have h1 := round_err (val nn * val cLn)
    have h2 := mul_le_mul_of_nonneg_left hnlb (show (0 : ℝ) ≤ u by positivity)
    have h3 : u * (1 / 2 ^ 12) = 1 / 2 ^ 36 := by rw [hu]; norm_num
    rw [hnnv, hCv] at h1 h2 ⊢
    linarith only [h1, h2, h3, hη]
  -- `r`
  set z := val r1 - val nl with hzd
  have hz : |z - (X - n * L)| ≤ 1 / 2 ^ 35 := by
    have e : z - (X - n * L) = -(val nl - n * (6283079 / 4398046511104)) -
        n * (22713 / 32768 + 6283079 / 4398046511104 - L) := by
      rw [hzd, hr1v]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hn0R]
    have h1 : (n : ℝ) * |22713 / 32768 + 6283079 / 4398046511104 - L| ≤ 126 * (1 / 2 ^ 43) :=
      mul_le_mul hnR hLs (abs_nonneg _) (by norm_num)
    have : (1 : ℝ) / 2 ^ 36 + 1 / 2 ^ 100 + 126 * (1 / 2 ^ 43) ≤ 1 / 2 ^ 35 := by norm_num
    linarith only [hnle, h1, this]
  have hzb : |z| ≤ 34659 / 100000 + 1 / 2 ^ 35 := by
    have := abs_sub_abs_le_abs_sub z (X - n * L); linarith only [this, hz, hrt]
  have hrf : Fin32 (r1 - nl) := sub_fin hr1f hnlf (hzb.trans (by norm_num))
  have hR : shRn x t = r1 - nl := rfl
  have herr : |val (r1 - nl) - z| ≤ 1 / 2 ^ 26 := by
    rw [sub_val hrf]
    have h2 : |z| < 2 ^ (-1 : ℤ) := hzb.trans_lt (by norm_num)
    have h3 := Mathri.Exp2.halfUlp_lt_pow (by norm_num) h2
    have e : u / 2 * (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 ^ 26 := by rw [u_eq]; norm_num
    rw [e] at h3
    exact (Model.abs_roundAt_sub_le fmt z).trans h3
  rw [hR]
  refine ⟨n, hn0, hn126, by rw [htv', hnr]; ring, hrf, ?_, ?_⟩
  · have e : val (r1 - nl) - (X - n * L) = (val (r1 - nl) - z) + (z - (X - n * L)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add herr hz)
  · have hab := abs_sub_abs_le_abs_sub (val (r1 - nl)) z
    have : (34659 / 100000 + 1 / 2 ^ 35 + 1 / 2 ^ 26 : ℝ) ≤ 1733 / 5000 := by norm_num
    linarith only [herr, hzb, this, hab]

end Mathri.Sinh
