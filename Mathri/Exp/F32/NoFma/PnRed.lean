/-
The fast path of the binary32 `expf_p6` and `expf_p16` without FMA, on `|x| < 87`, all in binary32:

    t  = x·IL2E + 1.5·2^23          -- 1.5·2^23 + n, n = round(RN(x·IL2E)) ∈ [-126, 126]
    n  = t - 1.5·2^23               -- exact
    r  = (x - n·L2H) - n·L2L        -- n·L2H and x - n·L2H exact; within 2^-25 of x - n·log 2
    s  = ofBits((bits(t) + 127 - 0x4b400000) << 23)    -- 2^n (`Mathri.Exp2.e2pScale`)
    p·s                             -- p = K(r) ≈ e^r (the kernel), exact

`L2H = 0x1.62e4p-1` has 15 significant bits, so `n·L2H` is exact for `|n| < 2^9`, and
`x - n·L2H` is a multiple of `2^-25` below `0.35`; `L2H + L2L` is within `2^-44` of `log 2`. The
rounding of `x·IL2E` moves `n` by at most `2^-17` off `x/log 2 ± 1/2`, so `|r| ≤ 0.3466` as with
FMA (`epRedN_spec`). The fast path is within `εk + 2^-24` of `e^x`, relatively (`epFastN_spec`):
the reduction's `2^-25` moves `e^r` by less than `2^-24`.
-/
module

public import Mathri.Exp.F32.PnRed
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F32 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- `L2H = 0x1.62e4p-1`, 15 significant bits. -/
def cL2HN : Binary32 := ExecFloat.Binary.ofNatBits 0x3f317200
/-- `L2L = 0x1.7f7d1cp-20`: `L2H + L2L ≈ log 2`. -/
def cL2LN : Binary32 := ExecFloat.Binary.ofNatBits 0x35bfbe8e

/-- The fast path on `|x| < 87`, on the kernel `K`, without FMA. -/
def epFastN (K : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  let t := x * cIL2E + Mathri.Pi.c15
  let n := t - Mathri.Pi.c15
  K ((x - n * cL2HN) - n * cL2LN) * e2pScale t

private theorem cIL2E_decN : Fin32 cIL2E ∧ val cIL2E = 12102203 / 8388608 := by
  have h := Mathri.F32.of_decodes (w := 0x3fb8aa3b) (q := 12102203 / 8388608) (by decide +kernel)
  push_cast at h; exact h

private theorem cL2HN_dec : Fin32 cL2HN ∧ val cL2HN = 22713 / 32768 := by
  have h := Mathri.F32.of_decodes (w := 0x3f317200) (q := 22713 / 32768) (by decide +kernel)
  push_cast at h; exact h

private theorem cL2LN_dec : Fin32 cL2LN ∧ val cL2LN = 6283079 / 4398046511104 := by
  have h := Mathri.F32.of_decodes (w := 0x35bfbe8e) (q := 6283079 / 4398046511104)
    (by decide +kernel)
  push_cast at h; exact h

/-- The facts on `log 2` the reduction uses. -/
private theorem log2_factsN :
    |1 - 12102203 / 8388608 * Real.log 2| ≤ 1 / 2 ^ 26 ∧
      |22713 / 32768 + 6283079 / 4398046511104 - Real.log 2| ≤ 1 / 2 ^ 44 ∧
      693147 / 1000000 ≤ Real.log 2 ∧ Real.log 2 ≤ 693148 / 1000000 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [h2, h1]
  · rw [abs_le]; constructor <;> linarith only [h2, h1]
  · linarith only [h1]
  · linarith only [h2]

/-! ## The reduction -/

/-- `t` and `n`: `t = 1.5·2^23 + n` with `|x·IL2E - n| ≤ 1/2 + 2^-17` and `|n| ≤ 126`. -/
private theorem epRedN_t {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    ∃ n : ℤ, |n| ≤ 126 ∧ |val x * (12102203 / 8388608) - n| ≤ 1 / 2 + 1 / 2 ^ 17 ∧
      Fin32 (x * cIL2E + Mathri.Pi.c15) ∧ val (x * cIL2E + Mathri.Pi.c15) = 12582912 + n ∧
      Fin32 (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) ∧
      val (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) = n := by
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨hIf, hIv⟩ := cIL2E_decN
  set X := val x with hXd
  have hXI : |X * (12102203 / 8388608)| < 126 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 8388608)]
    calc |X| * (12102203 / 8388608) < 87 * (12102203 / 8388608) :=
          mul_lt_mul_of_pos_right h (by norm_num)
      _ < 126 := by norm_num
  -- `a = RN(x·IL2E)`
  have haf : Fin32 (x * cIL2E) := mul_fin hx hIf (by
    rw [hIv]; exact hXI.le.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hae := mul_err haf
  rw [hIv] at hae
  have hea : |val (x * cIL2E) - X * (12102203 / 8388608)| ≤ 1 / 2 ^ 17 := by
    have h1 : u * |X * (12102203 / 8388608)| ≤ u * 126 := mul_le_mul_of_nonneg_left hXI.le (by positivity)
    have : u * 126 + η ≤ 1 / 2 ^ 17 := by rw [u_eq, η_eq]; norm_num
    linarith only [hae, h1, this]
  set a := val (x * cIL2E) with had
  have hea' := abs_le.1 hea
  have hXI' := abs_lt.1 hXI
  obtain ⟨m, hm, hd, -, -⟩ := Mathri.Pi.round_int (y := a + 12582912) 0 le_rfl
    (by norm_num; linarith only [hXI'.1, hea'.1]) (by norm_num; linarith only [hXI'.2, hea'.2])
  rw [zpow_zero, mul_one, mul_one] at hm
  have htf : Fin32 (x * cIL2E + Mathri.Pi.c15) := add_fin haf c15f (by
    rw [c15v, abs_le]; constructor <;> linarith only [hXI'.1, hXI'.2, hea'.1, hea'.2])
  have htv : val (x * cIL2E + Mathri.Pi.c15) = m := by rw [add_val htf, c15v, ← had, hm]
  set n : ℤ := m - 12582912 with hnd
  have hnr : (n : ℝ) = m - 12582912 := by rw [hnd]; push_cast; ring
  have hd' := abs_le.1 hd
  have hnX : |X * (12102203 / 8388608) - n| ≤ 1 / 2 + 1 / 2 ^ 17 := by
    rw [abs_le, hnr]; constructor <;> linarith only [hd'.1, hd'.2, hea'.1, hea'.2]
  have hnX' := abs_le.1 hnX
  have hn : |n| ≤ 126 := by
    have h1 : (n : ℝ) < 127 := by linarith only [hnX'.1, hXI'.2]
    have h2 : (-127 : ℝ) < n := by linarith only [hnX'.2, hXI'.1]
    have h1' : n < 127 := by exact_mod_cast h1
    have h2' : -127 < n := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hnR : |(n : ℝ)| ≤ 126 := by exact_mod_cast hn
  have hnnf : Fin32 (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) := sub_fin htf c15f (by
    rw [htv, c15v, show (m : ℝ) - 12582912 = n by rw [hnr]]
    exact hnR.trans (by norm_num))
  have hnnv : val (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) = n := by
    have hg := onGrid_of_int n 0 (lt_of_le_of_lt hn (by norm_num)) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hnnf (by rw [htv, c15v, ← hnr]; exact hg), htv, c15v, hnr]
  exact ⟨n, hn, hnX, htf, by rw [htv, hnr]; ring, hnnf, hnnv⟩

/-- **The reduction**: `t = 1.5·2^23 + n` exactly with `|n| ≤ 126`, and `r` within `2^-25` of
`x - n·log 2`, `|r| ≤ 0.3466`; at `n = -126`, `x - n·log 2 ≥ 0.33`. -/
private theorem epRedN_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    ∃ n : ℤ, |n| ≤ 126 ∧
      Fin32 (x * cIL2E + Mathri.Pi.c15) ∧ val (x * cIL2E + Mathri.Pi.c15) = 12582912 + n ∧
      Fin32 ((x - (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2HN) -
        (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2LN) ∧
      |val ((x - (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2HN) -
        (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2LN) - (val x - n * Real.log 2)| ≤
          1 / 2 ^ 25 ∧
      |val ((x - (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2HN) -
        (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2LN)| ≤ 1733 / 5000 ∧
      (n = -126 → 33 / 100 ≤ val x - n * Real.log 2) := by
  obtain ⟨n, hn, hnX, htf, htv, hnnf, hnnv⟩ := epRedN_t hx h
  obtain ⟨hHf, hHv⟩ := cL2HN_dec
  obtain ⟨hLf, hLv⟩ := cL2LN_dec
  obtain ⟨hIL, hLHL, hL1, hL2⟩ := log2_factsN
  set nn := x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15 with hnnd
  set L := Real.log 2 with hLd
  set X := val x with hXd
  have hx' := abs_lt.1 h
  have hnR : |(n : ℝ)| ≤ 126 := by exact_mod_cast hn
  have hn' := abs_le.1 hn
  -- `x - n·log 2`
  have hrt : |X - n * L| ≤ 34659 / 100000 := by
    have e : X - n * L = X * (1 - 12102203 / 8388608 * L) +
        L * (X * (12102203 / 8388608) - n) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by linarith only [hL1] : (0 : ℝ) < L)]
    have h1 : |X| * |1 - 12102203 / 8388608 * L| ≤ 87 * (1 / 2 ^ 26) :=
      mul_le_mul h.le hIL (abs_nonneg _) (by norm_num)
    have h2 : L * |X * (12102203 / 8388608) - n| ≤ 693148 / 1000000 * (1 / 2 + 1 / 2 ^ 17) :=
      mul_le_mul hL2 hnX (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  -- `p1 = n·L2H`, exact
  have hp1g : OnGrid ((n : ℝ) * (22713 / 32768)) := by
    have hg := onGrid_of_int (n * 22713) (-15) (by
      have : |n * 22713| ≤ 126 * 22713 := by rw [abs_mul]; norm_num; omega
      rw [abs_lt]; constructor <;> omega) (by norm_num)
    have e : ((n * 22713 : ℤ) : ℝ) * 2 ^ (-15 : ℤ) = (n : ℝ) * (22713 / 32768) := by
      push_cast; norm_num; ring
    rwa [e] at hg
  have hnH : |(n : ℝ) * (22713 / 32768)| ≤ 88 := by
    rw [abs_mul]
    calc |(n : ℝ)| * |(22713 / 32768 : ℝ)| ≤ 126 * (22713 / 32768) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 22713 / 32768)]
          exact mul_le_mul_of_nonneg_right hnR (by norm_num)
      _ ≤ 88 := by norm_num
  have hp1f : Fin32 (nn * cL2HN) := mul_fin hnnf hHf (by
    rw [hnnv, hHv]; exact hnH.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hp1v : val (nn * cL2HN) = n * (22713 / 32768) := by
    rw [mul_val hp1f, hnnv, hHv, roundAt_of_onGrid hp1g]
  -- `r1 = x - n·L2H`, exact
  have hHn : |(n : ℝ) * (22713 / 32768 - L)| ≤ 1 / 4000 := by
    have hd : |(22713 / 32768 : ℝ) - L| ≤ 1 / 600000 := by
      rw [abs_le]; constructor <;> linarith only [hLHL, (abs_le.1 hLHL).1, (abs_le.1 hLHL).2]
    rw [abs_mul]
    calc |(n : ℝ)| * |22713 / 32768 - L| ≤ 126 * (1 / 600000) :=
          mul_le_mul hnR hd (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 4000 := by norm_num
  have hr1b : |X - n * (22713 / 32768)| ≤ 7 / 20 := by
    have e : X - n * (22713 / 32768) = (X - n * L) - n * (22713 / 32768 - L) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hrt, hHn]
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
      have hn0 : n = 0 := by
        have hx4' := abs_lt.1 hx4
        have hnX' := abs_le.1 hnX
        have h1 : (n : ℝ) < 1 := by linarith only [hnX'.1, hx4'.2]
        have h2 : (-1 : ℝ) < n := by linarith only [hnX'.2, hx4'.1]
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      rw [hn0]; simpa using onGrid_val hx
  have hr1f : Fin32 (x - nn * cL2HN) := sub_fin hx hp1f (by
    rw [hp1v]; exact hr1b.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hr1v : val (x - nn * cL2HN) = X - n * (22713 / 32768) := by
    rw [sub_exact hr1f (by rw [hp1v]; exact hgrid), hp1v]
  -- `p2 = RN(n·L2L)`
  have hnL : |(n : ℝ) * (6283079 / 4398046511104)| ≤ 1 / 5000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6283079 / 4398046511104)]
    calc |(n : ℝ)| * (6283079 / 4398046511104) ≤ 126 * (6283079 / 4398046511104) :=
          mul_le_mul_of_nonneg_right hnR (by norm_num)
      _ ≤ 1 / 5000 := by norm_num
  have hp2f : Fin32 (nn * cL2LN) := mul_fin hnnf hLf (by
    rw [hnnv, hLv]; exact hnL.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hp2e := mul_err hp2f
  rw [hnnv, hLv] at hp2e
  have hp2 : |val (nn * cL2LN) - n * (6283079 / 4398046511104)| ≤ 1 / 2 ^ 36 := by
    have h1 : u * |(n : ℝ) * (6283079 / 4398046511104)| ≤ u * (1 / 5000) :=
      mul_le_mul_of_nonneg_left hnL (by positivity)
    have : u * (1 / 5000) + η ≤ 1 / 2 ^ 36 := by rw [u_eq, η_eq]; norm_num
    linarith only [hp2e, h1, this]
  -- `r = r1 - p2`
  set D := X - n * (22713 / 32768) - n * (6283079 / 4398046511104) with hDd
  have hDt : |D - (X - n * L)| ≤ 126 / 2 ^ 44 := by
    have e : D - (X - n * L) = -(n * (22713 / 32768 + 6283079 / 4398046511104 - L)) := by
      rw [hDd]; ring
    rw [e, abs_neg, abs_mul]
    exact (mul_le_mul hnR hLHL (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hza : |val (x - nn * cL2HN) - val (nn * cL2LN)| ≤ 7 / 20 := by
    rw [hr1v]
    have e : X - n * (22713 / 32768) - val (nn * cL2LN) =
        D - (val (nn * cL2LN) - n * (6283079 / 4398046511104)) := by rw [hDd]; ring
    rw [e]
    have hDa : |D| ≤ 34659 / 100000 + 126 / 2 ^ 44 := by
      have := abs_sub_abs_le_abs_sub D (X - n * L); linarith only [this, hDt, hrt]
    have t1 := abs_sub D (val (nn * cL2LN) - n * (6283079 / 4398046511104))
    have hb : (34659 : ℝ) / 100000 + 126 / 2 ^ 44 + 1 / 2 ^ 36 ≤ 7 / 20 := by norm_num
    linarith only [t1, hDa, hp2, hb]
  have hrf : Fin32 (x - nn * cL2HN - nn * cL2LN) := sub_fin hr1f hp2f
    (hza.trans (by rw [Mathri.F32.two_127]; norm_num))
  have hre : |val (x - nn * cL2HN - nn * cL2LN) - (val (x - nn * cL2HN) - val (nn * cL2LN))| ≤
      u * |val (x - nn * cL2HN) - val (nn * cL2LN)| + η :=
    (ExecFloat.Binary.abs_toReal_sub_sub_le hrf).trans (halfUlp_le _)
  have hrd : |val (x - nn * cL2HN - nn * cL2LN) - (X - n * L)| ≤ 1 / 2 ^ 25 := by
    have h1 : u * |val (x - nn * cL2HN) - val (nn * cL2LN)| ≤ u * (7 / 20) :=
      mul_le_mul_of_nonneg_left hza (by positivity)
    have hb : u * (7 / 20) + η + 1 / 2 ^ 36 + 126 / 2 ^ 44 ≤ 1 / 2 ^ 25 := by
      rw [u_eq, η_eq]; norm_num
    have e : val (x - nn * cL2HN - nn * cL2LN) - (X - n * L) =
        (val (x - nn * cL2HN - nn * cL2LN) - (val (x - nn * cL2HN) - val (nn * cL2LN))) -
          (val (nn * cL2LN) - n * (6283079 / 4398046511104)) + (D - (X - n * L)) := by
      rw [hr1v, hDd]; ring
    rw [e]
    have t1 := abs_add_le
      ((val (x - nn * cL2HN - nn * cL2LN) - (val (x - nn * cL2HN) - val (nn * cL2LN))) -
        (val (nn * cL2LN) - n * (6283079 / 4398046511104))) (D - (X - n * L))
    have t2 := abs_sub (val (x - nn * cL2HN - nn * cL2LN) - (val (x - nn * cL2HN) -
      val (nn * cL2LN))) (val (nn * cL2LN) - n * (6283079 / 4398046511104))
    generalize u * |val (x - nn * cL2HN) - val (nn * cL2LN)| = A at h1 hre
    generalize u = U at h1 hb
    generalize η = H at hre hb
    linarith only [t1, t2, hre, h1, hp2, hDt, hb]
  refine ⟨n, hn, htf, htv, hrf, hrd, ?_, ?_⟩
  · have hab := abs_sub_abs_le_abs_sub (val (x - nn * cL2HN - nn * cL2LN)) (X - n * L)
    have : (34659 : ℝ) / 100000 + 1 / 2 ^ 25 ≤ 1733 / 5000 := by norm_num
    linarith only [hab, hrd, hrt, this]
  · intro hn126
    rw [hn126]; push_cast
    linarith only [hx'.1, hL1]

/-! ## The fast path -/

/-- `e^δ` within `Δ + Δ²` of `1` for `|δ| ≤ Δ ≤ 1`. -/
private theorem exp_near_oneN {δ Δ : ℝ} (h : |δ| ≤ Δ) (h1 : Δ ≤ 1) :
    |Real.exp δ - 1| ≤ Δ + Δ ^ 2 := by
  have hq := Real.abs_exp_sub_one_sub_id_le (h.trans h1)
  have e : Real.exp δ - 1 = (Real.exp δ - 1 - δ) + δ := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have hsq : δ ^ 2 ≤ Δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [hq, hsq, h]

/-- **The fast path without FMA**: within `εk + 2^-24` of `e^x`, relatively, `εk ≤ 2^-8` the
kernel's relative error on `|r| ≤ 0.3466`. -/
theorem epFastN_spec {K : Binary32 → Binary32} {εk : ℝ} (hε0 : 0 ≤ εk) (hε : εk ≤ 1 / 2 ^ 8)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
      Fin32 (K r) ∧ |val (K r) - Real.exp (val r)| ≤ εk * Real.exp (val r))
    {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    Fin32 (epFastN K x) ∧
      |val (epFastN K x) - Real.exp (val x)| ≤ (εk + 1 / 2 ^ 24) * Real.exp (val x) := by
  obtain ⟨n, hn, htf, htv, hrf, hrd, hrb, hn126⟩ := epRedN_spec hx h
  obtain ⟨hsf, hsv⟩ := e2pScale_spec htf htv hn
  set r := (x - (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2HN) -
    (x * cIL2E + Mathri.Pi.c15 - Mathri.Pi.c15) * cL2LN with hr
  set R := val x - n * Real.log 2 with hRd
  obtain ⟨hpf, hp⟩ := hK r hrf hrb
  set p := K r with hpd
  -- `e^r` and `p`
  have hrb' := abs_le.1 hrb
  have hE0 := Real.exp_pos (val r)
  have hElo : 6534 / 10000 ≤ Real.exp (val r) := by
    linarith only [Real.add_one_le_exp (val r), hrb'.1]
  have hEhi : Real.exp (val r) ≤ 154 / 100 := by
    have h1 := Real.add_one_le_exp (-val r)
    have h2 : Real.exp (val r) * Real.exp (-val r) = 1 := by rw [← Real.exp_add]; simp
    nlinarith only [h1, h2, hrb'.2, hE0]
  have hεE : εk * Real.exp (val r) ≤ 2 / 2 ^ 8 := by
    calc εk * Real.exp (val r) ≤ 1 / 2 ^ 8 * 2 := mul_le_mul hε (by linarith only [hEhi]) hE0.le
          (by norm_num)
      _ = 2 / 2 ^ 8 := by ring
  have hp' := abs_le.1 hp
  have hplo : 1 / 2 ≤ val p := by linarith only [hp'.1, hεE, hElo]
  have hphi : val p < 2 := by linarith only [hp'.2, hεE, hEhi]
  have hp1 : n = -126 → 1 ≤ val p := by
    intro h1
    have h33 := hn126 h1
    have hd := abs_le.1 hrd
    have h33' : 33 / 100 - 1 / 2 ^ 25 ≤ val r := by linarith only [hd.1, h33]
    have := Real.add_one_le_exp (val r)
    linarith only [hp'.1, hεE, this, h33']
  -- `p·2^n`, exact and finite
  have hgrid := mul_pow2_onGrid hpf hplo hphi hn hp1
  have hn' := abs_le.1 hn
  have h2k : (2 : ℝ) ^ n ≤ 2 ^ (126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hn'.2
  have h2k0 : (0 : ℝ) < 2 ^ n := by positivity
  have hmf : Fin32 (p * e2pScale (x * cIL2E + Mathri.Pi.c15)) := mul_fin hpf hsf (by
    rw [hsv, abs_mul, abs_of_pos (by linarith only [hplo] : (0 : ℝ) < val p), abs_of_pos h2k0]
    calc val p * 2 ^ n ≤ 2 * 2 ^ (126 : ℤ) := mul_le_mul hphi.le h2k h2k0.le (by norm_num)
      _ = 2 ^ (127 : ℤ) := by norm_num)
  have hmv : val (p * e2pScale (x * cIL2E + Mathri.Pi.c15)) = val p * 2 ^ n := by
    rw [mul_val hmf, hsv, roundAt_of_onGrid hgrid]
  have hfast : epFastN K x = p * e2pScale (x * cIL2E + Mathri.Pi.c15) := rfl
  rw [hfast]
  refine ⟨hmf, ?_⟩
  -- `p` against `e^R`
  have hER := Real.exp_pos R
  have hδ : |Real.exp (val r - R) - 1| ≤ 1 / 2 ^ 25 + (1 / 2 ^ 25) ^ 2 :=
    exp_near_oneN hrd (by norm_num)
  have hrR : Real.exp (val r) = Real.exp R * Real.exp (val r - R) := by
    rw [← Real.exp_add]; ring_nf
  have hpR : |val p - Real.exp R| ≤ (εk + 1 / 2 ^ 24) * Real.exp R := by
    set D := Real.exp (val r - R) - 1 with hD
    have hrR' : Real.exp (val r) = Real.exp R + Real.exp R * D := by rw [hrR, hD]; ring
    rw [hrR'] at hp
    have e : val p - Real.exp R = (val p - (Real.exp R + Real.exp R * D)) + Real.exp R * D := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hER]
    have hD1 : |D| ≤ 1 / 2 ^ 25 + (1 / 2 ^ 25) ^ 2 := hδ
    have hD2 : D ≤ |D| := le_abs_self D
    have h1 : εk * (Real.exp R + Real.exp R * D) ≤
        εk * Real.exp R + 1 / 2 ^ 8 * (Real.exp R * |D|) := by
      have : εk * (Real.exp R * D) ≤ εk * (Real.exp R * |D|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2 hER.le) hε0
      have h' : εk * (Real.exp R * |D|) ≤ 1 / 2 ^ 8 * (Real.exp R * |D|) :=
        mul_le_mul_of_nonneg_right hε (by positivity)
      linarith only [this, h']
    have h2 : Real.exp R * |D| ≤ Real.exp R * (1 / 2 ^ 25 + (1 / 2 ^ 25) ^ 2) :=
      mul_le_mul_of_nonneg_left hD1 hER.le
    have h3 : (1 + 1 / 2 ^ 8) * (1 / 2 ^ 25 + (1 / 2 ^ 25) ^ 2 : ℝ) ≤ 1 / 2 ^ 24 := by
      norm_num
    have h4 : (1 + 1 / 2 ^ 8) * (Real.exp R * |D|) ≤ 1 / 2 ^ 24 * Real.exp R := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 8)
      have h5 := mul_le_mul_of_nonneg_right h3 hER.le
      linarith only [this, h5]
    nlinarith only [hp, h1, h4]
  -- `e^x = 2^n·e^R`
  have hx2 : Real.exp (val x) = 2 ^ n * Real.exp R := by
    rw [← Mathri.Real.two_rpow_int, Mathri.Real.two_rpow_eq, ← Real.exp_add, hRd]; ring_nf
  rw [hmv, hx2, show val p * 2 ^ n - 2 ^ n * Real.exp R = 2 ^ n * (val p - Real.exp R) by ring,
    abs_mul, abs_of_pos h2k0]
  calc (2 : ℝ) ^ n * |val p - Real.exp R| ≤ 2 ^ n * ((εk + 1 / 2 ^ 24) * Real.exp R) :=
        mul_le_mul_of_nonneg_left hpR h2k0.le
    _ = (εk + 1 / 2 ^ 24) * (2 ^ n * Real.exp R) := by ring

end Mathri.Exp
