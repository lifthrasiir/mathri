/-
The tiny path of the binary64 `exp10m1`, `0 < |x| ≤ 2^-8`, in round-to-nearest: faithful
(`tinyE_spec`), from the real bounds of `Mathri.Exp10m1.F64.TinyErr`.
-/
module

public import Mathri.Exp10m1.F64.TinyErr
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.Real
import Mathri.F64.Mode
import Mathri.F64.Split
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.Exp2m1.F64.Tiny

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (hi hi_spec)

set_option exponentiation.threshold 2000

/-- A nonzero finite binary64 is at least `2^-1074` in magnitude. -/
theorem abs_ge_min64 {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) : 1 / 2 ^ 1074 ≤ |val x| := by
  obtain ⟨mm, e, hXm, -, he⟩ := onGrid_val hx
  have hm0 : mm ≠ 0 := by rintro rfl; simp [hXm] at h0
  have h1 : (1 : ℝ) ≤ |(mm : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [hXm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  have : (1 : ℝ) / 2 ^ 1074 = 2 ^ (-1074 : ℤ) := by norm_num
  rw [this]
  have h3 : 1 * (2 : ℝ) ^ (-1074 : ℤ) ≤ |(mm : ℝ)| * 2 ^ e :=
    mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  linarith only [h3]

/-- A grid point times `2^200` is a grid point. -/
private theorem onGrid_mul200 {v : ℝ} (h : OnGrid v) : OnGrid (v * 2 ^ 200) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  refine ⟨m, e + 200, ?_, hm, by omega⟩
  rw [zpow_add₀ (by norm_num)]; norm_num; ring

private theorem v2p200 : Fin64 (f64w w2p200) ∧ val (f64w w2p200) = 2 ^ 200 := by
  have := of_decodes (q := 2 ^ 200) (w := w2p200) (by decide +kernel)
  simpa using this

private theorem v2m200 : Fin64 (f64w w2m200) ∧ val (f64w w2m200) = 2 ^ (-200 : ℤ) := by
  have := of_decodes (q := 1 / 2 ^ 200) (w := w2m200) (by decide +kernel)
  rw [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num]; simpa using this

private theorem vOne : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := wOne64_spec

/-- `2u = 2^-52`, `2η = 2^-1074`. -/
private theorem e2u : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
private theorem e2η : 2 * η = 1 / 2 ^ 1074 := by unfold η; norm_num

set_option maxHeartbeats 1000000 in
/-- **The tiny path before its last product**: `RN(Z)` for a `Z` within `2^-55·|F·s|` of `F·s`,
`F = 10^x - 1`, `s = 2^200` (`big`) or `1`. -/
theorem tinyZ_spec {W : T64Words} {nC1H : ℕ} {cS : List ℚ} (hI : T64Inst W nC1H cS)
    {x : Binary64} (hx : Fin64 x) (hx0 : val x ≠ 0) (h8 : |val x| ≤ 1 / 256) (big : Bool)
    (hb1 : big = true → |val x| ≤ 1 / 2 ^ 60) (hb0 : big = false → 1 / 2 ^ 60 ≤ |val x|) :
    ∃ Z : ℝ, Fin64 (tinyZ RN W big x) ∧ val (tinyZ RN W big x) = Model.roundAt fmt Z ∧
      |Z| ≤ 2 ^ 153 ∧ |Z - e10m1 (val x) * (if big then 2 ^ 200 else 1)| ≤
        |e10m1 (val x) * (if big then 2 ^ 200 else 1)| / 2 ^ 55 := by
  set X := val x with hXd
  set σ : ℝ := if big then 2 ^ 200 else 1 with hσd
  have hσ0 : 0 < σ := by rw [hσd]; split_ifs <;> positivity
  -- xs = x·σ, exactly
  have hsc : Fin64 (tScale big) ∧ val (tScale big) = σ := by
    cases big
    · simpa [tScale, hσd] using vOne
    · simpa [tScale, hσd] using v2p200
  have hX1074 := abs_ge_min64 hx hx0
  obtain ⟨fxs, vxs⟩ : Fin64 (mul64M RN x (tScale big)) ∧
      val (mul64M RN x (tScale big)) = X * σ := by
    refine mulM_exact RN hx hsc.1 ?_ ?_ |>.imp_right (fun h => by rw [h, hsc.2])
    · rw [hsc.2, abs_mul, abs_of_pos hσ0]
      cases big
      · simp only [hσd, Bool.false_eq_true, ite_false, mul_one]
        exact h8.trans (by norm_num)
      · simp only [hσd, ite_true]
        have := mul_le_mul_of_nonneg_right (hb1 rfl) (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
        exact this.trans (by norm_num)
    · rw [hsc.2]
      cases big
      · simpa [hσd] using onGrid_val hx
      · simpa [hσd] using onGrid_mul200 (onGrid_val hx)
  set xs := mul64M RN x (tScale big) with hxsd
  set d := X * σ with hdd
  have hD : |d| = |X| * σ := by rw [hdd, abs_mul, abs_of_pos hσ0]
  have hD900 : 1 / 2 ^ 900 ≤ |d| := by
    rw [hD]
    cases big
    · simp only [hσd, Bool.false_eq_true, ite_false, mul_one]
      exact le_trans (by norm_num) (hb0 rfl)
    · simp only [hσd, ite_true]
      have := mul_le_mul_of_nonneg_right hX1074 (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
      exact le_trans (by norm_num) this
  have hD140 : |d| ≤ 2 ^ 140 := by
    rw [hD]
    cases big
    · simp only [hσd, Bool.false_eq_true, ite_false, mul_one]
      exact h8.trans (by norm_num)
    · simp only [hσd, ite_true]
      have := mul_le_mul_of_nonneg_right (hb1 rfl) (show (0 : ℝ) ≤ 2 ^ 200 by positivity)
      exact this.trans (by norm_num)
  -- xh = hi(xs, 28)
  have hdn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val xs| := by
    rw [vxs]; exact le_trans (by norm_num) hD900
  obtain ⟨fh, ⟨M, e, vM, hM, he⟩, gl, hl, hh⟩ := hi_spec fxs (.inr hdn) 28 ⟨by norm_num, by norm_num⟩
  rw [vxs] at gl hl hh
  rw [show ((28 : ℕ) : ℤ) - 52 = -24 by norm_num] at hl
  have hl' : |d - val (hi xs 28)| ≤ |d| / 2 ^ 24 := by
    rw [show |d| / 2 ^ 24 = 2 ^ (-24 : ℤ) * |d| by norm_num; ring]; exact hl
  -- C1H
  obtain ⟨fH, vH⟩ := of_decodes hI.decC1H
  have hn : (nC1H : ℝ) < 2 ^ 28 := by exact_mod_cast hI.nC1H_lt
  have hc : |val (f64w W.wC1H)| ≤ 4 := by
    rw [vH]; push_cast
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith only [hn]
  -- a = xh·C1H, exactly
  have hgP : OnGrid (val (hi xs 28) * val (f64w W.wC1H)) := by
    rw [vM, vH]; push_cast
    have hMn : |M * (nC1H : ℤ)| < 2 ^ 53 := by
      rw [abs_mul, Int.abs_natCast]
      have : (nC1H : ℤ) < 2 ^ 28 := by exact_mod_cast hI.nC1H_lt
      have hM' : |M| < 2 ^ 25 := by simpa using hM
      nlinarith [abs_nonneg M]
    refine ⟨M * nC1H, e - 26, ?_, hMn, by push_cast at he; omega⟩
    rw [zpow_sub₀ (by norm_num)]; push_cast; ring
  have hxh140 : |val (hi xs 28)| ≤ 2 ^ 140 := hh.trans hD140
  have hP1023 : |val (hi xs 28) * val (f64w W.wC1H)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul hxh140 hc (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fa, va⟩ := mulM_exact RN fh fH hP1023 hgP
  -- xl = xs - xh, exactly
  obtain ⟨fl, vl⟩ := subM_exact RN fxs fh (by
    rw [vxs]; exact (hl'.trans (div_le_self (abs_nonneg _) (by norm_num))).trans
      (hD140.trans (by norm_num))) (by rw [vxs]; exact gl)
  rw [vxs] at vl
  -- a1 = RN(xl·C1H)
  have hxl140 : |val (sub64M RN xs (hi xs 28))| ≤ 2 ^ 140 := by
    rw [vl]; exact (hl'.trans (div_le_self (abs_nonneg _) (by norm_num))).trans hD140
  obtain ⟨fa1, ea1⟩ := mulM_err RN fl fH (by
    rw [abs_mul]; exact (mul_le_mul hxl140 hc (abs_nonneg _) (by positivity)).trans (by norm_num))
  rw [e2u, e2η, vl] at ea1
  -- S = hornerM x
  have hR : |val x| ≤ ((1 / 256 : ℚ) : ℝ) := by push_cast; exact h8
  obtain ⟨fS, eS⟩ := hornerM_err RN (R := 1 / 256) (by norm_num) (by norm_num) hx hR hI.dec hI.bnd hI.ne
  have hE : ((hornerE (1 / 256) cS : ℚ) : ℝ) ≤ 1 / 2 ^ 56 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.hE; push_cast at this ⊢; exact this
  have hB : |hornerR X cS| ≤ 1 / 64 := by
    have h1 := hornerR_le (R := 1 / 256) (by norm_num) (by push_cast; exact h8) cS
    have := (Rat.cast_le (K := ℝ)).2 hI.hB; push_cast at this h1 ⊢; linarith only [this, h1]
  have hSR : |val (hornerM RN x W.S) - hornerR X cS| ≤ 1 / 2 ^ 56 := eS.trans hE
  have hSb : |val (hornerM RN x W.S)| ≤ 1 / 32 := by
    have := abs_sub_abs_le_abs_sub (val (hornerM RN x W.S)) (hornerR X cS)
    linarith only [this, hSR, hB]
  -- m1 = RN(xs·S)
  obtain ⟨fm1, em1⟩ := mulM_err RN fxs fS (by
    rw [abs_mul, vxs]; exact (mul_le_mul hD140 hSb (abs_nonneg _) (by positivity)).trans (by norm_num))
  rw [e2u, e2η, vxs] at em1
  -- t = RN(a1 + m1)
  have ha1b : |val (mul64M RN (sub64M RN xs (hi xs 28)) (f64w W.wC1H))| ≤ 2 ^ 150 := by
    have k : |(d - val (hi xs 28)) * val (f64w W.wC1H)| ≤ 2 ^ 140 * 4 := by
      rw [abs_mul, ← vl]; exact mul_le_mul hxl140 hc (abs_nonneg _) (by positivity)
    have := abs_sub_abs_le_abs_sub (val (mul64M RN (sub64M RN xs (hi xs 28)) (f64w W.wC1H)))
      ((d - val (hi xs 28)) * val (f64w W.wC1H))
    have k2 : 1 / 2 ^ 52 * |(d - val (hi xs 28)) * val (f64w W.wC1H)| ≤ 1 / 2 ^ 52 * (2 ^ 140 * 4) :=
      mul_le_mul_of_nonneg_left k (by norm_num)
    have k3 : (2 : ℝ) ^ 140 * 4 + 1 / 2 ^ 52 * (2 ^ 140 * 4) + 1 / 2 ^ 1074 ≤ 2 ^ 150 := by norm_num
    linarith only [this, ea1, k, k2, k3]
  have hm1b : |val (mul64M RN xs (hornerM RN x W.S))| ≤ 2 ^ 150 := by
    have k : |d * val (hornerM RN x W.S)| ≤ 2 ^ 140 * (1 / 32) := by
      rw [abs_mul]; exact mul_le_mul hD140 hSb (abs_nonneg _) (by positivity)
    have := abs_sub_abs_le_abs_sub (val (mul64M RN xs (hornerM RN x W.S)))
      (d * val (hornerM RN x W.S))
    have k2 : 1 / 2 ^ 52 * |d * val (hornerM RN x W.S)| ≤ 1 / 2 ^ 52 * (2 ^ 140 * (1 / 32)) :=
      mul_le_mul_of_nonneg_left k (by norm_num)
    have k3 : (2 : ℝ) ^ 140 * (1 / 32) + 1 / 2 ^ 52 * (2 ^ 140 * (1 / 32)) + 1 / 2 ^ 1074 ≤
      2 ^ 150 := by norm_num
    linarith only [this, em1, k, k2, k3]
  obtain ⟨ft, et⟩ := addM_err RN fa1 fm1 ((abs_add_le _ _).trans (by
    have : (2 : ℝ) ^ 150 + 2 ^ 150 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [ha1b, hm1b, this]))
  rw [e2u, e2η] at et
  -- z' = RN(a + t)
  set a1 := mul64M RN (sub64M RN xs (hi xs 28)) (f64w W.wC1H)
  set m1 := mul64M RN xs (hornerM RN x W.S)
  set t := add64M RN a1 m1
  have htb : |val t| ≤ 2 ^ 152 := by
    have k : |val a1 + val m1| ≤ 2 ^ 151 := (abs_add_le _ _).trans (by
      have : (2 : ℝ) ^ 150 + 2 ^ 150 = 2 ^ 151 := by norm_num
      linarith only [ha1b, hm1b, this])
    have := abs_sub_abs_le_abs_sub (val t) (val a1 + val m1)
    have k2 : 1 / 2 ^ 52 * |val a1 + val m1| ≤ 1 / 2 ^ 52 * 2 ^ 151 :=
      mul_le_mul_of_nonneg_left k (by norm_num)
    have k3 : (2 : ℝ) ^ 151 + 1 / 2 ^ 52 * 2 ^ 151 + 1 / 2 ^ 1074 ≤ 2 ^ 152 := by norm_num
    linarith only [this, et, k, k2, k3]
  have hab : |val (mul64M RN (hi xs 28) (f64w W.wC1H))| ≤ 2 ^ 150 := by
    rw [va, abs_mul]; exact (mul_le_mul hxh140 hc (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨fz, vz⟩ := addM_spec RN fa ft ((abs_add_le _ _).trans (by
    have : (2 : ℝ) ^ 150 + 2 ^ 152 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hab, htb, this]))
  refine ⟨val (mul64M RN (hi xs 28) (f64w W.wC1H)) + val t, fz, vz, (abs_add_le _ _).trans (by
    have : (2 : ℝ) ^ 150 + 2 ^ 152 ≤ 2 ^ 153 := by norm_num
    linarith only [hab, htb, this]), ?_⟩
  -- the core
  have hF := e10_abs_ge_small (z := X) (h8.trans (by norm_num))
  have hFσ : 2 * |d| ≤ |e10m1 X * σ| := by
    rw [hD, abs_mul, abs_of_pos hσ0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hF hσ0.le
  have hP := sPoly64_real hI.poly h8
  push_cast at hP
  have hpoly : |d * (val (f64w W.wC1H) + hornerR X cS) - e10m1 X * σ| ≤
      (1 / 2 ^ 59 + 1 / 2 ^ 80) * |d| := by
    rw [vH, hdd]
    push_cast
    have e : X * σ * ((nC1H : ℝ) / 2 ^ 26 + hornerR X cS) - e10m1 X * σ =
        (X * ((nC1H : ℝ) / 2 ^ 26 + hornerR X cS) - ((10 : ℝ) ^ X - 1)) * σ := by
      unfold e10m1; ring
    rw [e, abs_mul, abs_of_pos hσ0, abs_mul, abs_of_pos hσ0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP hσ0.le
  rw [va]
  have := tiny_core64 hFσ hD900 hpoly hSR hSb em1 (show val (hi xs 28) + (d - val (hi xs 28)) = d
    by ring) hl' hc ea1 et
  exact this

set_option maxHeartbeats 400000 in
/-- **The tiny path is faithful**, for `0 < |x| ≤ 2^-8`, with `big` for `|x| ≤ 2^-60` and only
there. -/
theorem tinyE_spec {W : T64Words} {nC1H : ℕ} {cS : List ℚ} (hI : T64Inst W nC1H cS)
    {x : Binary64} (hx : Fin64 x) (hx0 : val x ≠ 0) (h8 : |val x| ≤ 1 / 256) (big : Bool)
    (hb1 : big = true → |val x| ≤ 1 / 2 ^ 60) (hb0 : big = false → 1 / 2 ^ 60 ≤ |val x|) :
    Fin64 (tinyE RN W big x) ∧ |val (tinyE RN W big x) - e10m1 (val x)| ≤ ulp (e10m1 (val x)) := by
  obtain ⟨Z, fz, vz, hZb, hZ⟩ := tinyZ_spec hI hx hx0 h8 big hb1 hb0
  unfold tinyE
  have hz : |val (tinyZ RN W big x)| ≤ 2 ^ 160 := by
    rw [vz]
    have := rn_abs Z
    have k : |Z| / 2 ^ 53 ≤ 2 ^ 153 / 2 ^ 53 := div_le_div_of_nonneg_right hZb (by norm_num)
    have k2 : (2 : ℝ) ^ 153 + 2 ^ 153 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 2 ^ 160 := by norm_num
    linarith only [this, hZb, k, k2]
  cases big
  · simp only [tScaleInv, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fy, vy⟩ := mulM_spec RN fz vOne.1 (by rw [vOne.2, mul_one]; exact hz.trans (by norm_num))
    refine ⟨fy, ?_⟩
    rw [vy, vOne.2, mul_one, vz, roundAt_of_onGrid (onGrid_roundAt _)]
    simp only [Bool.false_eq_true, ite_false, mul_one] at hZ
    exact Exp2m1.faith54 (hZ.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (by norm_num)))
  · simp only [tScaleInv, ↓reduceIte]
    obtain ⟨fy, vy⟩ := mulM_spec RN fz v2m200.1 (by
      rw [v2m200.2, abs_mul, abs_of_pos (two_zpow_pos _)]
      exact (mul_le_mul_of_nonneg_right hz (two_zpow_pos _).le).trans (by norm_num))
    refine ⟨fy, ?_⟩
    rw [vy, v2m200.2, vz]
    simp only [ite_true] at hZ
    refine scale_round ?_
    have e : Z * 2 ^ (-200 : ℤ) - e10m1 (val x) = (Z - e10m1 (val x) * 2 ^ 200) * 2 ^ (-200 : ℤ) := by
      rw [sub_mul, mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
    have e2 : |e10m1 (val x)| / 2 ^ 55 =
        |e10m1 (val x) * 2 ^ 200| / 2 ^ 55 * 2 ^ (-200 : ℤ) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200)]
      rw [show |e10m1 (val x)| * 2 ^ 200 / 2 ^ 55 * (2 : ℝ) ^ (-200 : ℤ) =
        |e10m1 (val x)| / 2 ^ 55 * (2 ^ 200 * 2 ^ (-200 : ℤ)) by ring]
      norm_num
    rw [e2]
    exact mul_le_mul_of_nonneg_right hZ (two_zpow_pos _).le

end Mathri.Exp10m1
