/-
`mathri_exp2m1_p0` below `2^-7` is faithful (`superD_spec`, `tinyD_spec`): the value before the last
rounding is within `2^-54·|2^x - 1|` of `2^x - 1` (`Mathri.Exp2m1.super_real`, `tiny64_real`),
and a rounding to nearest of such a value is faithful (`faith54`).
-/
module

public import Mathri.Exp2m1.F64.Fn
public import Mathri.Exp2m1.F64.ErrReal
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.NoFma (hi hi_spec)

set_option exponentiation.threshold 2000

/-- A value within `2^-54·|F|` of `F` rounds to nearest within an ulp of `F`. -/
theorem faith54 {z F : ℝ} (h : |z - F| ≤ |F| / 2 ^ 54) : |Model.roundAt fmt z - F| ≤ ulp F := by
  refine faithful (h.trans ?_)
  have := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

theorem hC1 : |(qC1 : ℝ) - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have a : (Mathri.Real.ln2Hi : ℝ) - qC1 ≤ 1 / 2 ^ 55 := by
    unfold Mathri.Real.ln2Hi qC1; norm_num
  have b : (qC1 : ℝ) - Mathri.Real.ln2Lo ≤ 1 / 2 ^ 55 := by
    unfold Mathri.Real.ln2Lo qC1; norm_num
  rw [abs_le]; constructor <;> linarith only [a, b, h1, h2]

set_option maxRecDepth 8000 in
/-- **Below `2^-60`**: `RN(x·C1)` is faithful. -/
theorem superD_spec {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 60) :
    Fin64 (superD x) ∧ |val (superD x) - ((2 : ℝ) ^ val x - 1)| ≤ ulp ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨f1, v1⟩ := vC1
  have b1 : |val (f64w wC1)| ≤ 1 := by rw [v1]; exact bC1.trans (by norm_num)
  obtain ⟨fy, vy⟩ := mul_ok hx f1 (by
    rw [abs_mul]; have := mul_le_mul h b1 (abs_nonneg _) (by norm_num); linarith only [this])
  refine ⟨fy, ?_⟩
  show |val (x * f64w wC1) - _| ≤ _
  rw [vy, v1]
  exact faith54 (super_real h hC1)

theorem err_bnd {a b E B C : ℝ} (k : |a - b| ≤ E) (hb : |b| ≤ B) (hE : E ≤ C) : |a| ≤ B + C := by
  have := abs_sub_abs_le_abs_sub a b
  linarith only [this, k, hb, hE]

theorem rmE {b B : ℝ} (hb : |b| ≤ B) : 2 * u * |b| + 2 * η ≤ B / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have e : 2 * u = 1 / 2 ^ 52 := by norm_num
  have e2 : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [e]
  have := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
  linarith only [this, e2]

theorem rnE {b B : ℝ} (hb : |b| ≤ B) : |b| / 2 ^ 53 + 1 / 2 ^ 200 ≤ B / 2 ^ 53 + 1 / 2 ^ 200 := by
  have := div_le_div_of_nonneg_right hb (show (0 : ℝ) ≤ 2 ^ 53 by norm_num)
  linarith only [this]

/-- The sum `C1L + x·P2(x)` of the tiny path. -/
noncomputable def tinyS1 (x : Binary64) : Binary64 := add64M RN (f64w wC1L) (mul64M RN x (p2M RN x))

/-- The product `x·(C1L + x·P2(x))` of the tiny path. -/
noncomputable def tinyM1 (x : Binary64) : Binary64 := mul64M RN x (tinyS1 x)

set_option maxRecDepth 8000 in
/-- The tiny path's `x·(C1L + x·P2(x))`: small, and with `x·C1H` within `2^-56·|2^x - 1|`. -/
theorem tiny_m1 {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 60 ≤ |val x|)
    (h2 : |val x| ≤ 1 / 128) :
    Fin64 (tinyM1 x) ∧ |val (tinyM1 x)| ≤ |val x| / 2 ^ 5 ∧
      |val x * (qC1H : ℝ) + val (tinyM1 x) - ((2 : ℝ) ^ val x - 1)| ≤
        1 / 2 ^ 56 * |(2 : ℝ) ^ val x - 1| := by
  have hd64 : |val x| ≤ 1 / 64 := h2.trans (by norm_num)
  obtain ⟨fL, vL⟩ := vC1L
  obtain ⟨fp, ep⟩ := p2M_spec RN hx hd64
  have hPb := P2_le hd64
  have hpb : |val (p2M RN x)| ≤ 1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54 := err_bnd ep hPb le_rfl
  obtain ⟨fm2, em2, -⟩ := rm_mul (m := RN) hx fp hd64 hpb (by norm_num)
  have k2 : |val x * val (p2M RN x)| ≤ 1 / 64 * (1 / 4 + 1 / 2 ^ 10 + 1 / 2 ^ 54) := by
    rw [abs_mul]; exact mul_le_mul hd64 hpb (abs_nonneg _) (by norm_num)
  have hm2b : |val (mul64M RN x (p2M RN x))| ≤ 1 / 2 ^ 7 :=
    (err_bnd em2 k2 (rmE k2)).trans (by norm_num)
  have bL : |val (f64w wC1L)| ≤ 1 / 2 ^ 28 := by rw [vL]; exact bC1L
  have k3 : |val (f64w wC1L) + val (mul64M RN x (p2M RN x))| ≤ 1 / 2 ^ 28 + 1 / 2 ^ 7 :=
    (abs_add_le _ _).trans (add_le_add bL hm2b)
  obtain ⟨fs1, es1, -⟩ := rm_add (m := RN) fL fm2 bL hm2b (by norm_num)
  have hs1b : |val (tinyS1 x)| ≤ 1 / 2 ^ 6 := (err_bnd es1 k3 (rmE k3)).trans (by norm_num)
  obtain ⟨fm1, em1, -⟩ := rm_mul (m := RN) hx fs1 hd64 hs1b (by norm_num)
  have hη : 2 * η ≤ |val x| / 2 ^ 900 := by
    have : (1 : ℝ) / 2 ^ 60 / 2 ^ 900 ≤ |val x| / 2 ^ 900 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have e : 2 * η ≤ (1 : ℝ) / 2 ^ 60 / 2 ^ 900 := by norm_num
    linarith only [this, e]
  rw [vL] at es1
  have hcore := tiny_core poly_tiny bC1L h2 hη ep hPb em2 es1 em1
  have hk := mul_le_mul_of_nonneg_left hs1b (abs_nonneg (val x))
  have k5 : |val x * val (tinyS1 x)| ≤ |val x| / 2 ^ 6 := by
    rw [abs_mul]; linarith only [hk]
  have k4 : 2 * u * |val x * val (tinyS1 x)| ≤ |val x| / 2 ^ 58 := by
    rw [abs_mul, show 2 * u = 1 / 2 ^ 52 by norm_num]
    have := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    linarith only [this]
  have hm : |val (tinyM1 x)| ≤ _ := err_bnd em1 k5 (add_le_add k4 hη)
  refine ⟨fm1, ?_, hcore⟩
  linarith only [hm, abs_nonneg (val x)]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8000 in
/-- **From `2^-60` to `2^-7`**: the tiny path is faithful. -/
theorem tinyD_spec {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 60 ≤ |val x|)
    (h2 : |val x| ≤ 1 / 128) :
    Fin64 (tinyD x) ∧ |val (tinyD x) - ((2 : ℝ) ^ val x - 1)| ≤ ulp ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨fm1, hm1b, hcore⟩ := tiny_m1 hx h1 h2
  have hdn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x| := le_trans (by norm_num) h1
  obtain ⟨fh, ⟨M, e, vM, hM, he⟩, gl, hl, hh⟩ := hi_spec hx (.inr hdn) 28 ⟨by norm_num, by norm_num⟩
  obtain ⟨fH, vH⟩ := vC1H
  -- xh·C1H, exact
  have hC1Hq : (qC1H : ℝ) = (186065279 : ℤ) * 2 ^ (-28 : ℤ) := by unfold qC1H; norm_num
  have hxhH : val (hi x 28) * val (f64w wC1H) = ((M * 186065279 : ℤ) : ℝ) * 2 ^ (e + -28) := by
    rw [vM, vH, hC1Hq, zpow_add₀ (by norm_num)]; push_cast; ring
  have hMb : |M * 186065279| ≤ 2 ^ 53 := by
    rw [abs_mul]; have : |M| < 2 ^ 25 := by simpa using hM
    have : |(186065279 : ℤ)| = 186065279 := rfl
    nlinarith
  have hgP : OnGrid (val (hi x 28) * val (f64w wC1H)) := by
    rw [hxhH]; exact onGrid_of_int_le _ _ hMb (by push_cast at he ⊢; omega)
  have bH : |val (f64w wC1H)| ≤ 1 := by rw [vH]; unfold qC1H; norm_num [abs_of_pos]
  have hxh1 : |val (hi x 28)| ≤ 1 / 128 := hh.trans h2
  obtain ⟨fP, vP⟩ := mul_ok fh fH (by
    rw [abs_mul]; have := mul_le_mul hxh1 bH (abs_nonneg _) (by norm_num); linarith only [this])
  have vP' : val (hi x 28 * f64w wC1H) = val (hi x 28) * val (f64w wC1H) := by
    rw [vP]; exact roundAt_of_onGrid hgP
  -- xl = x - xh, exact
  rw [show ((28 : ℕ) : ℤ) - 52 = -24 by norm_num] at hl
  have hl' : |val x - val (hi x 28)| ≤ |val x| / 2 ^ 24 := by
    rw [show |val x| / 2 ^ 24 = 2 ^ (-24 : ℤ) * |val x| by norm_num; ring]; exact hl
  have hxl1 : |val x - val (hi x 28)| ≤ 1 := by linarith only [hl', h2, abs_nonneg (val x)]
  obtain ⟨fl, vl⟩ := sub_ex hx fh gl (by linarith only [hxl1])
  -- a1 = RN(xl·C1H)
  rw [← vl] at hxl1
  have k : |val (x - hi x 28) * val (f64w wC1H)| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hxl1 bH (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fa1, va1⟩ := mul_ok fl fH (by linarith only [k])
  have ea1 := rn_err (val (x - hi x 28) * val (f64w wC1H))
  rw [← va1] at ea1
  have ha1b : |val ((x - hi x 28) * f64w wC1H)| ≤ 2 := (err_bnd ea1 k (rnE k)).trans (by norm_num)
  -- t = RN(a1 + m1), y = RN(xh·C1H + t)
  have hm1' : |val (tinyM1 x)| ≤ 1 := by
    have : |val x| / 2 ^ 5 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith only [h2]
    linarith only [hm1b, this]
  have k2 : |val ((x - hi x 28) * f64w wC1H) + val (tinyM1 x)| ≤ 3 :=
    (abs_add_le _ _).trans (by linarith only [ha1b, hm1'])
  obtain ⟨ft, vt⟩ := add_ok fa1 fm1 (by linarith only [k2])
  have et := rn_err (val ((x - hi x 28) * f64w wC1H) + val (tinyM1 x))
  rw [← vt] at et
  have htb : |val ((x - hi x 28) * f64w wC1H + tinyM1 x)| ≤ 4 :=
    (err_bnd et k2 (rnE k2)).trans (by norm_num)
  have hPb' : |val (hi x 28 * f64w wC1H)| ≤ 1 := by
    rw [vP', abs_mul]; have := mul_le_mul hxh1 bH (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fy, vy⟩ := add_ok fP ft (by
    have := abs_add_le (val (hi x 28 * f64w wC1H)) (val ((x - hi x 28) * f64w wC1H + tinyM1 x))
    linarith only [this, hPb', htb])
  refine ⟨fy, ?_⟩
  show |val (hi x 28 * f64w wC1H + ((x - hi x 28) * f64w wC1H + tinyM1 x)) - _| ≤ _
  rw [vy, vP']
  rw [vl, vH] at ea1
  rw [vH]
  exact faith54 (tiny64_real h2 h1 hcore hm1b (show val (hi x 28) + (val x - val (hi x 28)) = val x
    by ring) hl' (by unfold qC1H; norm_num [abs_of_pos]) ea1 et)

end Mathri.Exp2m1
