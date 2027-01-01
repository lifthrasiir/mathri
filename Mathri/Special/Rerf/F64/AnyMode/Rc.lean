/-
The reciprocal of a pair `h + r` near `erf` in the directed modes (`Mathri.Special.Rerf.F64.raRcM`, docs/rerf.md):
within an ulp of `1/v` for the `v` that the pair is near.
-/
module

public import Mathri.Special.Rerf.F64.AnyMode.Fn
import Mathri.Special.Rerf.Real
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeOut
import Mathri.F64.Mode
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Rerf.F64

open Mathri.IR Mathri.F64 Mathri.Erf FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/(h + r)`. -/
noncomputable def raRcM (m : Mode) (h r : Binary64) : Binary64 :=
  let q := ExecFloat.Binary.div (f64w w1) h m
  let t := ExecFloat.Binary.fma (-q) r (ExecFloat.Binary.fma (-q) h (f64w w1) m) m
  fixDD m q (ExecFloat.Binary.mul q t m)

theorem w1_val : Fin64 (f64w w1) ∧ val (f64w w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **The reciprocal** of `h + r`, near `v`, with a small `r`. -/
theorem rc_ok {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h r : Binary64} {v : ℝ}
    (fh : Fin64 h) (fr : Fin64 r) (v0 : 1 / 2 ^ 30 ≤ v) (v1 : v < 1) (hv : |val h + val r - v| ≤ 1 / 2 ^ 55 * v)
    (hr : |val r| ≤ 1 / 2 ^ 48 * v) : Fin64 (raRcM m h r) ∧ |val (raRcM m h r) - 1 / v| ≤ ulp (1 / v) := by
  obtain ⟨f1, e1⟩ := w1_val
  have vp : 0 < v := lt_of_lt_of_le (by positivity) v0
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 40 = 2 ^ (40 : ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ 1 / 2 ^ 150 := by unfold η; norm_num
  obtain ⟨a1, a2⟩ := abs_le.1 hv
  obtain ⟨b1, b2⟩ := abs_le.1 hr
  have hl : 1 / 2 ^ 31 ≤ val h := by norm_num at a1 b2 v0 ⊢; linarith only [a1, b2, v0]
  have hu : val h ≤ 2 := by norm_num at a2 b1 v1 vp ⊢; linarith only [a2, b1, v1, vp]
  have hp : 0 < val h := lt_of_lt_of_le (by positivity) hl
  have iu : 1 / val h ≤ 2 ^ 31 := by rw [div_le_iff₀ hp]; linarith only [hl]
  have il : 1 / 2 ≤ 1 / val h := one_div_le_one_div_of_le hp hu
  have ip : 0 < 1 / val h := one_div_pos.2 hp
  -- `q`
  obtain ⟨fq, vq⟩ := divM_spec m f1 fh hp.ne' (by
    rw [e1, abs_of_pos ip]; exact (iu.trans (by norm_num)).trans big)
  rw [e1] at vq
  have eq := roundAtM_err m (1 / val h)
  rw [← vq, u_eq, abs_of_pos ip] at eq
  unfold raRcM
  dsimp only
  set q := ExecFloat.Binary.div (f64w w1) h m
  obtain ⟨c1, c2⟩ := abs_le.1 eq
  have qe : |val q - 1 / val h| ≤ 1 / 2 ^ 51 * (1 / val h) := by norm_num at eq hη il ⊢; linarith only [eq, hη, il]
  have q0 : 1 / 4 ≤ val q := by norm_num at c1 hη il ⊢; linarith only [c1, hη, il]
  have q1 : val q ≤ 2 ^ 32 := by norm_num at c2 hη iu il ⊢; linarith only [c2, hη, iu, il]
  have qp : 0 < val q := by linarith only [q0]
  -- the residual `1 - q·h`
  have rh : |1 - val q * val h| ≤ 1 / 2 ^ 51 := by
    rw [show 1 - val q * val h = -(val q - 1 / val h) * val h by field_simp; ring, abs_mul, abs_neg, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right qe hp.le).trans (le_of_eq ?_)
    field_simp
  have n1 : val (-q) * val h + val (f64w w1) = 1 - val q * val h := by rw [val_neg fq, e1]; ring
  obtain ⟨ft1, vt1⟩ := fmaM_val m (neg_fin fq) fh f1 (by
    rw [n1]; exact (rh.trans (by norm_num)).trans big)
  rw [n1] at vt1
  have et1 := roundAtM_err m (1 - val q * val h)
  rw [← vt1, u_eq] at et1
  set t1 := ExecFloat.Binary.fma (-q) h (f64w w1) m
  have qh : val q * val h ≤ 2 := by have := (abs_le.1 rh).1; norm_num at this; linarith only [this]
  have hv2 : v ≤ 2 * val h := by norm_num at a1 b2 vp ⊢; linarith only [a1, b2, vp]
  have qr : |val q * val r| ≤ 1 / 2 ^ 46 := by
    rw [abs_mul, abs_of_pos qp]
    have x1 := mul_le_mul_of_nonneg_left hr qp.le
    have x2 := mul_le_mul_of_nonneg_left hv2 qp.le
    norm_num at x1 x2 qh ⊢; linarith only [x1, x2, qh]
  have n2 : val (-q) * val r + val t1 = val t1 - val q * val r := by rw [val_neg fq]; ring
  have b3 : |val t1 - val q * val r| ≤ 1 / 2 ^ 45 := by
    have := abs_sub (val t1) (val q * val r)
    have h2 := abs_le_of_sub et1
    norm_num at this h2 rh qr hη ⊢; linarith only [this, h2, rh, qr, hη]
  obtain ⟨ft, vt⟩ := fmaM_val m (neg_fin fq) fr ft1 (by rw [n2]; exact (b3.trans (by norm_num)).trans big)
  rw [n2] at vt
  have et := roundAtM_err m (val t1 - val q * val r)
  rw [← vt, u_eq] at et
  set t := ExecFloat.Binary.fma (-q) r t1 m
  -- `t` against `δ = 1 - q·(h + r)`
  set S := val h + val r with hS
  set δ := 1 - val q * S with hδ
  have hδe : δ = 1 - val q * val h - val q * val r := by rw [hδ, hS]; ring
  have tδ : |val t - δ| ≤ 1 / 2 ^ 95 := by
    have x := abs_sub_le (val t) (val t1 - val q * val r) δ
    rw [show val t1 - val q * val r - δ = val t1 - (1 - val q * val h) by rw [hδe]; ring] at x
    norm_num at x et et1 b3 rh hη ⊢; linarith only [x, et, et1, b3, rh, hη]
  have aδ : |δ| ≤ 1 / 2 ^ 45 := by
    have x := abs_sub (1 - val q * val h) (val q * val r)
    rw [← hδe] at x; norm_num at x rh qr ⊢; linarith only [x, rh, qr]
  have at' : |val t| ≤ 1 / 2 ^ 44 := by
    have x := abs_sub_abs_le_abs_sub (val t) δ; norm_num at x tδ aδ ⊢; linarith only [x, tδ, aδ]
  -- `p`
  have qt : |val q * val t| ≤ val q * (1 / 2 ^ 44) := by
    rw [abs_mul, abs_of_pos qp]; exact mul_le_mul_of_nonneg_left at' qp.le
  obtain ⟨fp, vp'⟩ := mulM_spec m fq ft (by
    refine le_trans ?_ big; norm_num at qt q1 ⊢; linarith only [qt, q1])
  have ep := roundAtM_err m (val q * val t)
  rw [← vp', u_eq] at ep
  set p := ExecFloat.Binary.mul q t m
  have Sl : 1 / 2 ^ 31 ≤ S := by rw [hS]; norm_num at a1 v0 ⊢; linarith only [a1, v0]
  have Su : S ≤ 2 := by rw [hS]; norm_num at a2 v1 vp ⊢; linarith only [a2, v1, vp]
  have Sp : 0 < S := lt_of_lt_of_le (by positivity) Sl
  have iS : 1 / 2 ≤ 1 / S := one_div_le_one_div_of_le Sp Su
  have qS : val q ≤ 2 * (1 / S) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ Sp]
    have := (abs_le.1 aδ).1; rw [hδ] at this; norm_num at this; linarith only [this]
  -- `q·(1 + δ) = (1 - δ²)/S`
  have e3 : val q * (1 + δ) - 1 / S = -(δ * δ) * (1 / S) := by
    have : val q = (1 - δ) * (1 / S) := by rw [hδ]; field_simp; ring
    rw [this]; ring
  have dd : |δ * δ| ≤ 1 / 2 ^ 90 := by
    rw [abs_mul]; refine (mul_le_mul aδ aδ (abs_nonneg _) (by positivity)).trans (le_of_eq (by norm_num))
  have tot : |val q + val p - 1 / S| ≤ 1 / 2 ^ 80 * (1 / S) := by
    have x1 : val q + val p - 1 / S = (val p - val q * val t) + val q * (val t - δ) + -(δ * δ) * (1 / S) := by
      rw [← e3]; ring
    have x2 : |val q * (val t - δ)| ≤ val q * (1 / 2 ^ 95) := by
      rw [abs_mul, abs_of_pos qp]; exact mul_le_mul_of_nonneg_left tδ qp.le
    have x3 : |-(δ * δ) * (1 / S)| ≤ 1 / 2 ^ 90 * (1 / S) := by
      rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.2 Sp)]
      exact mul_le_mul_of_nonneg_right dd (one_div_pos.2 Sp).le
    rw [x1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    norm_num at x2 x3 ep qt qS hη iS ⊢; linarith only [x2, x3, ep, qt, qS, hη, iS]
  obtain ⟨-, y2⟩ := recip_near vp (by positivity) (by norm_num) hv
  have iv : 1 < 1 / v := by rw [lt_div_iff₀ vp, one_mul]; exact v1
  have hSv : 1 / S ≤ 2 * (1 / v) := by
    have := (abs_le.1 y2).2; norm_num at this iv ⊢; linarith only [this, iv]
  have pe : |val p| ≤ val q / 2 ^ 40 := by
    have := abs_le_of_sub ep; norm_num at this qt hη q0 ⊢; linarith only [this, qt, hη, q0]
  refine fixDD_faithful hm fq fp ?_ ?_ ?_ ?_ ?_
  · rw [abs_of_pos qp]; refine le_trans ?_ q0
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [abs_of_pos qp]; refine q1.trans ?_
    rw [show (2 : ℝ) ^ 32 = 2 ^ (32 : ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · rw [abs_of_pos qp]; norm_num at pe qp ⊢; linarith only [pe, qp]
  · rw [abs_of_pos (by linarith only [iv])]; refine le_trans ?_ iv.le
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  · rw [abs_of_pos (show 0 < 1 / v by linarith only [iv])]
    have x := abs_sub_le (val q + val p) (1 / S) (1 / v)
    norm_num at x tot y2 hSv iv ⊢; linarith only [x, tot, y2, hSv, iv]

end Mathri.Special.Rerf.F64
