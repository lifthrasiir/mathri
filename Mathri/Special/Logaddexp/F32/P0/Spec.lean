/-
**`logaddexpf` is faithful** (`la2Fn_spec`), around any binary64 `exp` within 2 ulp and `log1p` within
1, under `Mathri.TMD.logaddexpf_zero`.

Off the cancellation, `|R| ≥ 2^-14·|M|` or `M ≥ 0`, the error of the main path (`fast_spec`) is at
most `2^-27·|s|`; else `near_spec` applies. Either way `R` is within `2^-26·|s| + 2^-152` of `s`, and
`rnd` rounds within one ulp (`Mathri.F32.rnd_close_max`).
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Near
public import Mathri.Special.Logaddexp.F32.P0.Fast
public import Mathri.Special.Logaddexp.F32.P0.TMD
import Mathri.Special.F32.RoundClose
import Mathri.Special.Logaddexp.F32.P0.Real
import Mathri.F32.Bits
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 Mathri.Exp2 Mathri.Log2 Mathri.Exp Mathri.Log1p
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem comm (x y : ℝ) : value x y = value y x := by
  unfold value; rw [add_comm]

/-- A binary32 value off 0 is at least `2^-149`. -/
private theorem f32_min {x : ℝ} (g : F32.OnGrid x) (h : x < 0) : 1 / 2 ^ 149 ≤ -x := by
  obtain ⟨n, e, rfl, -, he⟩ := g
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have hn : (n : ℝ) < 0 := by
    by_contra hc
    have := mul_nonneg (not_lt.1 hc) p.le
    linarith only [this, h]
  have hn' : (n : ℝ) ≤ -1 := by
    have : n < 0 := by exact_mod_cast hn
    exact_mod_cast (by omega : n ≤ -1)
  have h2 : (1 : ℝ) / 2 ^ 149 ≤ 2 ^ e := by
    rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by rw [zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) he
  have := mul_le_mul_of_nonneg_right hn' p.le
  linarith only [this, h2]

/-- The binary64 result before the last rounding, for `m ≤ M` with values in binary32. -/
private theorem la2Z_spec {e l : Binary64 → Binary64} (he : ExpSpec64 e 1) (hl : Log1pSpec64 l 0)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {x y : Binary32} (fx : F32.Fin32 x) (fy : F32.Fin32 y)
    (hxy : F32.val y ≤ F32.val x) :
    Fin64 (la2Z e l (near E Q) (extF x) (extF y)) ∧
      -(Model.posMaxFinite F32.fmt).toReal ≤ val (la2Z e l (near E Q) (extF x) (extF y)) ∧
      val (la2Z e l (near E Q) (extF x) (extF y)) < 340282356779733661637539395458142568448 ∧
      |val (la2Z e l (near E Q) (extF x) (extF y)) - value (F32.val x) (F32.val y)| ≤
        1 / 2 ^ 26 * |value (F32.val x) (F32.val y)| + 1 / 2 ^ 152 := by
  obtain ⟨fM, vM⟩ := ext_spec fx
  obtain ⟨fm, vm⟩ := ext_spec fy
  have gM := F32.onGrid_val fx
  have gm := F32.onGrid_val fy
  have mx := F32.abs_val_le_max fx
  have my := F32.abs_val_le_max fy
  have hmax : F32.maxR = 340282346638528859811704183484516925440 := by
    rw [F32.maxR, F32.posMax_eq]; norm_num
  rw [show (Model.posMaxFinite F32.fmt).toReal = F32.maxR from rfl]
  rw [← vM] at mx gM
  rw [← vm] at my gm
  have tmd := Mathri.TMD.logaddexpf_zero x y fx fy hxy
  rw [← vM, ← vm] at hxy tmd ⊢
  generalize extF x = M at *
  generalize extF y = m at *
  have b128 : F32.maxR ≤ 2 ^ 128 := by rw [hmax]; norm_num
  obtain ⟨fR, hRM, hR⟩ := fast_spec he hl fM fm (mx.trans b128) (my.trans b128) hxy
  -- the bound of `s` from above
  have hsM : value (val M) (val m) ≤ val M + 1 := by
    have p := Real.exp_pos (val M)
    unfold value
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h1 := Real.exp_le_exp.2 hxy
    have h2 : 2 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 p.le
    linarith only [this, h1]
  have hMs : val M ≤ value (val M) (val m) := by
    unfold value
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith only [Real.exp_pos (val m)]
  set s := value (val M) (val m)
  obtain ⟨m1, m2⟩ := abs_le.1 mx
  have as : |s| ≤ F32.maxR + 1 := by rw [abs_le]; constructor <;> linarith only [hsM, hMs, m1, m2]
  have p0 := abs_nonneg s
  have t1 : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 152 / 2 ^ 38 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 152 := by positivity
  have t2 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
  have ends : -F32.maxR ≤ val (fast e l M m) ∧
      val (fast e l M m) < 340282356779733661637539395458142568448 := by
    refine ⟨m1.trans hRM, ?_⟩
    have := (abs_le.1 hR).2
    rw [hmax] at as mx m2
    linarith only [this, as, mx, m2, hsM, t1, t2, t0]
  -- off the cancellation
  have far : |val M| ≤ 2 ^ 15 * |s| + 1 / 2 ^ 160 → |val (fast e l M m) - s| ≤
      1 / 2 ^ 26 * |s| + 1 / 2 ^ 152 := by
    intro h
    have t3 : (1 : ℝ) / 2 ^ 160 ≤ 1 / 2 ^ 152 / 2 := by norm_num
    generalize (1 : ℝ) / 2 ^ 152 = w at *
    generalize (1 : ℝ) / 2 ^ 160 = w' at *
    generalize (1 : ℝ) / 2 ^ 190 = w'' at *
    linarith only [h, hR, t1, t3, t0, p0]
  obtain ⟨fw, vw⟩ := of_decodes (w := wm14) (q := -1 / 2 ^ 14) (by decide +kernel)
  push_cast at vw
  -- the test's `B = -2^-14·M`, exact
  have gB : OnGrid (val M * val (ExecFloat.Binary.ofNatBits wm14 : Binary64)) := by
    obtain ⟨n, k, hn, hn', hk⟩ := gM
    rw [hn, show val (ExecFloat.Binary.ofNatBits wm14 : Binary64) = _ from vw,
      show (n : ℝ) * 2 ^ k * (-1 / 2 ^ 14) = ((-n : ℤ) : ℝ) * 2 ^ (k + -14) by
        rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 by norm_num]
        push_cast; ring]
    exact onGrid_of_int _ _ (by rw [abs_neg]; exact hn'.trans (by norm_num)) (by omega)
  have fB : Fin64 (M * d64 wm14) := by
    refine mul_fin fM fw ?_
    rw [show val (ExecFloat.Binary.ofNatBits wm14 : Binary64) = _ from vw, abs_mul]
    have h1 : |(-1 / 2 ^ 14 : ℝ)| ≤ 1 := by norm_num [abs_le]
    have h2 := mul_le_mul mx h1 (abs_nonneg _) (by rw [hmax]; norm_num)
    refine h2.trans ?_
    rw [mul_one, hmax]
    exact le_trans (by norm_num : (340282346638528859811704183484516925440 : ℝ) ≤ 2 ^ (128 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have vB : val (M * d64 wm14) = -val M / 2 ^ 14 := by
    rw [mul_exact fB gB, show val (ExecFloat.Binary.ofNatBits wm14 : Binary64) = _ from vw]; ring
  have unf : la2Z e l (near E Q) M m = if decide (fast e l M m < M * d64 wm14) then
      if decide (-(M * d64 wm14) < fast e l M m) then near E Q M m else fast e l M m
      else fast e l M m := rfl
  rw [unf]
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have w1 : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 160 / 2 ^ 30 := by norm_num
  have w0 : (0 : ℝ) < 1 / 2 ^ 160 := by positivity
  by_cases h1 : fast e l M m < M * d64 wm14
  · have h1' := (lt_iff fR fB).1 h1
    rw [vB] at h1'
    rw [ite_eq_left (decide_eq_true h1)]
    have hM0 : val M < 0 := by
      by_contra hc
      linarith only [not_lt.1 hc, h1', hRM]
    have aM : |val M| = -val M := abs_of_neg hM0
    by_cases h2 : -(M * d64 wm14) < fast e l M m
    · have h2' := (lt_iff (neg_fin fB) fR).1 h2
      rw [val_neg fB, vB] at h2'
      rw [ite_eq_left (decide_eq_true h2)]
      have hu := f32_min gM hM0
      have hs1 : |s| ≤ -val M * (65 / 64) / 2 ^ 14 := by
        have w2 : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 149 / 2 ^ 40 := by norm_num
        have h3 : |s| ≤ |val (fast e l M m)| + |val (fast e l M m) - s| := by
          have := abs_sub_abs_le_abs_sub s (val (fast e l M m))
          rw [abs_sub_comm] at this
          linarith only [this]
        have h4 : |val (fast e l M m)| ≤ -val M / 2 ^ 14 := by
          rw [abs_le]; constructor <;> linarith only [h1', h2']
        rw [aM] at hR
        generalize (1 : ℝ) / 2 ^ 149 = w at *
        generalize (1 : ℝ) / 2 ^ 190 = w' at *
        linarith only [h3, h4, hR, w2, hu, hM0]
      obtain ⟨tm1, tm2⟩ := tmd hM0
      rw [aM] at tm1 tm2
      obtain ⟨fn, hn⟩ := near_spec hE hQ fM fm gM gm hM0 hxy hu hs1 tm1 tm2
      obtain ⟨n1, n2⟩ := abs_le.1 hn
      obtain ⟨n3, n4⟩ := abs_le.1 (le_refl |s|)
      have sm : |s| ≤ 1 := by linarith only [hs1, (near_facts hM0 hxy hu hs1).1]
      refine ⟨fn, ?_, ?_, by linarith only [hn, t0]⟩
      · rw [hmax]; linarith only [n1, n3, n4, sm]
      · linarith only [n2, n3, n4, sm]
    · have h2' := not_lt.1 (fun h => h2 ((lt_iff (neg_fin fB) fR).2 h))
      rw [val_neg fB, vB] at h2'
      rw [ite_eq_right (fun h => h2 (of_decide_eq_true h))]
      refine ⟨fR, ends.1, ends.2, far ?_⟩
      rw [aM] at r1 ⊢
      generalize (1 : ℝ) / 2 ^ 160 = w at *
      generalize (1 : ℝ) / 2 ^ 190 = w' at *
      linarith only [h2', r1, neg_abs_le s, p0, w1, w0, hM0]
  · have h1' := not_lt.1 (fun h => h1 ((lt_iff fR fB).2 h))
    rw [vB] at h1'
    rw [ite_eq_right (fun h => h1 (of_decide_eq_true h))]
    refine ⟨fR, ends.1, ends.2, far ?_⟩
    rcases le_or_gt 0 (val M) with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith only [hMs, le_abs_self s, p0, w0]
    · rw [abs_of_neg h0] at r2 ⊢
      generalize (1 : ℝ) / 2 ^ 160 = w at *
      generalize (1 : ℝ) / 2 ^ 190 = w' at *
      linarith only [h1', r2, le_abs_self s, p0, w1, w0, h0]

/-- **`logaddexpf` is faithful.** -/
theorem la2Fn_spec (sfx : String) (e l : IR.Fn1D) (he : ExpSpec64 e.run 1) (hl : Log1pSpec64 l.run 0)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) (name : String) :
    LogaddexpSpec32 (la2Fn sfx e l E Q name).run 0 := by
  have hr : (la2Fn sfx e l E Q name).run = la2Shell (la2Ker (la2Z e.run l.run (near E Q))) :=
    funext₂ fun x y => la2Fn_run sfx e l E Q name x y
  rw [hr]
  refine ⟨fun x y fx fy => ?_, la2Shell_ends _⟩
  rw [la2Shell_fin _ fx fy]
  obtain ⟨gx, vx⟩ := ext_spec fx
  obtain ⟨gy, vy⟩ := ext_spec fy
  unfold la2Ker
  by_cases h : extF x < extF y
  · have h' := (lt_iff gx gy).1 h
    rw [vx, vy] at h'
    simp only [h, decide_true, ite_true]
    obtain ⟨f, a, b, c⟩ := la2Z_spec he hl hE hQ fy fx h'.le
    rw [comm]
    exact F32.rnd_close_max f a b c
  · have h' := not_lt.1 (fun k => h ((lt_iff gx gy).2 k))
    rw [vx, vy] at h'
    simp only [h, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨f, a, b, c⟩ := la2Z_spec he hl hE hQ fx fy h'
    exact F32.rnd_close_max f a b c

end Mathri.Special.Logaddexp.F32
