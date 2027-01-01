/-
The quotient of the every-mode kernel `Mathri.Atan2.Row.KerM`: `z + R·r` is `g·H` up to `2^-95·(a/b)`, and `z`
alone within a few units (`km_quot`), for the arguments of a row with `b` in `[1/2, 1]`.
-/
module

public import Mathri.Atan2.Row.KerM
public import Mathri.Atan2.Row.Arg
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan2.F64.P0.RowRed
import Mathri.Atan.F64.CoreW
import Mathri.Atan2.Row.KerMReal
import Mathri.F64.FastSum
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Err
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The quotient against the result. -/
theorem RowArg.q2 {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hq : 0 < val a / val b) : κ * (val a / val b) ≤ 2 * |F| := by
  have hκ : 0 < κ := by linarith only [A.κ0]
  have hb : 0 < val b := lt_of_lt_of_le (by positivity) A.b0
  have hq1 : val a / val b ≤ 1 := (div_le_one hb).2 A.ab
  have hc0 := A.c0
  have eH : H = (val a / val b - val c) / (1 + val c * (val a / val b)) := by
    rw [A.eH]
    have h1 : (1 + val c * (val a / val b)) ≠ 0 := by
      have := mul_nonneg hc0 hq.le; positivity
    have h2 : val c * val a + val b ≠ 0 := by
      have := mul_nonneg hc0 A.a0; positivity
    rw [div_eq_div_iff h2 h1]; field_simp; ring
  have eA : A₀ + Real.arctan H = Real.arctan (val a / val b) := by
    have := Mathri.Real.arctan_sub_eq (q := val a / val b) (t := val c)
      (by have := mul_nonneg hq.le hc0; linarith only [this])
    rw [mul_comm (val a / val b)] at this
    rw [A.eA, eH]; linarith only [this]
  have eF := A.eF
  rw [eA] at eF
  generalize val a / val b = q at *
  have lo : q / 2 ≤ Real.arctan q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq.le)
    exact div_le_div_of_nonneg_left hq.le (by positivity) (by nlinarith only [hq, hq1])
  have hi : Real.arctan q ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone hq1
  have gA : |val g * (κ * Real.arctan q)| = κ * Real.arctan q := by
    rw [abs_mul, A.g1, one_mul, abs_of_nonneg (mul_nonneg hκ.le (by linarith only [lo, hq]))]
  have k1 := mul_le_mul_of_nonneg_left lo hκ.le
  have k2 := mul_le_mul_of_nonneg_left hi hκ.le
  have k3 := mul_le_mul_of_nonneg_left hq1 hκ.le
  rcases A.C_ge with h | h
  · rw [h, zero_add] at eF
    rw [eF, gA]; linarith only [k1]
  · have k4 := abs_sub (C₀ + val g * (κ * Real.arctan q)) (val g * (κ * Real.arctan q))
    rw [add_sub_cancel_right, ← eF, gA] at k4
    have k5 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hκ.le
    linarith only [k2, k3, k4, k5, h, hκ]

/-- **The quotient of the kernel.** -/
theorem km_quot {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g) (m : Mode)
    (hq : 1 / 2 ^ 58 ≤ val a / val b) (hb1 : 1 / 2 ≤ val b) (hb2 : val b ≤ 1) :
    Fin64 (kmQuot m a b c g).1 ∧ Fin64 (kmQuot m a b c g).2.1 ∧ Fin64 (kmQuot m a b c g).2.2 ∧
      |val (kmQuot m a b c g).1 + val (kmQuot m a b c g).2.1 * val (kmQuot m a b c g).2.2 - val g * H| ≤
        val a / 2 ^ 95 ∧
      |val (kmQuot m a b c g).1 - val g * H| ≤ 4.3 / 2 ^ 52 * |H| + 3 / 2 ^ 52 * val a ∧
      |val (kmQuot m a b c g).2.1 * val (kmQuot m a b c g).2.2| ≤ val a / 2 ^ 47 ∧
      |val (kmQuot m a b c g).2.1| ≤ 9 ∧ |val (kmQuot m a b c g).2.2| ≤ 1 := by
  have hb : 0 < val b := by linarith only [hb1]
  have a59 : 1 / 2 ^ 60 ≤ val a := by
    have := (le_div_iff₀ hb).1 hq
    have k := mul_le_mul_of_nonneg_left hb1 (show (0 : ℝ) ≤ 1 / 2 ^ 58 by positivity)
    refine le_trans ?_ (k.trans this); norm_num
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a59
  have a1 : val a ≤ 1 := A.ab.trans hb2
  have c0 := A.c0
  have c1 := A.c1
  have ba : |val a| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bb : |val b| ≤ 1 := by rw [abs_of_pos hb]; exact hb2
  have bc : |val c| ≤ 1 := by rw [abs_of_nonneg c0]; exact c1
  have bg : |val g| ≤ 1 := A.g1.le
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have sz : ∀ {v : ℝ}, |v| ≤ 2 ^ 64 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans big
  have tη : 1 / 2 ^ 1000 ≤ val a / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right a59 (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    exact le_trans (by norm_num) this
  have cb0 : 0 ≤ val c * val b := mul_nonneg c0 hb.le
  have cb1 : val c * val b ≤ 1 := by have := mul_le_mul c1 hb2 hb.le (by norm_num); linarith only [this]
  have ca0 : 0 ≤ val c * val a := mul_nonneg c0 a0.le
  have cab : val c * val a ≤ val b := by
    have := mul_le_mul c1 A.ab a0.le (by norm_num); linarith only [this]
  unfold kmQuot
  dsimp only
  -- `p + e = c·b`
  obtain ⟨fp, fe, ve⟩ := twoProdM m A.fc A.fb (by rw [abs_of_nonneg cb0]; linarith only [cb1]) (by
    rcases A.gc.ge with h | h
    · left; rw [h, zero_mul]
    · right
      refine ⟨le_trans ?_ h, by rw [abs_of_pos hb]; exact le_trans (by norm_num) hb1⟩
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; norm_num)
  have vp := (mulM_spec m A.fc A.fb (sz (by rw [abs_of_nonneg cb0]; exact cb1.trans (by norm_num)))).2
  have ep := am_weaken (roundAtM_err m (val c * val b))
  rw [← vp, abs_of_nonneg cb0] at ep
  have hsp : val c = 0 ∧ val (ExecFloat.Binary.mul c b m) = 0 ∨
      |val a - val c * val b| ≤ 0.28 * val a := by
    rcases A.sp with h | h
    · exact .inl ⟨h, by rw [vp, h, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero⟩
    · exact .inr h
  have he : |val (ExecFloat.Binary.fma c b (-(ExecFloat.Binary.mul c b m)) m)| ≤ 1.3 / 2 ^ 52 * val a := by
    rw [ve, abs_sub_comm]
    rcases hsp with ⟨h, h'⟩ | h
    · rw [h', h, zero_mul, sub_zero, abs_zero]; positivity
    · have k := (abs_le.1 h).1
      have t : val a / 2 ^ 400 ≤ 0.001 / 2 ^ 52 * val a := by
        have : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 52 := by norm_num
        have := mul_le_mul_of_nonneg_right this a0.le; linarith only [this]
      linarith only [ep, k, tη, t, a0]
  have gnh : OnGrid (val a - val (ExecFloat.Binary.mul c b m)) := by
    rcases hsp with ⟨-, h'⟩ | h
    · rw [h', sub_zero]; exact onGrid_val A.fa
    · have k := abs_le.1 h
      have k2 := abs_le.1 ep
      have t : (1.28 : ℝ) / 2 ^ 52 * val a + val a / 2 ^ 400 ≤ 0.01 * val a := by
        have : (1.28 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 0.01 := by norm_num
        have := mul_le_mul_of_nonneg_right this a0.le; linarith only [this]
      have := onGrid_roundAtM .nearest (val a - val (ExecFloat.Binary.mul c b m))
      rwa [show Model.roundAt fmt (val a - val (ExecFloat.Binary.mul c b m)) .nearest = _ from
        sterbenz (onGrid_val A.fa) (onGrid_val fp) (by linarith only [k.2, k2.1, t, tη, k.1])
          (by linarith only [k.1, k2.2, t, tη])] at this
  generalize ExecFloat.Binary.fma c b (-(ExecFloat.Binary.mul c b m)) m = e at *
  generalize ExecFloat.Binary.mul c b m = p at *
  have hna : |val a - val c * val b| ≤ val a := by
    rcases hsp with ⟨h, -⟩ | h
    · rw [h, zero_mul, sub_zero, abs_of_pos a0]
    · linarith only [h, a0]
  have hap : |val a - val p| ≤ 2 := by
    have : val a - val p = (val a - val c * val b) + val e := by rw [ve]; ring
    rw [this]
    have k := abs_add_le (val a - val c * val b) (val e)
    have t : (1.3 : ℝ) / 2 ^ 52 * val a ≤ 1 * 1 := mul_le_mul (by norm_num) a1 a0.le (by norm_num)
    linarith only [k, hna, he, t, a1]
  obtain ⟨fnh, vnh⟩ := subM_exact m A.fa fp (sz (hap.trans (by norm_num))) gnh
  generalize ExecFloat.Binary.sub a p m = nh at *
  have bnh : |val nh| ≤ 2 := by rw [vnh]; exact hap
  have hn : val nh - val e = val a - val c * val b := by rw [vnh, ve]; ring
  -- the denominator
  obtain ⟨fdh, edh, bdh⟩ := am_fmaM m A.fc A.fa A.fb bc ba bb (by norm_num)
  have vdh := (fmaM_val m A.fc A.fa A.fb (sz (by
    rw [abs_of_nonneg (by linarith only [ca0, hb])]; exact le_trans (by linarith only [cab, hb2] : _ ≤ (2 : ℝ)) (by norm_num)))).2
  have dhB := roundAtM_between m (onGrid_val A.fb) (onGrid_two_mul (onGrid_val A.fb))
    (z := val c * val a + val b) (by linarith only [ca0]) (by linarith only [cab])
  rw [← vdh] at dhB
  have hd1 : 1 / 2 ≤ val c * val a + val b := by linarith only [ca0, hb1]
  have hd2 : val c * val a + val b ≤ 2 := by linarith only [cab, hb2]
  rw [abs_of_nonneg (show 0 ≤ val c * val a + val b by linarith only [hd1])] at edh
  generalize ExecFloat.Binary.fma c a b m = dh at *
  have gbs := onGrid_roundAtM .nearest (val b - val dh)
  rw [show Model.roundAt fmt (val b - val dh) .nearest = _ from
    sterbenz (onGrid_val A.fb) (onGrid_val fdh) (by linarith only [dhB.1, hb]) dhB.2] at gbs
  have hbs : |val b - val dh| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [dhB.1, dhB.2, hb2, hb]
  obtain ⟨fbs, vbs⟩ := subM_exact m A.fb fdh (sz (hbs.trans (by norm_num))) gbs
  have bbs : |val (ExecFloat.Binary.sub b dh m)| ≤ 1 := by rw [vbs]; exact hbs
  obtain ⟨fdl, edl, bdl⟩ := am_fmaM m A.fc A.fa fbs bc ba bbs (by norm_num)
  rw [vbs, show val c * val a + (val b - val dh) = val c * val a + val b - val dh by ring] at edl
  generalize ExecFloat.Binary.fma c a (ExecFloat.Binary.sub b dh m) m = dl at *
  have gmul : ∀ x : Binary64, Fin64 x → |val x| ≤ 2 ^ 10 → Fin64 (ExecFloat.Binary.mul g x m) ∧
      val (ExecFloat.Binary.mul g x m) = val g * val x := by
    intro x fx hx
    refine mulM_exact m A.fg fx (sz (by rw [abs_mul, A.g1, one_mul]; exact hx.trans (by norm_num))) ?_
    have g1 := A.g1
    rcases abs_cases (val g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g1
    · rw [g1, one_mul]; exact onGrid_val fx
    · rw [show val g = -1 by linarith only [g1], neg_one_mul]; exact onGrid_neg (onGrid_val fx)
  obtain ⟨fD, vD⟩ := gmul dh fdh (bdh.trans (by norm_num))
  obtain ⟨fDl, vDl⟩ := gmul dl fdl (bdl.trans (by norm_num))
  generalize ExecFloat.Binary.mul g dh m = D at *
  generalize ExecFloat.Binary.mul g dl m = Dl at *
  have hdh0 : 0 < val dh := by linarith only [dhB.1, hb]
  have g0 : val g ≠ 0 := by intro h; have := A.g1; rw [h, abs_zero] at this; norm_num at this
  have D0 : val D ≠ 0 := by rw [vD]; exact mul_ne_zero g0 hdh0.ne'
  obtain ⟨f1, v1⟩ := wOne64_spec
  have b1D : |val (d64 wOne64) / val D| ≤ 2 := by
    rw [v1, vD, abs_div, abs_one, abs_mul, A.g1, one_mul, abs_of_pos hdh0, div_le_iff₀ hdh0]
    linarith only [dhB.1, hb1]
  obtain ⟨fR, eR⟩ := divM_err m f1 fD D0 (sz (b1D.trans (by norm_num)))
  have eR := am_weaken eR
  have bR : |val (ExecFloat.Binary.div (d64 wOne64) D m)| ≤ 3 := by
    have := abs_le_of_sub eR
    have t : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, b1D, t]
  rw [v1, vD] at eR
  generalize ExecFloat.Binary.div (d64 wOne64) D m = R at *
  obtain ⟨fz, ez, bz⟩ := am_mulM m fnh fR bnh bR (by norm_num)
  generalize ExecFloat.Binary.mul nh R m = z at *
  have fnz := neg_fin fz
  have bnz : |val (-z)| ≤ 13 := by rw [val_neg fz, abs_neg]; exact bz.trans (by norm_num)
  have bD : |val D| ≤ 5 := by
    rw [vD, abs_mul, A.g1, one_mul]; exact bdh.trans (by norm_num)
  have bDl : |val Dl| ≤ 5 := by
    rw [vDl, abs_mul, A.g1, one_mul]; exact bdl.trans (by norm_num)
  obtain ⟨fr0, e0, br0⟩ := am_fmaM m fnz fD fnh bnz bD bnh (by norm_num)
  rw [val_neg fz, vD] at e0
  generalize ExecFloat.Binary.fma (-z) D nh m = r0 at *
  have be : |val e| ≤ 1 := by
    have t : (1.3 : ℝ) / 2 ^ 52 * val a ≤ 1 * 1 := mul_le_mul (by norm_num) a1 a0.le (by norm_num)
    linarith only [he, t]
  obtain ⟨fr1, vr1⟩ := subM_spec m fr0 fe (sz (by
    have := abs_sub (val r0) (val e)
    have t : (2 : ℝ) * (13 * 5 + 2) + 1 + 1 ≤ 2 ^ 64 := by norm_num
    linarith only [this, br0, be, t]))
  have e1 := am_weaken (roundAtM_err m (val r0 - val e))
  rw [← vr1] at e1
  have br1 : |val (ExecFloat.Binary.sub r0 e m)| ≤ 300 := by
    have k := abs_le_of_sub e1
    have := abs_sub (val r0) (val e)
    have t : (136 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [k, this, br0, be, t]
  generalize ExecFloat.Binary.sub r0 e m = r1 at *
  obtain ⟨fr, e2, -⟩ := am_fmaM m fnz fDl fr1 bnz bDl br1 (by norm_num)
  rw [val_neg fz, vDl] at e2
  generalize ExecFloat.Binary.fma (-z) Dl r1 m = r at *
  obtain ⟨k1, k2, k3, k4⟩ := kmq_real a0.le hd1 hd2 A.g1 hn he hna tη edh edl eR ez e0 e1 e2
  have eH : H = (val a - val c * val b) / (val c * val a + val b) := A.eH
  rw [← eH] at k1 k2
  refine ⟨fz, fR, fr, k1, k2, k3, bR.trans (by norm_num), ?_⟩
  exact k4.trans ((div_le_self a0.le (by norm_num)).trans a1)

end Mathri.Atan2.Row
