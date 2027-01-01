/-
The quotient of the every-mode first stage of the binary64 `atan2` (`zmQuot`): `z + R·r` is
`σ·(a - t·b)/(t·a + b)` within `a/2^95` (`zm_quot`), by `Mathri.Atan2.Row.kmq_real`.
-/
module

public import Mathri.Atan2.F64.AnyMode.ZFn
import Mathri.Atan2.Row.KerMReal
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The quotient of the kernel.** -/
theorem zm_quot {σ : ℝ} {t as bs a b : Binary64} (m : Mode) (hσ : σ = 1 ∨ σ = -1) (ft : Fin64 t) (fas : Fin64 as)
    (fbs : Fin64 bs) (fa : Fin64 a) (fb : Fin64 b) (va : val as = σ * val a) (vb : val bs = σ * val b)
    (ab : val a ≤ val b) (gt : Mathri.NoFma.IsMul (-24) (val t)) (c0 : 0 ≤ val t) (c1 : val t ≤ 1)
    (hsp0 : val t = 0 ∨ |val a - val t * val b| ≤ 0.28 * val a)
    (hq : 1 / 2 ^ 60 ≤ val a / val b) (hb1 : 1 / 2 ≤ val b) (hb2 : val b ≤ 1) :
    Fin64 (zmQuot m t as bs a b).1 ∧ Fin64 (zmQuot m t as bs a b).2.1 ∧ Fin64 (zmQuot m t as bs a b).2.2 ∧
      |val (zmQuot m t as bs a b).1 + val (zmQuot m t as bs a b).2.1 * val (zmQuot m t as bs a b).2.2 -
        σ * ((val a - val t * val b) / (val t * val a + val b))| ≤ val a / 2 ^ 95 ∧
      |val (zmQuot m t as bs a b).1 - σ * ((val a - val t * val b) / (val t * val a + val b))| ≤
        4.3 / 2 ^ 52 * |(val a - val t * val b) / (val t * val a + val b)| + 3 / 2 ^ 52 * val a ∧
      |val (zmQuot m t as bs a b).2.1 * val (zmQuot m t as bs a b).2.2| ≤ val a / 2 ^ 47 ∧
      |val (zmQuot m t as bs a b).2.1| ≤ 9 ∧ |val (zmQuot m t as bs a b).2.2| ≤ 1 := by
  have hb : 0 < val b := by linarith only [hb1]
  have a59 : 1 / 2 ^ 61 ≤ val a := by
    have := (le_div_iff₀ hb).1 hq
    have k := mul_le_mul_of_nonneg_left hb1 (show (0 : ℝ) ≤ 1 / 2 ^ 60 by positivity)
    refine le_trans ?_ (k.trans this); norm_num
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a59
  have a1 : val a ≤ 1 := ab.trans hb2
  have ba : |val a| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bb : |val b| ≤ 1 := by rw [abs_of_pos hb]; exact hb2
  have bc : |val t| ≤ 1 := by rw [abs_of_nonneg c0]; exact c1
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have sz : ∀ {v : ℝ}, |v| ≤ 2 ^ 64 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans big
  have tη : 1 / 2 ^ 1000 ≤ val a / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right a59 (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    exact le_trans (by norm_num) this
  have cb0 : 0 ≤ val t * val b := mul_nonneg c0 hb.le
  have cb1 : val t * val b ≤ 1 := by have := mul_le_mul c1 hb2 hb.le (by norm_num); linarith only [this]
  have ca0 : 0 ≤ val t * val a := mul_nonneg c0 a0.le
  have cab : val t * val a ≤ val b := by
    have := mul_le_mul c1 ab a0.le (by norm_num); linarith only [this]
  unfold zmQuot
  dsimp only
  -- `p + e = c·b`
  obtain ⟨fp, fe, ve⟩ := twoProdM m ft fb (by rw [abs_of_nonneg cb0]; linarith only [cb1]) (by
    rcases gt.ge with h | h
    · left; rw [h, zero_mul]
    · right
      refine ⟨le_trans ?_ h, by rw [abs_of_pos hb]; exact le_trans (by norm_num) hb1⟩
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; norm_num)
  have vp := (mulM_spec m ft fb (sz (by rw [abs_of_nonneg cb0]; exact cb1.trans (by norm_num)))).2
  have ep := am_weaken (roundAtM_err m (val t * val b))
  rw [← vp, abs_of_nonneg cb0] at ep
  have hsp : val t = 0 ∧ val (ExecFloat.Binary.mul t b m) = 0 ∨
      |val a - val t * val b| ≤ 0.28 * val a := by
    rcases hsp0 with h | h
    · exact .inl ⟨h, by rw [vp, h, zero_mul]; exact roundAtM_of_onGrid m onGrid_zero⟩
    · exact .inr h
  have he : |val (ExecFloat.Binary.fma t b (-(ExecFloat.Binary.mul t b m)) m)| ≤ 1.3 / 2 ^ 52 * val a := by
    rw [ve, abs_sub_comm]
    rcases hsp with ⟨h, h'⟩ | h
    · rw [h', h, zero_mul, sub_zero, abs_zero]; positivity
    · have k := (abs_le.1 h).1
      have tt : val a / 2 ^ 400 ≤ 0.001 / 2 ^ 52 * val a := by
        have : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 52 := by norm_num
        have := mul_le_mul_of_nonneg_right this a0.le; linarith only [this]
      linarith only [ep, k, tη, tt, a0]
  have gnh : OnGrid (val a - val (ExecFloat.Binary.mul t b m)) := by
    rcases hsp with ⟨-, h'⟩ | h
    · rw [h', sub_zero]; exact onGrid_val fa
    · have k := abs_le.1 h
      have k2 := abs_le.1 ep
      have tt : (1.28 : ℝ) / 2 ^ 52 * val a + val a / 2 ^ 400 ≤ 0.01 * val a := by
        have : (1.28 : ℝ) / 2 ^ 52 + 1 / 2 ^ 400 ≤ 0.01 := by norm_num
        have := mul_le_mul_of_nonneg_right this a0.le; linarith only [this]
      have := onGrid_roundAtM .nearest (val a - val (ExecFloat.Binary.mul t b m))
      rwa [show Model.roundAt fmt (val a - val (ExecFloat.Binary.mul t b m)) .nearest = _ from
        sterbenz (onGrid_val fa) (onGrid_val fp) (by linarith only [k.2, k2.1, tt, tη, k.1])
          (by linarith only [k.1, k2.2, tt, tη])] at this
  generalize ExecFloat.Binary.fma t b (-(ExecFloat.Binary.mul t b m)) m = e at *
  generalize ExecFloat.Binary.mul t b m = p at *
  have hna : |val a - val t * val b| ≤ val a := by
    rcases hsp with ⟨h, -⟩ | h
    · rw [h, zero_mul, sub_zero, abs_of_pos a0]
    · linarith only [h, a0]
  have hap : |val a - val p| ≤ 2 := by
    have : val a - val p = (val a - val t * val b) + val e := by rw [ve]; ring
    rw [this]
    have k := abs_add_le (val a - val t * val b) (val e)
    have tt : (1.3 : ℝ) / 2 ^ 52 * val a ≤ 1 * 1 := mul_le_mul (by norm_num) a1 a0.le (by norm_num)
    linarith only [k, hna, he, tt, a1]
  obtain ⟨fnh, vnh⟩ := subM_exact m fa fp (sz (hap.trans (by norm_num))) gnh
  generalize ExecFloat.Binary.sub a p m = nh at *
  have bnh : |val nh| ≤ 2 := by rw [vnh]; exact hap
  have hn : val nh - val e = val a - val t * val b := by rw [vnh, ve]; ring
  -- the denominator
  have sg : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have ss : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have bas : |val as| ≤ 1 := by rw [va, abs_mul, sg, one_mul]; exact ba
  have bbs0 : |val bs| ≤ 1 := by rw [vb, abs_mul, sg, one_mul]; exact bb
  have es : val t * val as + val bs = σ * (val t * val a + val b) := by rw [va, vb]; ring
  have hd1 : 1 / 2 ≤ val t * val a + val b := by linarith only [ca0, hb1]
  have hd2 : val t * val a + val b ≤ 2 := by linarith only [cab, hb2]
  have hda : |σ * (val t * val a + val b)| = val t * val a + val b := by
    rw [abs_mul, sg, one_mul, abs_of_nonneg (by linarith only [hd1])]
  obtain ⟨fD, eD, bD0⟩ := am_fmaM m ft fas fbs bc bas bbs0 (by norm_num)
  have vD := (fmaM_val m ft fas fbs (sz (by rw [es, hda]; exact hd2.trans (by norm_num)))).2
  rw [es] at eD vD
  rw [hda] at eD
  have ogs : ∀ {v : ℝ}, OnGrid v → OnGrid (σ * v) := fun {v} h => by
    rcases hσ with h' | h' <;> rw [h']
    · rwa [one_mul]
    · rw [neg_one_mul]; exact onGrid_neg h
  generalize ExecFloat.Binary.fma t as bs m = D at *
  obtain ⟨dh, hdh⟩ : ∃ dh, dh = σ * val D := ⟨_, rfl⟩
  have vD' : val D = σ * dh := by rw [hdh, ← mul_assoc, ss, one_mul]
  have dhB : val b ≤ dh ∧ dh ≤ 2 * val b := by
    rw [hdh, vD]
    rcases hσ with h | h <;> rw [h]
    · simp only [one_mul]
      exact roundAtM_between m (onGrid_val fb) (onGrid_two_mul (onGrid_val fb)) (by linarith only [ca0])
        (by linarith only [cab])
    · have := roundAtM_between m (onGrid_neg (onGrid_two_mul (onGrid_val fb))) (onGrid_neg (onGrid_val fb))
        (z := -1 * (val t * val a + val b)) (by linarith only [cab]) (by linarith only [ca0])
      constructor <;> linarith only [this.1, this.2]
  have edh : |dh - (val t * val a + val b)| ≤ (val t * val a + val b) / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rwa [vD', ← mul_sub, abs_mul, sg, one_mul] at eD
  have gdh : OnGrid dh := by rw [hdh]; exact ogs (onGrid_val fD)
  have gbs := onGrid_roundAtM .nearest (val b - dh)
  rw [show Model.roundAt fmt (val b - dh) .nearest = _ from
    sterbenz (onGrid_val fb) gdh (by linarith only [dhB.1, hb]) dhB.2] at gbs
  have hbs : |val b - dh| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [dhB.1, dhB.2, hb2, hb]
  have ebs : val bs - val D = σ * (val b - dh) := by rw [vb, vD']; ring
  have hbs' : |val bs - val D| ≤ 1 := by rw [ebs, abs_mul, sg, one_mul]; exact hbs
  obtain ⟨fbs', vbs⟩ := subM_exact m fbs fD (sz (hbs'.trans (by norm_num))) (by rw [ebs]; exact ogs gbs)
  have bbs : |val (ExecFloat.Binary.sub bs D m)| ≤ 1 := by rw [vbs]; exact hbs'
  obtain ⟨fDl, eDl, bDl0⟩ := am_fmaM m ft fas fbs' bc bas bbs (by norm_num)
  rw [vbs, show val t * val as + (val bs - val D) = σ * (val t * val a + val b - dh) by rw [va, vb, vD']; ring] at eDl
  generalize ExecFloat.Binary.fma t as (ExecFloat.Binary.sub bs D m) m = Dl at *
  obtain ⟨dl, hdl⟩ : ∃ dl, dl = σ * val Dl := ⟨_, rfl⟩
  have vDl : val Dl = σ * dl := by rw [hdl, ← mul_assoc, ss, one_mul]
  have edl : |dl - (val t * val a + val b - dh)| ≤ |val t * val a + val b - dh| / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rwa [vDl, ← mul_sub, abs_mul, sg, one_mul, abs_mul, sg, one_mul] at eDl
  have hdh0 : 0 < dh := by linarith only [dhB.1, hb]
  have g0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have D0 : val D ≠ 0 := by rw [vD']; exact mul_ne_zero g0 hdh0.ne'
  obtain ⟨f1, v1⟩ := wOne64_spec
  have b1D : |val (d64 wOne64) / val D| ≤ 2 := by
    rw [v1, vD', abs_div, abs_one, abs_mul, sg, one_mul, abs_of_pos hdh0, div_le_iff₀ hdh0]
    linarith only [dhB.1, hb1]
  obtain ⟨fR, eR⟩ := divM_err m f1 fD D0 (sz (b1D.trans (by norm_num)))
  have eR := am_weaken eR
  have bR : |val (ExecFloat.Binary.div (d64 wOne64) D m)| ≤ 3 := by
    have := abs_le_of_sub eR
    have tt : (2 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [this, b1D, tt]
  rw [v1, vD'] at eR
  generalize ExecFloat.Binary.div (d64 wOne64) D m = R at *
  obtain ⟨fz, ez, bz⟩ := am_mulM m fnh fR bnh bR (by norm_num)
  generalize ExecFloat.Binary.mul nh R m = z at *
  have fnz := neg_fin fz
  have bnz : |val (-z)| ≤ 13 := by rw [val_neg fz, abs_neg]; exact bz.trans (by norm_num)
  have bD : |val D| ≤ 5 := by
    exact bD0.trans (by norm_num)
  have bDl : |val Dl| ≤ 5 := by
    exact bDl0.trans (by norm_num)
  obtain ⟨fr0, e0, br0⟩ := am_fmaM m fnz fD fnh bnz bD bnh (by norm_num)
  rw [val_neg fz, vD'] at e0
  generalize ExecFloat.Binary.fma (-z) D nh m = r0 at *
  have be : |val e| ≤ 1 := by
    have tt : (1.3 : ℝ) / 2 ^ 52 * val a ≤ 1 * 1 := mul_le_mul (by norm_num) a1 a0.le (by norm_num)
    linarith only [he, tt]
  obtain ⟨fr1, vr1⟩ := subM_spec m fr0 fe (sz (by
    have := abs_sub (val r0) (val e)
    have tt : (2 : ℝ) * (13 * 5 + 2) + 1 + 1 ≤ 2 ^ 64 := by norm_num
    linarith only [this, br0, be, tt]))
  have e1 := am_weaken (roundAtM_err m (val r0 - val e))
  rw [← vr1] at e1
  have br1 : |val (ExecFloat.Binary.sub r0 e m)| ≤ 300 := by
    have k := abs_le_of_sub e1
    have := abs_sub (val r0) (val e)
    have tt : (136 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 := by norm_num
    linarith only [k, this, br0, be, tt]
  generalize ExecFloat.Binary.sub r0 e m = r1 at *
  obtain ⟨fr, e2, -⟩ := am_fmaM m fnz fDl fr1 bnz bDl br1 (by norm_num)
  rw [val_neg fz, vDl] at e2
  generalize ExecFloat.Binary.fma (-z) Dl r1 m = r at *
  obtain ⟨k1, k2, k3, k4⟩ := Row.kmq_real a0.le hd1 hd2 sg hn he hna tη edh edl eR ez e0 e1 e2
  refine ⟨fz, fR, fr, k1, k2, k3, bR.trans (by norm_num), ?_⟩
  exact k4.trans ((div_le_self a0.le (by norm_num)).trans a1)

end Mathri.Atan2.F64.AnyMode
