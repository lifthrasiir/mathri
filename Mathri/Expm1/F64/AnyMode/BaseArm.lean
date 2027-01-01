/-
The polynomial path of a base (`Mathri.Expm1.bxArm`) is `e^(x·λ) - 1` as a double-double with its
width (`bxArm_spec`), in any mode, for `2^-56 ≤ |x| < T`.
-/
module

public import Mathri.Expm1.F64.AnyMode.BaseTiny
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Expm1.F64.Poly
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem rm2 {m : Mode} {r z Z : ℝ} (h : r = Model.roundAt fmt z m) (hz : |z| ≤ Z) :
    |r - z| ≤ Z / 2 ^ 52 + 1 / 2 ^ 1000 := by
  have h1 := roundAtM_err m z
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  rw [← h, h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring] at h1
  exact h1.trans (add_le_add (div_le_div_of_nonneg_right hz (by positivity)) hη)

/-- What the endings need of `(s, l, w)` for the value `V`. -/
structure DDOK (p : Binary64 × Binary64 × Binary64) (V δ : ℝ) : Prop where
  fs : Fin64 p.1
  fl : Fin64 p.2.1
  fw : Fin64 p.2.2
  s_ge : 1 / 2 ^ 70 ≤ |val p.1|
  s_le : |val p.1| ≤ 1
  l_le : |val p.2.1| ≤ |val p.1| / 4
  w_le : |val p.2.2| ≤ 1
  V_ge : 1 / 2 ^ 70 ≤ |V|
  err : |val p.1 + val p.2.1 - V| ≤ δ
  fix_err : δ ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |V|
  zw_err : δ + (|val p.2.1| + val p.2.2) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val p.2.2

/-! ## The polynomial path -/

/-- The error of the path at `|yh| = a`. -/
noncomputable def bxD (a : ℝ) : ℝ := polyD a + a ^ 3 / 2 ^ 52 + a / 2 ^ 97

private theorem wP96_spec : Fin64 (d64 wP96) ∧ val (d64 wP96) = 1 / 2 ^ 96 := by
  obtain ⟨f, v⟩ := of_decodes (w := wP96) (q := 1 / 2 ^ 96) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The pieces of `bxArm` above `polyArm`. -/
private theorem arm_ops (m : Mode) {s l w yh yl : Binary64} {a Y : ℝ}
    (fs : Fin64 s) (fl : Fin64 l) (fw : Fin64 w) (fyh : Fin64 yh) (fyl : Fin64 yl)
    (hY : val yh = Y) (ha : |Y| = a) (ha0 : 1 / 2 ^ 60 ≤ a) (ha1 : a ≤ 1 / 16)
    (hs1 : |val s| ≤ 1 / 10) (hl : |val l| ≤ a ^ 3 / 4 + a / 2 ^ 50)
    (hyl : |val yl| ≤ a / 2 ^ 48)
    (hwlo : a ^ 3 * (2 - 1 / 2 ^ 40) / 2 ^ 52 + a * (8 - 1 / 2 ^ 40) / 2 ^ 104 ≤ val w)
    (hwhi : val w ≤ 1 / 4) :
    let c := ExecFloat.Binary.fma yl s yl m
    let l' := ExecFloat.Binary.add l c m
    let w' := ExecFloat.Binary.add (ExecFloat.Binary.add w w m)
      (ExecFloat.Binary.mul (emAbs yh) (d64 wP96) m) m
    Fin64 l' ∧ Fin64 w' ∧ |val c - (val yl * val s + val yl)| ≤ a / 2 ^ 99 ∧
      |val l' - (val l + val c)| ≤ a ^ 3 / 2 ^ 53 + a / 2 ^ 99 ∧
      |val l'| ≤ a ^ 3 / 3 + a / 2 ^ 46 ∧ |val w'| ≤ 1 ∧
      ((a ^ 3 * (2 - 1 / 2 ^ 40) / 2 ^ 52 + a * (8 - 1 / 2 ^ 40) / 2 ^ 104) * 2 + a / 2 ^ 96) *
        (1 - 1 / 2 ^ 48) ≤ val w' := by
  intro c l' w'
  have hpos : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have big : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h30 : 0 ≤ a ^ 3 := by positivity
  have h3 : a ^ 3 ≤ a / 256 := by
    have h2 : a ^ 2 ≤ 1 / 256 := by
      have := pow_le_pow_left₀ hpos.le ha1 2
      linarith only [this]
    have := mul_le_mul_of_nonneg_left h2 hpos.le
    rw [show a * a ^ 2 = a ^ 3 by ring] at this
    linarith only [this]
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 300 := by
    have := div_le_div_of_nonneg_right ha0 (by positivity : (0 : ℝ) ≤ 2 ^ 300)
    refine le_trans ?_ this
    rw [div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `c`
  have hc : |val yl * val s + val yl| ≤ a * (11 / 10) / 2 ^ 48 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hyl hs1 (abs_nonneg _) (by positivity)
    linarith only [this, hyl]
  obtain ⟨fc, vc⟩ := fmaM_val m fyl fs fyl (by linarith only [hc, ha1, big, hpos])
  have ec := rm2 vc hc
  have ac : |val c| ≤ a * (12 / 10) / 2 ^ 48 := by
    have := abs_le_of_sub ec
    linarith only [this, hc, tiny, hpos]
  have ec' : |val c - (val yl * val s + val yl)| ≤ a / 2 ^ 99 :=
    ec.trans (by linarith only [tiny, hpos])
  -- `l'`
  have hlc : |val l + val c| ≤ a ^ 3 / 4 + a * 3 / 2 ^ 49 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hl, ac, hpos]
  obtain ⟨fL, vL⟩ := addM_spec m fl fc (by linarith only [hlc, h3, ha1, big, hpos])
  have eL := rm2 vL hlc
  have eL' : |val l' - (val l + val c)| ≤ a ^ 3 / 2 ^ 53 + a / 2 ^ 99 :=
    eL.trans (by linarith only [tiny, hpos, h30])
  have al : |val l'| ≤ a ^ 3 / 3 + a / 2 ^ 46 := by
    have := abs_le_of_sub eL'
    linarith only [this, hlc, h30, hpos]
  -- `w'`
  have hw0 : 0 ≤ val w := by
    refine le_trans ?_ hwlo
    have e1 : (0 : ℝ) ≤ a ^ 3 * (2 - 1 / 2 ^ 40) / 2 ^ 52 :=
      div_nonneg (mul_nonneg h30 (by norm_num)) (by positivity)
    have e2 : (0 : ℝ) ≤ a * (8 - 1 / 2 ^ 40) / 2 ^ 104 :=
      div_nonneg (mul_nonneg hpos.le (by norm_num)) (by positivity)
    linarith only [e1, e2]
  have h2w : |val w + val w| = 2 * val w := by rw [abs_of_nonneg (by linarith only [hw0])]; ring
  obtain ⟨fd, vd⟩ := addM_spec m fw fw (by rw [h2w]; linarith only [hwhi, big])
  have ed := rm2 vd h2w.le
  set d := ExecFloat.Binary.add w w m with hd
  have fA : Fin64 (emAbs yh) := by rw [emAbs_eq]; exact abs_fin fyh
  have vA : val (emAbs yh) = a := by rw [emAbs_eq, val_abs fyh, hY, ha]
  obtain ⟨fp, vp⟩ := wP96_spec
  have hap : |val (emAbs yh) * val (d64 wP96)| = a / 2 ^ 96 := by
    rw [vA, vp, abs_of_nonneg (mul_nonneg hpos.le (by positivity))]; ring
  obtain ⟨fe, ve⟩ := mulM_spec m fA fp (by rw [hap]; linarith only [ha1, big, hpos])
  have ee := rm2 ve hap.le
  rw [vA, vp, show a * (1 / 2 ^ 96) = a / 2 ^ 96 by ring] at ee
  set e := ExecFloat.Binary.mul (emAbs yh) (d64 wP96) m with he
  have dlo : 2 * val w * (1 - 1 / 2 ^ 52) - 1 / 2 ^ 1000 ≤ val d := by
    have := (abs_le.1 ed).1
    linarith only [this]
  have dhi : val d ≤ 2 * val w * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
    have := (abs_le.1 ed).2
    linarith only [this]
  have elo : a / 2 ^ 96 * (1 - 1 / 2 ^ 52) - 1 / 2 ^ 1000 ≤ val e := by
    have := (abs_le.1 ee).1
    linarith only [this]
  have ehi : val e ≤ a / 2 ^ 96 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
    have := (abs_le.1 ee).2
    linarith only [this]
  have small : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    exact le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hde : |val d + val e| ≤ 6 / 10 := by
    rw [abs_le]
    constructor <;> linarith only [dlo, dhi, elo, ehi, hw0, hwhi, ha1, hpos, small]
  obtain ⟨fW, vW⟩ := addM_spec m fd fe (by linarith only [hde, big])
  have eW := rm2 vW (le_refl |val d + val e|)
  have aw : |val w'| ≤ 1 := by
    have := abs_le_of_sub eW
    linarith only [this, hde, small]
  refine ⟨fL, fW, ec', eL', al, aw, ?_⟩
  have hde0 : 0 ≤ val d + val e := by
    have a1 : (1 : ℝ) / 2 ^ 1000 * 2 ≤ a / 2 ^ 96 * (1 - 1 / 2 ^ 52) := by
      linarith only [tiny, hpos]
    linarith only [dlo, elo, hw0, a1]
  rw [abs_of_nonneg hde0] at eW
  have low := (abs_le.1 eW).1
  linarith only [low, dlo, elo, hwlo, h30, hpos, tiny,
    show (0 : ℝ) ≤ a * (8 - 1 / 2 ^ 40) / 2 ^ 104 from
      div_nonneg (mul_nonneg hpos.le (by norm_num)) (by positivity)]

/-- The polynomial path at a double-double: `(s, l, w)`. -/
noncomputable def ddArm (m : Mode) (yh yl : Binary64) : Binary64 × Binary64 × Binary64 :=
  let p := polyArm m yh
  (p.1, ExecFloat.Binary.add p.2.1 (ExecFloat.Binary.fma yl p.1 yl m) m,
    ExecFloat.Binary.add (ExecFloat.Binary.add p.2.2 p.2.2 m)
      (ExecFloat.Binary.mul (emAbs yh) (d64 wP96) m) m)

/-- **The polynomial path at a double-double** `yh + yl` close to `t`. -/
theorem ddArm_spec (m : Mode) {yh yl : Binary64} {t : ℝ} (fh : Fin64 yh) (fL : Fin64 yl)
    (ha0 : 1 / 2 ^ 60 ≤ |val yh|) (ha1 : |val yh| ≤ 1 / 16) (ylY : |val yl| ≤ |val yh| / 2 ^ 48)
    (aτ : |t - val yh| ≤ |val yh| / 2 ^ 48) (aτyl : |t - val yh - val yl| ≤ |val yh| / 2 ^ 100) :
    ∃ δ, δ ≤ |val yh| / 2 ^ 58 ∧ DDOK (ddArm m yh yl) (Real.exp t - 1) δ := by
  set Y := val yh with hY
  set a := |Y| with had
  have apos : 0 < a := lt_of_lt_of_le (by positivity) ha0
  have H := poly_spec m fh (by exact ha0) (by exact ha1)
  rw [← hY] at H
  set p := polyArm m yh with hp
  have h30 : 0 ≤ a ^ 3 := by positivity
  have h2 : a ^ 2 ≤ a / 16 := by
    have := mul_le_mul_of_nonneg_left ha1 apos.le
    rw [sq]; linarith only [this]
  have h3 : a ^ 3 ≤ a / 256 := by
    have := mul_le_mul_of_nonneg_left ha1 (sq_nonneg a)
    rw [show a ^ 2 * a = a ^ 3 by ring] at this
    linarith only [this, h2]
  have hpd : polyD a ≤ a / 2 ^ 58 := by
    have h190 : (1 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 130 := by
      have h := div_le_div_of_nonneg_right ha0 (by positivity : (0 : ℝ) ≤ 2 ^ 130)
      rw [div_div, ← pow_add] at h
      exact h
    unfold polyD
    linarith only [h3, h190, apos]
  have eY := Real.abs_exp_sub_one_sub_id_le (x := Y) (by rw [← had]; linarith only [ha1])
  rw [← sq_abs, ← had] at eY
  have aeY : |Real.exp Y - 1| ≤ a * (17 / 16) := by
    have := abs_le_of_sub eY
    rw [← had] at this
    linarith only [this, h2]
  have aeY' : a / 2 ≤ |Real.exp Y - 1| := by simpa only [← had] using H.V_ge
  have serr : |val p.1 - (Real.exp Y - 1)| ≤ a ^ 3 / 4 + a / 2 ^ 50 + a / 2 ^ 58 := by
    have e : val p.1 - (Real.exp Y - 1) = (val p.1 + val p.2.1 - (Real.exp Y - 1)) - val p.2.1 := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := H.l_le'
    rw [← had] at this
    have he := H.err.trans hpd
    linarith only [this, he]
  have s10 : |val p.1| ≤ 1 / 10 := by
    have := abs_le_of_sub serr
    linarith only [this, aeY, ha1, h3, apos]
  have wge := H.w_ge
  rw [← had] at wge
  have whi : val p.2.2 ≤ 1 / 4 := (le_abs_self _).trans H.w_le
  obtain ⟨fl', fw', ec, el', al, aw, wlo⟩ := arm_ops m (yh := yh) (yl := yl) (a := a) (Y := Y)
    H.fs H.fl H.fw fh fL hY.symm had.symm ha0 ha1 s10 (by simpa only [← had] using H.l_le')
    ylY wge whi
  set c := ExecFloat.Binary.fma yl p.1 yl m with hc
  set l' := ExecFloat.Binary.add p.2.1 c m with hl'
  set w' := ExecFloat.Binary.add (ExecFloat.Binary.add p.2.2 p.2.2 m)
    (ExecFloat.Binary.mul (emAbs yh) (d64 wP96) m) m with hw'
  have key : ddArm m yh yl = (p.1, l', w') := rfl
  set V := Real.exp t - 1 with hVd
  -- the value
  set τ := t - Y with hτ
  have aE : |Real.exp Y| ≤ 11 / 10 := by
    have e : Real.exp Y = (Real.exp Y - 1) + 1 := by ring
    have := abs_add_le (Real.exp Y - 1) 1
    rw [← e, abs_one] at this
    linarith only [this, aeY, ha1]
  have τ1 : |τ| ≤ 1 := by
    refine aτ.trans ?_
    have : a / 2 ^ 48 ≤ a := div_le_self apos.le (one_le_pow₀ (by norm_num))
    linarith only [this, ha1]
  have eτ := Real.abs_exp_sub_one_sub_id_le τ1
  have τ2 : τ ^ 2 ≤ a / 2 ^ 100 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) aτ 2).trans ?_
    have := mul_le_mul_of_nonneg_left ha1 (div_nonneg apos.le (by positivity : (0 : ℝ) ≤ 2 ^ 96))
    rw [show (a / 2 ^ 48) ^ 2 = a / 2 ^ 96 * a by ring]
    linarith only [this, apos]
  have eV : V - (Real.exp Y - 1) - (val yl * val p.1 + val yl) =
      Real.exp Y * (Real.exp τ - 1 - τ) + Real.exp Y * (τ - val yl) +
        val yl * (Real.exp Y - 1 - val p.1) := by
    have : Real.exp t = Real.exp Y * Real.exp τ := by
      rw [← Real.exp_add, hτ, add_sub_cancel]
    rw [hVd, this]; ring
  have kV : |V - (Real.exp Y - 1) - (val yl * val p.1 + val yl)| ≤ a / 2 ^ 98 + a ^ 3 / 2 ^ 53 := by
    rw [eV]
    have k1 : |Real.exp Y * (Real.exp τ - 1 - τ)| ≤ 11 / 10 * (a / 2 ^ 100) := by
      rw [abs_mul]
      exact mul_le_mul aE (eτ.trans τ2) (abs_nonneg _) (by norm_num)
    have k2 : |Real.exp Y * (τ - val yl)| ≤ 11 / 10 * (a / 2 ^ 100) := by
      rw [abs_mul]; exact mul_le_mul aE aτyl (abs_nonneg _) (by norm_num)
    have serr' : |Real.exp Y - 1 - val p.1| ≤ a ^ 3 / 4 + a / 2 ^ 49 := by
      rw [abs_sub_comm]
      refine serr.trans ?_
      linarith only [apos]
    have k3 : |val yl * (Real.exp Y - 1 - val p.1)| ≤
        a / 2 ^ 48 * (a ^ 3 / 4 + a / 2 ^ 49) := by
      rw [abs_mul]; exact mul_le_mul ylY serr' (abs_nonneg _) (by positivity)
    have a4 : a * a ^ 3 ≤ 1 / 16 * a ^ 3 := mul_le_mul_of_nonneg_right ha1 h30
    have a2 : a * a ≤ 1 / 16 * a := mul_le_mul_of_nonneg_right ha1 apos.le
    have k3' : |val yl * (Real.exp Y - 1 - val p.1)| ≤ a ^ 3 / 2 ^ 53 + a / 2 ^ 101 := by
      refine k3.trans ?_
      rw [show a / 2 ^ 48 * (a ^ 3 / 4 + a / 2 ^ 49) = a * a ^ 3 / 2 ^ 50 + a * a / 2 ^ 97 by ring]
      linarith only [a4, a2, h30, apos]
    have t0 := abs_add_le (Real.exp Y * (Real.exp τ - 1 - τ) + Real.exp Y * (τ - val yl))
      (val yl * (Real.exp Y - 1 - val p.1))
    have t1 := abs_add_le (Real.exp Y * (Real.exp τ - 1 - τ)) (Real.exp Y * (τ - val yl))
    linarith only [t0, t1, k1, k2, k3', apos]
  have herr : |val p.1 + val l' - V| ≤ bxD a := by
    have e : val p.1 + val l' - V = (val p.1 + val p.2.1 - (Real.exp Y - 1)) +
        (val l' - (val p.2.1 + val c)) + (val c - (val yl * val p.1 + val yl)) -
        (V - (Real.exp Y - 1) - (val yl * val p.1 + val yl)) := by ring
    rw [e]
    have t0 := abs_sub ((val p.1 + val p.2.1 - (Real.exp Y - 1)) +
      (val l' - (val p.2.1 + val c)) + (val c - (val yl * val p.1 + val yl)))
      (V - (Real.exp Y - 1) - (val yl * val p.1 + val yl))
    have t1 := abs_add_le ((val p.1 + val p.2.1 - (Real.exp Y - 1)) +
      (val l' - (val p.2.1 + val c))) (val c - (val yl * val p.1 + val yl))
    have t2 := abs_add_le (val p.1 + val p.2.1 - (Real.exp Y - 1)) (val l' - (val p.2.1 + val c))
    have he := H.err
    rw [← had] at he
    unfold bxD
    linarith only [t0, t1, t2, he, el', ec, kV, apos]
  have dV : |V - (Real.exp Y - 1)| ≤ a / 2 ^ 46 := by
    have e : V - (Real.exp Y - 1) =
        (V - (Real.exp Y - 1) - (val yl * val p.1 + val yl)) + val yl * (val p.1 + 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h11 : |val p.1 + 1| ≤ 11 / 10 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_one]; linarith only [s10]
    have := mul_le_mul ylY h11 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at this
    linarith only [this, kV, h3, apos]
  have hV4 : a / 4 ≤ |V| := by
    have h := abs_sub_abs_le_abs_sub (Real.exp Y - 1) V
    rw [abs_sub_comm (Real.exp Y - 1)] at h
    have : a / 2 ^ 46 ≤ a / 4 :=
      div_le_div_of_nonneg_left apos.le (by norm_num) (by norm_num)
    linarith only [h, dV, aeY', this]
  have a68 : 1 / 2 ^ 68 ≤ a := le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) ha0
  have dle : bxD a ≤ a * (1 / 2 ^ 58) := by
    have h2' : a ^ 3 ≤ a / 256 := h3
    have h190 : (1 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 130 := by
      have h := div_le_div_of_nonneg_right ha0 (by positivity : (0 : ℝ) ≤ 2 ^ 130)
      rw [div_div, ← pow_add] at h
      exact h
    unfold bxD polyD
    linarith only [h2', h190, apos]
  have sge : a / 2 ≤ |val p.1| := by simpa only [← had] using H.s_ge
  refine ⟨bxD a, dle.trans (le_of_eq (by ring)), ?_⟩
  rw [key]
  refine ⟨H.fs, fl', fw', ?_, H.s_le, ?_, aw, ?_, herr, ?_, ?_⟩
  · refine le_trans ?_ sge
    have : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 68 / 2 := by norm_num
    linarith only [this, a68]
  · show |val l'| ≤ |val p.1| / 4
    linarith only [al, h3, sge, apos]
  · refine le_trans ?_ hV4
    have : (1 : ℝ) / 2 ^ 70 = 1 / 2 ^ 68 / 4 := by norm_num
    linarith only [this, a68]
  · have := mul_le_mul_of_nonneg_left hV4 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 54 - 1 / 2 ^ 60)
    refine dle.trans (le_trans ?_ this)
    linarith only [apos]
  · show bxD a + (|val l'| + val w') / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w'
    have h190 : (1 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 130 := by
      have h := div_le_div_of_nonneg_right ha0 (by positivity : (0 : ℝ) ≤ 2 ^ 130)
      rw [div_div, ← pow_add] at h
      exact h
    have tiny : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 130 := by
      refine le_trans (le_trans ?_ h190) le_rfl
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h5 := div_le_div_of_nonneg_right al (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    rw [add_div]
    unfold bxD polyD
    linarith only [h5, wlo, h30, apos, h190, tiny]

/-- **The polynomial path** of a base, for `2^-56 ≤ |x| < T`. -/
theorem bxArm_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : 1 / 2 ^ 56 ≤ |val x|) (h1 : |val x| < T) :
    ∃ δ, DDOK (bxArm B m x) (Real.exp (val x * lam) - 1) δ := by
  set X := val x with hXd
  have hX : 0 < |X| := lt_of_lt_of_le (by positivity) h0
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  have hTl : T * lam ≤ 1 / 16 := hB.poly_hi.trans (by norm_num)
  have hT1 : T ≤ 1 := by
    by_contra h
    have := mul_le_mul (le_of_lt (not_le.1 h)) hB.lam_lo (by norm_num)
      (le_trans (by norm_num) (le_of_lt (not_le.1 h)))
    linarith only [this, hTl]
  have h500 : 1 / 2 ^ 500 ≤ |X| :=
    le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
      (by norm_num))) h0
  obtain ⟨fh, fL, e1, e2, el⟩ := dd_spec hB m hx h500
    (le_trans (h1.le.trans hT1) (one_le_pow₀ (by norm_num)))
  rw [← hXd] at e1 e2 el
  set yh := bxH B m x with hyh
  set yl := bxL B m x with hyl
  set Y := val yh with hY
  set a := |Y| with had
  set t := X * lam with htd
  have atx : |t| = |X| * lam := by rw [htd, abs_mul, abs_of_pos hlam0]
  have tlo : |X| * (69 / 100) ≤ |t| := by
    rw [atx]; exact mul_le_mul_of_nonneg_left hB.lam_lo hX.le
  have thi : |t| ≤ T * lam := by rw [atx]; exact mul_le_mul_of_nonneg_right h1.le hlam0.le
  have thi' : |t| ≤ |X| * (231 / 100) := by
    rw [atx]; exact mul_le_mul_of_nonneg_left hB.lam_hi hX.le
  have alo : |X| * (68 / 100) ≤ a := by
    have := abs_sub_abs_le_abs_sub t Y
    rw [abs_sub_comm t, ← had] at this
    linarith only [this, e2, tlo, hX]
  have apos : 0 < a := lt_of_lt_of_le (mul_pos hX (by norm_num)) alo
  have ha0 : 1 / 2 ^ 60 ≤ a := by
    refine le_trans ?_ alo
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h0 (by norm_num))
    norm_num
  have ha1 : a ≤ 1 / 16 := by
    have h5 := abs_sub_abs_le_abs_sub Y t
    rw [← had] at h5
    have h6 : |X| ≤ 1 / 16 * 2 := by
      have := mul_le_mul_of_nonneg_left hB.lam_lo hX.le
      rw [← atx] at this
      linarith only [this, thi, hTl]
    linarith only [h5, e2, thi, hB.poly_hi, h6]
  have xa : |X| ≤ a * (148 / 100) := by linarith only [alo, apos]
  have ylY : |val yl| ≤ a / 2 ^ 48 := by
    refine el.trans ?_
    have := mul_le_mul_of_nonneg_right xa (by positivity : (0 : ℝ) ≤ 8 / 2 ^ 52)
    linarith only [this, apos]
  obtain ⟨δ, -, H⟩ := ddArm_spec m (t := t) fh fL ha0 ha1 ylY (by
    rw [abs_sub_comm]
    refine e2.trans ?_
    have := mul_le_mul_of_nonneg_right xa (by positivity : (0 : ℝ) ≤ 7 / 2 ^ 52)
    linarith only [this, apos]) (by
    rw [show t - val yh - val yl = -(Y + val yl - t) by rw [hY]; ring, abs_neg]
    refine e1.trans ?_
    have := div_le_div_of_nonneg_right xa (by positivity : (0 : ℝ) ≤ 2 ^ 101)
    linarith only [this, apos])
  exact ⟨δ, H⟩

end Mathri.Expm1
