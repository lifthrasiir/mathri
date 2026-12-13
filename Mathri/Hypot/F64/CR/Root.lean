/-
The root step of the correctly rounded binary64 `hypot`, on `X ≥ Y` with `2^-480 ≤ Y`,
`X ≤ 2^424` (`Mathri.Hypot.F64.CR.Sq` gives `r2 + e2`):

    th = √r2, rho = RN(th² - r2) (`Mathri.Hypot.F64.CR.Resid`)
    tl = (e2 - rho) / (th + th), eps = th·2^-101
    lo = th + (tl - eps), hi = th + (tl + eps)

`lo` and `hi` round reals `lr ≤ h ≤ hr`, both within `45·2^-106·h` of `h = √(X² + Y²)`
(`root_spec`).
-/
module

public import Mathri.Hypot.F64.CR.Sq
public import Mathri.Hypot.F64.CR.Resid
public import Mathri.Hypot.F64.CR.Err
import Mathri.F64.Scale
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(√r2)`. -/
def rTh (X Y : Binary64) : Binary64 := ExecFloat.Binary.sqrt (sqR X Y)

/-- `tl = (e2 - (th² - r2)) / 2th`. -/
def rTl (nf : Bool) (X Y : Binary64) : Binary64 :=
  (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) / (rTh X Y + rTh X Y)

/-- The word of `2^-101`. -/
def wEps : Nat := 0x39A0000000000000

/-- `th·2^-101`. -/
def rEps (X Y : Binary64) : Binary64 := rTh X Y * ExecFloat.Binary.ofNatBits wEps

/-- The lower end. -/
def rLo (nf : Bool) (X Y : Binary64) : Binary64 := rTh X Y + (rTl nf X Y - rEps X Y)

/-- The upper end. -/
def rHi (nf : Bool) (X Y : Binary64) : Binary64 := rTh X Y + (rTl nf X Y + rEps X Y)

private theorem pow1023_le : (2 : ℝ) ^ (430 : ℤ) ≤ 2 ^ (1023 : ℤ) :=
  zpow_le_zpow_right₀ (by norm_num) (by norm_num)

set_option maxRecDepth 8000 in
/-- `th` and `tl`, and the bounds of `root_err`. -/
theorem root_front (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hY : 2 ^ (-480 : ℤ) ≤ val Y)
    (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ)) :
    Fin64 (rTh X Y) ∧ Fin64 (rTl nf X Y) ∧
      |val (rTh X Y) + val (rTl nf X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        10 / 2 ^ 106 * Real.sqrt (val X ^ 2 + val Y ^ 2) ∧
      |val (rTl nf X Y)| ≤ 211 / 100 / 2 ^ 53 * Real.sqrt (val X ^ 2 + val Y ^ 2) ∧
      |val (rTh X Y) - Real.sqrt (val X ^ 2 + val Y ^ 2)| ≤
        207 / 100 / 2 ^ 53 * Real.sqrt (val X ^ 2 + val Y ^ 2) := by
  obtain ⟨fr, fe, br, bre, be⟩ := sq_spec nf fX fY hY hYX hX
  have hp := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ val Y := hp.le.trans hY
  set S := val X ^ 2 + val Y ^ 2 with hSdef
  set h := Real.sqrt S with hhdef
  -- the ranges of `S` and `h`
  have hS1 : S ≤ 2 ^ (850 : ℤ) := by
    have : val X ^ 2 ≤ (2 : ℝ) ^ (848 : ℤ) := by
      rw [show (848 : ℤ) = 424 + 424 by norm_num, zpow_add₀ (by norm_num), sq]
      exact mul_le_mul hX hX (hY0.trans hYX) (two_zpow_pos _).le
    have hYX2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    calc S = val X ^ 2 + val Y ^ 2 := hSdef
      _ ≤ 2 ^ (848 : ℤ) + 2 ^ (848 : ℤ) := add_le_add this (hYX2.trans this)
      _ = 2 ^ (849 : ℤ) := by rw [show (849 : ℤ) = 848 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
      _ ≤ 2 ^ (850 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hS0 : (2 : ℝ) ^ (-960 : ℤ) ≤ S := by
    have : (2 : ℝ) ^ (-960 : ℤ) = 2 ^ (-480 : ℤ) * 2 ^ (-480 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    have := mul_le_mul hY hY hp.le hY0
    rw [← sq] at this
    linarith only [this, sq_nonneg (val X)]
  have hSp : 0 < S := lt_of_lt_of_le (two_zpow_pos _) hS0
  have hh0 : 0 < h := Real.sqrt_pos.2 hSp
  have hhS : h ^ 2 = S := Real.sq_sqrt hSp.le
  have hh1 : h ≤ 2 ^ (425 : ℤ) := by
    rw [hhdef, show (2 : ℝ) ^ (425 : ℤ) = Real.sqrt (2 ^ (850 : ℤ)) by
      rw [show (850 : ℤ) = 425 * 2 by norm_num, zpow_mul, zpow_two,
        Real.sqrt_mul_self (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt hS1
  have hh2 : (2 : ℝ) ^ (-480 : ℤ) ≤ h := by
    rw [hhdef, show (2 : ℝ) ^ (-480 : ℤ) = Real.sqrt (2 ^ (-960 : ℤ)) by
      rw [show (-960 : ℤ) = -480 * 2 by norm_num, zpow_mul, zpow_two,
        Real.sqrt_mul_self (two_zpow_pos _).le]]
    exact Real.sqrt_le_sqrt hS0
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hηh : η ≤ h / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hh2 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hηS : η ≤ S / 2 ^ 110 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hS0 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 110 = 2 ^ (110 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hC := pow1023_le
  have hC1 : (2 : ℝ) ^ (425 : ℤ) * 8 ≤ 2 ^ (430 : ℤ) := by
    rw [show (430 : ℤ) = 425 + 5 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hC2 : (2 : ℝ) ^ (850 : ℤ) * 16 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 850 + 173 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by
      rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (two_zpow_pos _).le
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  -- `r = r2`, `e = e2`
  set r := val (sqR X Y) with hrdef
  set e := val (sqE nf X Y) with hedef
  have br' := abs_le.1 br
  have be' := abs_le.1 be
  have hr0 : 0 ≤ r := by linarith only [br'.1, hSp]
  -- `a = th = RN(√r)`
  have fa : Fin64 (rTh X Y) := sqrt_fin fr hr0
  have va : val (rTh X Y) = Model.roundAt fmt (Real.sqrt r) := sqrt_val fr hr0
  set s := Real.sqrt r with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0
  have ra := round_err s
  rw [← va, abs_of_nonneg hs0, hu] at ra
  set a := val (rTh X Y) with hadef
  have hsh := sqrt_close hh0 hhS hs0 hs2 br
  have hsh' := abs_le.1 hsh
  have ra' := abs_le.1 ra
  have ha1 : a ≤ 2 * h := by linarith only [ra'.2, hsh'.2, hηh, hh0]
  have ha0 : h / 2 ≤ a := by linarith only [ra'.1, hsh'.1, hsh'.2, hηh, hh0]
  have haa : a * a ≤ 4 * S := by
    rw [← hhS]; nlinarith only [ha1, ha0, hh0]
  -- `ρ = RN(a² - r)`
  obtain ⟨fρ, vρ⟩ := rho_spec nf fa fr hhS hh1 hh2
    (by rw [abs_le]; constructor <;> linarith only [br'.1, br'.2, hSp])
    (by rw [abs_le]; constructor <;> linarith only [ra'.1, ra'.2, hsh'.1, hsh'.2, hηh, hh0])
  have rρ := round_err (a ^ 2 - r)
  rw [← vρ, hu] at rρ
  set ρ := val (rhoF nf (rTh X Y) (sqR X Y)) with hρdef
  -- `d = RN(e - ρ)`
  have hρ0 : |a ^ 2 - r| ≤ 4 * S := by
    rw [abs_le, sq]; constructor <;> linarith only [haa, br'.1, br'.2, hSp, mul_self_nonneg a]
  have rρ' := abs_le.1 rρ
  have hρb : |ρ| ≤ 5 * S := by
    rw [abs_le]
    have hρ0' := abs_le.1 hρ0
    constructor <;> linarith only [rρ'.1, rρ'.2, hρ0, hρ0'.1, hρ0'.2, hηS, hSp, hη0]
  have hρb' := abs_le.1 hρb
  have fd : Fin64 (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) :=
    sub_fin fe fρ (by
      rw [← hedef, ← hρdef, abs_le]
      generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC2 ⊢
      generalize (2 : ℝ) ^ (850 : ℤ) = T at hS1 hC2
      constructor <;> linarith only [be'.1, be'.2, hρb'.1, hρb'.2, hS1, hC2, hSp])
  have vd := sub_val fd
  have rd := round_err (e - ρ)
  rw [← vd, hu] at rd
  set d := val (sqE nf X Y - rhoF nf (rTh X Y) (sqR X Y)) with hddef
  have rd' := abs_le.1 rd
  have hdb : |d| ≤ 7 * S := by
    rw [abs_le]
    have : |e - ρ| ≤ 6 * S := by
      rw [abs_le]; constructor <;> linarith only [be'.1, be'.2, hρb'.1, hρb'.2, hSp]
    have this' := abs_le.1 this
    constructor <;> linarith only [rd'.1, rd'.2, this, this'.1, this'.2, hηS, hSp, hη0]
  -- `2a`, exactly
  have f2a : Fin64 (rTh X Y + rTh X Y) := add_fin fa fa (by
    rw [← hadef, abs_le]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (430 : ℤ) = T at hC hC1
    generalize (2 : ℝ) ^ (425 : ℤ) = Q at hh1 hC1
    constructor <;> linarith only [ha1, ha0, hh0, hh1, hC1, hC])
  have v2a : val (rTh X Y + rTh X Y) = 2 * a := by
    rw [add_exact f2a (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))]; ring
  -- `t = RN(d / 2a)`
  have ha0' : 0 < a := by linarith only [ha0, hh0]
  have hdiv : |d / (2 * a)| ≤ 7 * S / h := by
    rw [abs_div, abs_of_pos (by linarith only [ha0'] : (0 : ℝ) < 2 * a), div_le_div_iff₀ (by
      linarith only [ha0']) hh0]
    have := mul_le_mul_of_nonneg_right hdb hh0.le
    have h2 : 7 * S * h ≤ 7 * S * (2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha0]) (by linarith only [hSp])
    linarith only [this, h2]
  have hSh : S / h = h := by rw [← hhS, sq, mul_div_assoc, div_self hh0.ne', mul_one]
  have hdiv' : |d / (2 * a)| ≤ 7 * h := by
    rw [mul_div_assoc, hSh] at hdiv; exact hdiv
  have ft : Fin64 (rTl nf X Y) := div_fin fd f2a (by rw [v2a]; linarith only [ha0']) (by
    rw [v2a, ← hddef]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (430 : ℤ) = T at hC hC1
    generalize (2 : ℝ) ^ (425 : ℤ) = Q at hh1 hC1
    linarith only [hdiv', hh1, hC1, hC, hh0])
  have vt : val (rTl nf X Y) = Model.roundAt fmt (d / (2 * a)) := by
    rw [rTl, div_val f2a ft, v2a]
  have rt := round_err (d / (2 * a))
  rw [← vt, hu] at rt
  obtain ⟨q1, q2, q3⟩ := root_err hh0 hhS hs0 hs2 hη0 hηh hηS br bre ra rρ rd rt
  exact ⟨fa, ft, q1, q2, q3⟩

set_option maxRecDepth 8000 in
/-- **The interval**: `lo = RN(lr)`, `hi = RN(hr)` with `lr ≤ h ≤ hr`, both within `45·2^-106·h`. -/
theorem root_spec (nf : Bool) {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (hY : 2 ^ (-480 : ℤ) ≤ val Y)
    (hYX : val Y ≤ val X) (hX : val X ≤ 2 ^ (424 : ℤ)) :
    Fin64 (rLo nf X Y) ∧ Fin64 (rHi nf X Y) ∧ ∃ lr hr : ℝ,
      val (rLo nf X Y) = Model.roundAt fmt lr ∧ val (rHi nf X Y) = Model.roundAt fmt hr ∧
      lr ≤ Real.sqrt (val X ^ 2 + val Y ^ 2) ∧ Real.sqrt (val X ^ 2 + val Y ^ 2) ≤ hr ∧
      Real.sqrt (val X ^ 2 + val Y ^ 2) - 45 / 2 ^ 106 * Real.sqrt (val X ^ 2 + val Y ^ 2) ≤ lr ∧
      hr ≤ Real.sqrt (val X ^ 2 + val Y ^ 2) + 45 / 2 ^ 106 * Real.sqrt (val X ^ 2 + val Y ^ 2) := by
  obtain ⟨fa, ft, hat, ht, ha⟩ := root_front nf fX fY hY hYX hX
  have hp := two_zpow_pos (-480 : ℤ)
  have hY0 : 0 ≤ val Y := hp.le.trans hY
  set h := Real.sqrt (val X ^ 2 + val Y ^ 2) with hhdef
  have hYh : val Y ≤ h := by
    rw [hhdef]; refine Real.le_sqrt_of_sq_le ?_; linarith only [sq_nonneg (val X)]
  have hXh : val X ≤ h := by
    rw [hhdef]; refine Real.le_sqrt_of_sq_le ?_; linarith only [sq_nonneg (val Y)]
  have hh2 : (2 : ℝ) ^ (-480 : ℤ) ≤ h := hY.trans hYh
  have hh0 : 0 < h := lt_of_lt_of_le hp hh2
  have hh1 : h ≤ 2 ^ (425 : ℤ) := by
    rw [hhdef, show (2 : ℝ) ^ (425 : ℤ) = Real.sqrt (2 ^ (425 : ℤ) * 2 ^ (425 : ℤ)) from
      (Real.sqrt_mul_self (two_zpow_pos _).le).symm]
    refine Real.sqrt_le_sqrt ?_
    have h1 : val X ^ 2 ≤ 2 ^ (424 : ℤ) * 2 ^ (424 : ℤ) := by
      rw [sq]; exact mul_le_mul hX hX (hY0.trans hYX) (two_zpow_pos _).le
    have h2 : val Y ^ 2 ≤ val X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    have h3 : (2 : ℝ) ^ (425 : ℤ) = 2 * 2 ^ (424 : ℤ) := by
      rw [show (425 : ℤ) = 424 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    rw [h3]
    have := mul_pos (two_zpow_pos (424 : ℤ)) (two_zpow_pos (424 : ℤ))
    calc val X ^ 2 + val Y ^ 2 ≤ 2 ^ (424 : ℤ) * 2 ^ (424 : ℤ) + 2 ^ (424 : ℤ) * 2 ^ (424 : ℤ) :=
          add_le_add h1 (h2.trans h1)
      _ ≤ 2 * 2 ^ (424 : ℤ) * (2 * 2 ^ (424 : ℤ)) := by
        rw [show 2 * (2 : ℝ) ^ (424 : ℤ) * (2 * 2 ^ (424 : ℤ)) = 4 * (2 ^ (424 : ℤ) * 2 ^ (424 : ℤ))
          by ring]
        generalize (2 : ℝ) ^ (424 : ℤ) = P at this ⊢
        linarith only [this]
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hηh : η ≤ h / 2 ^ 200 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hh2 (by norm_num))
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num,
      ← zpow_sub₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hC := pow1023_le
  have hC1 : (2 : ℝ) ^ (425 : ℤ) * 8 ≤ 2 ^ (430 : ℤ) := by
    rw [show (430 : ℤ) = 425 + 5 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  set a := val (rTh X Y) with hadef
  set t := val (rTl nf X Y) with htdef
  have ha' := abs_le.1 ha
  have ht' := abs_le.1 ht
  have ha0 : h / 2 ≤ a := by linarith only [ha'.1, hh0]
  have ha1 : a ≤ 2 * h := by linarith only [ha'.2, hh0]
  -- `ε = a·2^-101`, exactly
  obtain ⟨fq, vq⟩ := of_decodes (show decodes wEps (1 / 2 ^ 101) = true by decide +kernel)
  have vq' : val (ExecFloat.Binary.ofNatBits wEps : Binary64) = 2 ^ (-101 : ℤ) := by
    rw [vq]; push_cast; rw [zpow_neg]; norm_num
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 * 2 ^ (-101 : ℤ) := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hq0 := two_zpow_pos (-101 : ℤ)
  have hq1 : (2 : ℝ) ^ (-101 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have ha2 : 2 ^ (-480 : ℤ) / 2 ≤ a := by linarith only [hh2, ha0]
  have hn' : (2 : ℝ) ^ (-1022 : ℤ) ≤ a * 2 ^ (-101 : ℤ) :=
    hn.trans (mul_le_mul_of_nonneg_right ha2 hq0.le)
  have hn1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 := by
    rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fe : Fin64 (rEps X Y) := mul_fin fa fq (by
    rw [vq', ← hadef, abs_of_nonneg (mul_nonneg (by linarith only [ha0, hh0]) hq0.le)]
    have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ a by linarith only [ha0, hh0])
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (430 : ℤ) = T at hC hC1
    generalize (2 : ℝ) ^ (425 : ℤ) = Q at hh1 hC1
    linarith only [this, ha1, hh1, hC1, hC, hh0])
  have ve : val (rEps X Y) = a / 2 ^ 101 := by
    rw [rEps, mul_val fe, vq', ← hadef,
      roundAt_mul_two_zpow (-101) (by rw [abs_of_pos (by linarith only [ha0, hh0])]; linarith only [hn1, ha2])
        (by rw [abs_of_pos (mul_pos (by linarith only [ha0, hh0]) hq0)]; exact hn'),
      roundAt_of_onGrid (onGrid_val fa), zpow_neg]
    norm_num [div_eq_mul_inv]
    rfl
  set ε := val (rEps X Y) with hεdef
  have hε0 : 0 ≤ ε := by rw [ve]; linarith only [ha0, hh0]
  have hε1 : ε ≤ a := by rw [ve]; linarith only [ha0, hh0]
  -- `tm = RN(t - ε)`, `tp = RN(t + ε)`
  have hbig : ∀ v : ℝ, |v| ≤ 8 * h → |v| ≤ 2 ^ (1023 : ℤ) := by
    intro v hv
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    generalize (2 : ℝ) ^ (430 : ℤ) = T at hC hC1
    generalize (2 : ℝ) ^ (425 : ℤ) = Q at hh1 hC1
    linarith only [hv, hh1, hC1, hC, hh0]
  have fm : Fin64 (rTl nf X Y - rEps X Y) := sub_fin ft fe (hbig _ (by
    rw [← htdef, ← hεdef, abs_le]; constructor <;> linarith only [ht'.1, ht'.2, hε0, hε1, ha1, hh0]))
  have fp : Fin64 (rTl nf X Y + rEps X Y) := add_fin ft fe (hbig _ (by
    rw [← htdef, ← hεdef, abs_le]; constructor <;> linarith only [ht'.1, ht'.2, hε0, hε1, ha1, hh0]))
  have vm := sub_val fm
  have vp := add_val fp
  have rm := round_err (t - ε)
  have rp := round_err (t + ε)
  rw [← vm, hu] at rm
  rw [← vp, hu] at rp
  obtain ⟨l1, l2, l3, l4⟩ := lohi_err hh0 hηh hat ht ha ve rm rp
  have rm' := abs_le.1 rm
  have rp' := abs_le.1 rp
  have fl : Fin64 (rLo nf X Y) := add_fin fa fm (hbig _ (by
    rw [← hadef, abs_le]; constructor <;> linarith only [l1, l3, hh0]))
  have fh : Fin64 (rHi nf X Y) := add_fin fa fp (hbig _ (by
    rw [← hadef, abs_le]; constructor <;> linarith only [l2, l4, hh0]))
  exact ⟨fl, fh, _, _, add_val fl, add_val fh, l1, l2, l3, l4⟩

end Mathri.Hypot.F64
