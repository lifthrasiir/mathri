/-
The rounding test of `Mathri.Expm1.bxNfCRF` below `2^-56` (`tinyNfCR_spec`).
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Base
public import Mathri.Expm1.F64.AnyMode.BaseSpec
import Mathri.Expm1.F64.AnyMode.NoFma.BaseDD
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The test below `2^-56` -/

/-- `Mathri.Expm1.zw_spec` with room for terms up to `2^600`. NaN, or `k` of the rounding of `V`, for every `V` within `δ` of `s + l` when `w`
covers `δ` and the roundings. -/
theorem zwBig_spec (m : Mode) {s l w : Binary64} {V δ : ℝ} (k : Binary64 → Binary64) (fs : Fin64 s)
    (fl : Fin64 l) (fw : Fin64 w) (hs : |val s| ≤ 2 ^ 600) (hl : |val l| ≤ 2 ^ 600)
    (hw : |val w| ≤ 2 ^ 600) (hV : |val s + val l - V| ≤ δ)
    (hδ : δ + (|val l| + val w) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ val w) :
    zwF m s l w k = altNaN64 ∨
      ∃ y, zwF m s l w k = k y ∧ Fin64 y ∧ val y = Model.roundAt fmt V m := by
  have big : (2 : ℝ) ^ 603 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 603 = 2 ^ (603 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hw0 : 0 ≤ val w := by
    have h1 : 0 ≤ δ := (abs_nonneg _).trans hV
    have h2 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
    have h3 := abs_nonneg (val l)
    linarith only [hδ, h1, h2, h3]
  have hwa : |val w| = val w := abs_of_nonneg hw0
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hsub : |val l - val w| ≤ |val l| + val w := (abs_sub _ _).trans (by rw [hwa])
  have hadd : |val l + val w| ≤ |val l| + val w := (abs_add_le _ _).trans (by rw [hwa])
  have hlw : |val l| + val w ≤ 2 ^ 601 := by
    rw [hwa] at hw
    rw [show (2 : ℝ) ^ 601 = 2 ^ 600 + 2 ^ 600 by ring]
    exact add_le_add hl hw
  have err : ∀ {d z : ℝ}, |d - z| ≤ 2 * u * |z| + 2 * η → |z| ≤ |val l| + val w →
      |d - z| ≤ val w - δ := by
    intro d z h hz
    have : 2 * u * |z| ≤ (|val l| + val w) / 2 ^ 52 := by
      rw [h2u, show (1 : ℝ) / 2 ^ 52 * |z| = |z| / 2 ^ 52 by ring]
      exact div_le_div_of_nonneg_right hz (by positivity)
    refine h.trans ((add_le_add this hη).trans ?_)
    exact le_sub_iff_add_le'.2 ((add_assoc _ _ _).symm.trans_le hδ)
  obtain ⟨g1, e1⟩ := subM_err m fl fw (hsub.trans (hlw.trans (le_trans (by norm_num) big)))
  obtain ⟨g2, e2⟩ := addM_err m fl fw (hadd.trans (hlw.trans (le_trans (by norm_num) big)))
  have c1 := err e1 hsub
  have c2 := err e2 hadd
  set d1 := ExecFloat.Binary.sub l w m
  set d2 := ExecFloat.Binary.add l w m
  have hd : ∀ {d : Binary64} {z : ℝ}, |val d - z| ≤ val w - δ → |z| ≤ |val l| + val w →
      |val s + val d| ≤ 2 ^ 603 := by
    intro d z h hz
    have h1 := abs_le_of_sub h
    have h2 : 0 ≤ δ := (abs_nonneg _).trans hV
    rw [hwa] at hw
    refine (abs_add_le _ _).trans ?_
    have e : (2 : ℝ) ^ 603 = 8 * 2 ^ 600 := by ring
    have : (0 : ℝ) ≤ 2 ^ 600 := by positivity
    linarith only [h1, hz, hlw, h2, hs, e, hw, this,
      show (2 : ℝ) ^ 601 = 2 * 2 ^ 600 by ring]
  obtain ⟨fa, va⟩ := addM_spec m fs g1 ((hd c1 hsub).trans big)
  obtain ⟨fb, vb⟩ := addM_spec m fs g2 ((hd c2 hadd).trans big)
  set lb := ExecFloat.Binary.add s d1 m with hlbd
  set ub := ExecFloat.Binary.add s d2 m with hubd
  have hF : zwF m s l w k = if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub) then k lb else altNaN64 := rfl
  rw [hF]
  split_ifs with hc
  swap
  · exact Or.inl rfl
  refine Or.inr ⟨lb, rfl, fa, ?_⟩
  have hn : ExecFloat.Binary.toNatBits lb = ExecFloat.Binary.toNatBits ub := by
    have := congrArg BitVec.toNat hc
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 lb),
      Nat.mod_eq_of_lt (toNatBits_lt64 ub)] at this
  have heq : lb = ub := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits lb, hn, ExecFloat.Binary.ofNatBits_toNatBits]
  have hVlo : val s + val d1 ≤ V := by
    have h1 := (abs_le.1 c1).2
    have h2 := (abs_le.1 hV).2
    linarith only [h1, h2]
  have hVhi : V ≤ val s + val d2 := by
    have h1 := (abs_le.1 c2).1
    have h2 := (abs_le.1 hV).1
    linarith only [h1, h2]
  rw [va]
  exact (roundAtM_squeeze m hVlo hVhi (by rw [← va, ← vb, heq])).symm

/-- A finite binary64 that is `v` rounded in `m`, `v` away from zero, is its rounding. -/
theorem isRound_finN {m : Mode} {v : ℝ} {z : Binary64} (fz : Fin64 z)
    (vz : val z = Model.roundAt fmt v m) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) : IsRound m v z := by
  have hmax : |val z| ≤ maxR :=
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ fz
  have g : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
    simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
  have hne : Model.roundAt fmt v m ≠ 0 := by
    intro h
    rcases le_abs.1 h1 with h2 | h2
    · have := Model.roundAt_mono fmt h2 m
      rw [roundAtM_of_onGrid m g, h] at this
      linarith only [this, h0]
    · have := Model.roundAt_mono fmt (show v ≤ -2 ^ (-1022 : ℤ) by linarith only [h2]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g), h] at this
      linarith only [this, h0]
  unfold IsRound
  rw [ite_eq_left (show |Model.roundAt fmt v m| ≤ maxR by rw [← vz]; exact hmax)]
  exact ⟨fz, vz, fun h => absurd h hne⟩

/-- `L` gives the low part of the double-double of `x·λ`, `bxH` the high one. -/
def DDLow (B : BaseW) (lam : ℝ) (m : Mode) (L : Binary64 → Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 484 ≤ |val x| → |val x| ≤ 2 ^ 500 →
    Fin64 (bxH B m x) ∧ Fin64 (L x) ∧
      |val (bxH B m x) + val (L x) - val x * lam| ≤ |val x| / 2 ^ 101 ∧
      |val (bxH B m x) - val x * lam| ≤ |val x| * (7 / 2 ^ 52) ∧
      |val (L x)| ≤ |val x| * (8 / 2 ^ 52)

/-- What the test below `2^-56` takes: `yh + yl` against `V·2^540`, `V = e^(x·λ) - 1`, within `δ`, and the
width `w` above `δ` and the roundings. -/
theorem tinyDD_data {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {L : Binary64 → Binary64} (hL : DDLow B lam m L) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    let V := Real.exp (val x * lam) - 1
    Fin64 (bxH B m X) ∧ Fin64 (L X) ∧ Fin64 (bxTinyW B m x) ∧
      1 / 2 ^ 900 ≤ |val (bxH B m X)| ∧ |val (bxH B m X)| ≤ 2 ^ 600 ∧
      |val (L X)| ≤ |val (bxH B m X)| / 4 ∧ |val (L X)| ≤ 2 ^ 600 ∧
      |val (bxTinyW B m x)| ≤ 2 ^ 600 ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| ∧ |V| ≤ 1 ∧
      ∃ δ : ℝ, |val (bxH B m X) + val (L X) - V * 2 ^ (540 : ℤ)| ≤ δ ∧
        δ ≤ |val (bxH B m X)| / 8 ∧
        δ + (|val (L X)| + val (bxTinyW B m x)) / 2 ^ 52 + 1 / 2 ^ 1000 ≤
          val (bxTinyW B m x) := by
  intro X
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hB.lam_lo
  obtain ⟨fU, vU⟩ : Fin64 (d64 wUp540) ∧ val (d64 wUp540) = 2 ^ (540 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wUp540) (q := 2 ^ (540 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fE, vE⟩ : Fin64 (d64 wEight) ∧ val (d64 wEight) = 8 := by
    obtain ⟨f, v⟩ := of_decodes (w := wEight) (q := 8) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  obtain ⟨fP, vP⟩ : Fin64 (d64 wP97) ∧ val (d64 wP97) = 1 / 2 ^ 97 := by
    obtain ⟨f, v⟩ := of_decodes (w := wP97) (q := 1 / 2 ^ 97) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  set a := |val x| with had
  set S := (2 : ℝ) ^ (540 : ℤ) with hSd
  have S0 : 0 < S := two_zpow_pos _
  have apos : 0 < a := lt_of_lt_of_le (two_zpow_pos _) h0
  have aS : |val x * S| = a * S := by rw [abs_mul, abs_of_pos S0]
  have lo : (2 : ℝ) ^ (-481 : ℤ) ≤ a * S := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h0 S0.le)
    rw [hSd, ← zpow_add₀ (by norm_num)]; norm_num
  have hi : a * S ≤ 2 ^ (484 : ℤ) := by
    refine (mul_le_mul_of_nonneg_right h1 S0.le).trans (le_of_eq ?_)
    rw [show (1 : ℝ) / 2 ^ 56 = 2 ^ (-56 : ℤ) by norm_num, hSd, ← zpow_add₀ (by norm_num)]
    norm_num
  have big : (2 : ℝ) ^ (600 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g : OnGrid (val x * S) := by
    obtain ⟨M, e, hv, hM, he⟩ := onGrid_val hx
    refine ⟨M, e + 540, ?_, hM, by omega⟩
    rw [hv, hSd, zpow_add₀ (by norm_num), mul_assoc]
  obtain ⟨fX, vX⟩ := mulM_exact m hx fU (by
    rw [vU, aS]; exact hi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by rw [vU]; exact g)
  rw [vU] at vX
  change Fin64 X at fX
  change val X = val x * S at vX
  have aX : |val X| = a * S := by rw [vX, aS]
  obtain ⟨fh, fL, e1, e2, el⟩ := hL fX (by
    rw [aX, show (1 : ℝ) / 2 ^ 484 = 2 ^ (-484 : ℤ) by norm_num]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo) (by
    rw [aX]
    refine hi.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [aX] at e1 e2 el
  set yh := bxH B m X with hyh
  set yl := L X with hyl
  set aX' := a * S with haX
  have aXpos : 0 < aX' := mul_pos apos S0
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ aX' / 2 ^ 400 := by
    have h2 : (1 : ℝ) / 2 ^ 600 ≤ aX' := by
      rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by norm_num]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo
    have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 400)
    rw [div_div, ← pow_add] at this
    exact this
  -- `k = 8|x| + 2^-97`
  have fA : Fin64 (emAbs x) := by rw [emAbs_eq]; exact abs_fin hx
  have vA : val (emAbs x) = a := by rw [emAbs_eq, val_abs hx]
  have a56 : a ≤ 1 / 2 ^ 56 := h1
  have a1 : a ≤ 1 := a56.trans (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have small : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g8 : OnGrid (a * 8) := by
    obtain ⟨M, e, hv, hM, he⟩ := onGrid_val fA
    refine ⟨M, e + 3, ?_, hM, by omega⟩
    rw [← vA, hv, zpow_add₀ (by norm_num), mul_assoc]; norm_num
  obtain ⟨fq, vq⟩ := mulM_exact m fA fE (by
    rw [vA, vE, abs_of_nonneg (by positivity)]; linarith only [a56, small,
      show (1 : ℝ) / 2 ^ 56 * 8 ≤ 8 by norm_num]) (by rw [vA, vE]; exact g8)
  rw [vA, vE] at vq
  set q := ExecFloat.Binary.mul (emAbs x) (d64 wEight) m with hq
  have hz : |val q + val (d64 wP97)| = a * 8 + 1 / 2 ^ 97 := by
    rw [vq, vP, abs_of_nonneg (by positivity)]
  have hz1 : a * 8 + 1 / 2 ^ 97 ≤ 1 := by
    have h3 : (1 : ℝ) / 2 ^ 56 * 8 + 1 / 2 ^ 97 ≤ 1 := by norm_num
    linarith only [a56, h3]
  have one : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := by linarith only [small]
  obtain ⟨fk, ek0⟩ := addM_err m fq fP (by rw [hz]; exact hz1.trans one)
  set k := ExecFloat.Binary.add q (d64 wP97) m with hk
  have h2u : 2 * u = 1 / 2 ^ 52 := by rw [u_eq]; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by
    have : η ≤ 1 / 2 ^ 1001 := by
      unfold η
      rw [show (1 : ℝ) / 2 ^ 1001 = 2 ^ (-1001 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 * (1 / 2 ^ 1001) by ring]
    linarith only [this]
  have ek : |val k - (a * 8 + 1 / 2 ^ 97)| ≤ (a * 8 + 1 / 2 ^ 97) / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [hz, vq, vP] at ek0
    refine ek0.trans (add_le_add (le_of_eq ?_) hη)
    rw [h2u]; ring
  set K := a * 8 + 1 / 2 ^ 97 with hK
  have K97 : (1 : ℝ) / 2 ^ 97 ≤ K := by rw [hK]; linarith only [apos]
  have tk : (1 : ℝ) / 2 ^ 1000 ≤ K / 2 ^ 400 := by
    have h2 : (1 : ℝ) / 2 ^ 600 ≤ K := le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) K97
    have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 400)
    rw [div_div, ← pow_add] at this
    exact this
  have Kpos : 0 < K := lt_of_lt_of_le (by positivity) K97
  have klo : K * (999999 / 1000000) ≤ val k := by
    have := (abs_le.1 ek).1
    linarith only [this, tk, Kpos]
  have khi : val k ≤ K * (1000001 / 1000000) := by
    have := (abs_le.1 ek).2
    linarith only [this, tk, Kpos]
  -- `yh`
  have yhlo : aX' * (6899 / 10000) ≤ |val yh| := by
    have h := abs_sub_abs_le_abs_sub (val X * lam) (val yh)
    rw [abs_sub_comm (val X * lam), abs_mul, abs_of_pos hlam0, aX] at h
    have := mul_le_mul_of_nonneg_left hB.lam_lo aXpos.le
    linarith only [h, e2, this, aXpos]
  have yhhi : |val yh| ≤ aX' * (232 / 100) := by
    have h := abs_sub_abs_le_abs_sub (val yh) (val X * lam)
    rw [abs_mul, abs_of_pos hlam0, aX] at h
    have := mul_le_mul_of_nonneg_left hB.lam_hi aXpos.le
    linarith only [h, e2, this, aXpos]
  -- `w`
  have fY : Fin64 (emAbs yh) := by rw [emAbs_eq]; exact abs_fin fh
  have vY : val (emAbs yh) = |val yh| := by rw [emAbs_eq, val_abs fh]
  have k1 : val k ≤ 2 := by
    linarith only [khi, hz1]
  have k0 : 0 ≤ val k := le_trans (mul_nonneg Kpos.le (by norm_num)) klo
  have hY2 : |val yh| * val k ≤ aX' * (232 / 100) * (K * (1000001 / 1000000)) :=
    mul_le_mul yhhi khi k0 (mul_nonneg aXpos.le (by norm_num))
  have aX484 : aX' ≤ 2 ^ (484 : ℤ) := hi
  have h486 : aX' * 8 ≤ 2 ^ (600 : ℤ) := by
    have := mul_le_mul aX484 (show (8 : ℝ) ≤ 2 ^ (3 : ℤ) by norm_num) (by norm_num)
      (two_zpow_pos _).le
    refine this.trans ?_
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hzw : |val (emAbs yh) * val k| = |val yh| * val k := by
    rw [vY, abs_of_nonneg (mul_nonneg (abs_nonneg _) k0)]
  have hYk : |val yh| * val k ≤ aX' * 5 := by
    have := mul_le_mul yhhi k1 k0 (mul_nonneg aXpos.le (by norm_num))
    linarith only [this, aXpos]
  obtain ⟨fw, ew0⟩ := mulM_err m fY fk (by
    rw [hzw]; exact le_trans (by linarith only [hYk, h486, aXpos]) big)
  set w := ExecFloat.Binary.mul (emAbs yh) k m with hw
  have ew : |val w - |val yh| * val k| ≤ |val yh| * val k / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [hzw, vY] at ew0
    refine ew0.trans (add_le_add (le_of_eq ?_) hη)
    rw [h2u]; ring
  have ylo : aX' * (6899 / 10000) * (K * (999999 / 1000000)) ≤ |val yh| * val k :=
    mul_le_mul yhlo klo (mul_nonneg Kpos.le (by norm_num)) (abs_nonneg _)
  have XK : aX' / 2 ^ 97 ≤ aX' * K := by
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left K97 aXpos.le)
  have XKpos : 0 < aX' * K := mul_pos aXpos Kpos
  have t400 : aX' / 2 ^ 400 ≤ aX' * K / 2 ^ 200 := by
    refine le_trans (div_le_div_of_nonneg_left aXpos.le (by positivity)
      (pow_le_pow_right₀ one_le_two (by norm_num : 297 ≤ 400))) ?_
    rw [show aX' / 2 ^ 297 = aX' / 2 ^ 97 / 2 ^ 200 by rw [div_div, ← pow_add]]
    exact div_le_div_of_nonneg_right XK (by positivity)
  have wlo : aX' * K * (68 / 100) ≤ val w := by
    have := (abs_le.1 ew).1
    linarith only [this, ylo, tiny, t400, XKpos]
  have whi : val w ≤ aX' * K * (233 / 100) := by
    have := (abs_le.1 ew).2
    linarith only [this, hY2, tiny, t400, XKpos]
  have w0 : 0 ≤ val w := le_trans (mul_nonneg XKpos.le (by norm_num)) wlo
  -- the value
  set t := val x * lam with htd
  set V := Real.exp t - 1 with hV
  have atx : |t| = a * lam := by rw [htd, abs_mul, abs_of_pos hlam0]
  have t54 : |t| ≤ 1 / 2 ^ 54 := by
    rw [atx]
    have := mul_le_mul a56 hB.lam_hi hlam0.le (by positivity)
    refine this.trans (by norm_num)
  have dV : |V - t| ≤ |t| ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := t) (t54.trans (by norm_num))
    rwa [sq_abs]
  have eV : |val X * lam - V * S| ≤ aX' * a * (534 / 100) := by
    have e : val X * lam - V * S = -((V - t) * S) := by rw [vX, htd]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos S0]
    refine (mul_le_mul_of_nonneg_right dV S0.le).trans ?_
    have l2 : lam ^ 2 ≤ 534 / 100 :=
      (pow_le_pow_left₀ hlam0.le hB.lam_hi 2).trans (by norm_num)
    rw [atx, haX, show (a * lam) ^ 2 * S = a * S * a * lam ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left l2 (mul_nonneg (mul_nonneg apos.le S0.le) apos.le)
  have herr : |val yh + val yl - V * S| ≤ aX' / 2 ^ 101 + aX' * a * (534 / 100) :=
    (abs_sub_le _ (val X * lam) _).trans (add_le_add e1 eV)
  have e600 : (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) := by norm_num
  have hs : |val yh| ≤ 2 ^ 600 := by
    rw [e600]
    linarith only [yhhi, h486, aXpos]
  have hl : |val yl| ≤ 2 ^ 600 := by
    rw [e600]
    refine el.trans (le_trans ?_ h486)
    exact mul_le_mul_of_nonneg_left (by norm_num) aXpos.le
  have hw6 : |val w| ≤ 2 ^ 600 := by
    rw [abs_of_nonneg w0, e600]
    have := mul_le_mul_of_nonneg_left (show K ≤ 1 from hz1) aXpos.le
    refine whi.trans (le_trans ?_ h486)
    linarith only [this, aXpos]
  have hδ : aX' / 2 ^ 101 + aX' * a * (534 / 100) + (|val yl| + val w) / 2 ^ 52 +
      1 / 2 ^ 1000 ≤ val w := by
    have eK : aX' * K = aX' * a * 8 + aX' / 2 ^ 97 := by rw [hK]; ring
    have p0 : 0 ≤ aX' * a := mul_nonneg aXpos.le apos.le
    have h5 := div_le_div_of_nonneg_right (add_le_add el whi) (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have w' : aX' * K * (68 / 100) ≤ val w := wlo
    have := (abs_le.1 ew).1
    have wfine : aX' * K * (6898 / 10000) - 1 / 2 ^ 999 ≤ val w := by
      have h9 : (1 : ℝ) / 2 ^ 1000 * 2 = 1 / 2 ^ 999 := by norm_num
      linarith only [this, ylo, XKpos, h9, show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity]
    rw [eK] at wfine h5
    linarith only [h5, wfine, p0, aXpos, tiny,
      show (1 : ℝ) / 2 ^ 999 = 2 * (1 / 2 ^ 1000) by norm_num]
  have tlo : (2 : ℝ) ^ (-1022 : ℤ) * (13 / 10) ≤ |t| := by
    rw [atx]
    have := mul_le_mul h0 hB.lam_lo (by norm_num) apos.le
    refine le_trans ?_ this
    rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have Vlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V| := by
    have h := abs_sub_abs_le_abs_sub t V
    rw [abs_sub_comm t] at h
    have h2 : |t| ^ 2 ≤ |t| * (1 / 2 ^ 54) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left t54 (abs_nonneg _)
    have p := two_zpow_pos (-1022)
    generalize (2 : ℝ) ^ (-1022 : ℤ) = P at tlo p ⊢
    linarith only [h, dV, h2, tlo, p]
  have V1 : |V| ≤ 1 := by
    have h := abs_sub_abs_le_abs_sub V t
    have h2 : |t| ^ 2 ≤ |t| * (1 / 2 ^ 54) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left t54 (abs_nonneg _)
    have h3 : |t| ≤ 1 / 4 := t54.trans (by norm_num)
    linarith only [h, dV, h2, h3, t54, abs_nonneg t]
  have ylo900 : 1 / 2 ^ 900 ≤ |val yh| := by
    have h2 : (1 : ℝ) / 2 ^ 899 ≤ aX' := by
      rw [show (1 : ℝ) / 2 ^ 899 = 2 ^ (-899 : ℤ) by norm_num]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) lo
    have e : (1 : ℝ) / 2 ^ 899 = 2 * (1 / 2 ^ 900) := by
      rw [show (900 : ℕ) = 899 + 1 from rfl, pow_succ]; ring
    have p : (0 : ℝ) ≤ 1 / 2 ^ 900 := by positivity
    generalize (1 : ℝ) / 2 ^ 900 = P at e p ⊢
    linarith only [h2, e, p, yhlo, aXpos]
  have l4 : |val yl| ≤ |val yh| / 4 := by
    have c : aX' * (8 / 2 ^ 52) ≤ aX' * (1 / 10) :=
      mul_le_mul_of_nonneg_left (by norm_num) aXpos.le
    linarith only [el, c, yhlo, aXpos]
  have δs : aX' / 2 ^ 101 + aX' * a * (534 / 100) ≤ |val yh| / 8 := by
    have c : aX' * a ≤ aX' * (1 / 2 ^ 56) := mul_le_mul_of_nonneg_left a56 aXpos.le
    have d : aX' * (1 / 2 ^ 56) * (534 / 100) + aX' * (1 / 2 ^ 101) ≤ aX' * (1 / 100) := by
      rw [mul_assoc, ← mul_add]; exact mul_le_mul_of_nonneg_left (by norm_num) aXpos.le
    have e : aX' / 2 ^ 101 = aX' * (1 / 2 ^ 101) := by rw [mul_one_div]
    have c' := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 534 / 100 by norm_num)
    linarith only [c', d, e, yhlo, aXpos]
  exact ⟨fh, fL, fw, ylo900, hs, l4, hl, hw6, Vlo, V1, _, herr, δs, hδ⟩

/-- **The test below `2^-56`**, `2^-1021 ≤ |x|`: NaN, or `e^(x·λ) - 1` rounded in the mode. -/
theorem tinyDDCR_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {L : Binary64 → Binary64} (hL : DDLow B lam m L) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    let out := zwF m (bxH B m X) (L X) (bxTinyW B m x)
      (fun y => ExecFloat.Binary.mul y (d64 wDn540) m)
    out = altNaN64 ∨ IsRound m (Real.exp (val x * lam) - 1) out := by
  intro X out
  obtain ⟨fh, fL, fw, -, hs, -, hl, hw6, Vlo, V1, δ, herr, -, hδ⟩ := tinyDD_data hB m hL hx h0 h1
  obtain ⟨fD, vD⟩ : Fin64 (d64 wDn540) ∧ val (d64 wDn540) = 2 ^ (-540 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wDn540) (q := 2 ^ (-540 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  change Fin64 (bxH B m X) at fh
  change Fin64 (L X) at fL
  change |val (bxH B m X)| ≤ _ at hs
  change |val (L X)| ≤ _ at hl
  change |val (bxH B m X) + val (L X) - _| ≤ δ at herr
  change δ + (|val (L X)| + _) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ _ at hδ
  set yh := bxH B m X
  set yl := L X
  set w := bxTinyW B m x with hw
  set V := Real.exp (val x * lam) - 1 with hV
  set S := (2 : ℝ) ^ (540 : ℤ) with hSd
  have S0 : 0 < S := two_zpow_pos _
  have hzres := zwBig_spec m (fun y => ExecFloat.Binary.mul y (d64 wDn540) m) fh fL fw hs hl hw6
    herr hδ
  have eout : out = zwF m yh yl w (fun y => ExecFloat.Binary.mul y (d64 wDn540) m) := rfl
  rw [eout]
  rcases hzres with h | ⟨y, e, fy, vy⟩
  · exact Or.inl h
  right
  rw [e]
  have VSlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |V * S| := by
    rw [abs_mul, abs_of_pos S0]
    exact Vlo.trans (le_mul_of_one_le_right (abs_nonneg _)
      (one_le_zpow₀ (by norm_num) (by norm_num)))
  have eback : V * S * 2 ^ (-540 : ℤ) = V := by
    rw [hSd, mul_assoc, ← zpow_add₀ (by norm_num), show (540 : ℤ) + -540 = 0 by norm_num,
      zpow_zero, mul_one]
  have r1 := roundAtM_mul_two_zpow m (-540) (v := V * S) VSlo (by rw [eback]; exact Vlo)
  rw [eback, ← vy] at r1
  have g1022 : OnGrid ((2 : ℝ) ^ (-1022 : ℤ)) := by
    simpa using onGrid_of_int 1 (-1022) (by norm_num) (by norm_num)
  have rlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Model.roundAt fmt V m| := by
    rcases le_abs.1 Vlo with h | h
    · have := Model.roundAt_mono fmt h m
      rw [roundAtM_of_onGrid m g1022] at this
      exact le_abs.2 (Or.inl this)
    · have := Model.roundAt_mono fmt (show V ≤ -2 ^ (-1022 : ℤ) by linarith only [h]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g1022)] at this
      exact le_abs.2 (Or.inr (by linarith only [this]))
  have ylo' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| := by
    rw [vy]
    rcases le_abs.1 VSlo with h | h
    · have := Model.roundAt_mono fmt h m
      rw [roundAtM_of_onGrid m g1022] at this
      exact le_abs.2 (Or.inl this)
    · have := Model.roundAt_mono fmt (show V * S ≤ -2 ^ (-1022 : ℤ) by linarith only [h]) m
      rw [roundAtM_of_onGrid m (onGrid_neg g1022)] at this
      exact le_abs.2 (Or.inr (by linarith only [this]))
  have r2 := roundAtM_mul_two_zpow m (-540) (v := val y) ylo' (by rw [← r1]; exact rlo)
  rw [roundAtM_of_onGrid m (onGrid_val fy), ← r1] at r2
  have hb : |val y * 2 ^ (-540 : ℤ)| ≤ 2 ^ (1023 : ℤ) := by
    rw [← r1]
    have g1 : OnGrid (1 : ℝ) := by
      simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
    obtain ⟨c1, c2⟩ := abs_le.1 V1
    obtain ⟨d1, d2⟩ := roundAtM_between m (onGrid_neg g1) g1 c1 c2
    exact (abs_le.2 ⟨d1, d2⟩).trans (one_le_zpow₀ (by norm_num) (by norm_num))
  obtain ⟨fo, vo⟩ := mulM_spec m fy fD (by rw [vD]; exact hb)
  rw [vD, ← r1, r2] at vo
  exact isRound_finN fo vo Vlo

/-- `tinyDDCR_spec` for the product without FMA. -/
theorem tinyNfCR_spec {B : BaseW} {ker : BaseKer} {lam T F bnd : ℝ}
    (hB : BaseOK B ker lam T F bnd) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x|) (h1 : |val x| ≤ 1 / 2 ^ 56) :
    let X := ExecFloat.Binary.mul x (d64 wUp540) m
    let out := zwF m (bxH B m X) (bxLNf B m X) (bxTinyW B m x)
      (fun y => ExecFloat.Binary.mul y (d64 wDn540) m)
    out = altNaN64 ∨ IsRound m (Real.exp (val x * lam) - 1) out :=
  tinyDDCR_spec hB m (fun hx h0 h1 => ddNf_spec hB m hx h0 h1) hx h0 h1

end Mathri.Expm1
