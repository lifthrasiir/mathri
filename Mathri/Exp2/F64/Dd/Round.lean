/-
**The words of `ddRoundW` and `ddRoundInW`** (`Mathri.Exp2.ddRound_spec`,
`Mathri.Exp2.ddRoundIn_spec`), from `Mathri.Exp2.ddExp2_err`. A width `w ≤ 16` keeps every operation
finite; above it the test never passes, whether or not `Rh·w` overflows.
-/
module

public import Mathri.Exp2.F64.Dd.Fn
public import Mathri.F64.Result
public import Mathri.Exp2.F64.Table
import Mathri.Exp2.F64.Dd.Err
import Mathri.Exp2.F64.Dd.Coef
import Mathri.F64.Ops
import Mathri.F64.EndsW
import Mathri.Exp2.F64.CR.Fast
import Mathri.Exp2.F64.IN.Fast
import Mathri.F64.EndsX
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.Real.Exp2

public section

namespace Mathri.Exp2.DdExp


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Log2 (DdWords ddQOK)

set_option exponentiation.threshold 2000

/-! ## Infinities -/

private theorem sub_eq_add_neg64 (a b : Binary64) : a - b = a + (-b) := by
  rw [← ExecFloat.Binary.ofModel_toModel (a - b), ← ExecFloat.Binary.ofModel_toModel (a + -b),
    ExecFloat.Binary.toModel_hSub, ExecFloat.Binary.toModel_hAdd, ExecFloat.Binary.toModel_neg]
  simp only [Model.Proof.sub_eq_spec, Model.Proof.add_eq_spec, Model.Spec.sub]

/-- A finite value plus an infinity is that infinity. -/
private theorem add_infw {a b : Binary64} (ha : Fin64 a)
    (h1 : Model.toDyadic? (ExecFloat.Binary.toModel b) = none)
    (i1 : Model.isInfinite (ExecFloat.Binary.toModel b) = true)
    (n1 : Model.isNaN (ExecFloat.Binary.toModel b) = false)
    (s1 : Model.isSignaling (ExecFloat.Binary.toModel b) = false) : a + b = b := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite ha
  have i0 : Model.isInfinite (ExecFloat.Binary.toModel a) = false :=
    Model.isInfinite_eq_false_of_isFinite_eq_true _ ha
  have n0 : Model.isNaN (ExecFloat.Binary.toModel a) = false :=
    Model.isNaN_eq_false_of_isFinite_eq_true _ ha
  have s0 : Model.isSignaling (ExecFloat.Binary.toModel a) = false := by
    simp [Model.isSignaling, Model.IEEE.isSignaling,
      show Model.IEEE.isNaN (ExecFloat.Binary.toModel a) = false from n0]
  rw [← ExecFloat.Binary.ofModel_toModel (a + b), ExecFloat.Binary.toModel_hAdd]
  simp only [Model.Proof.add_eq_spec, Model.Spec.add, h1, hdx, Model.chooseNaN2, s0, s1, n0, n1,
    i0, i1, Bool.false_eq_true, ↓reduceIte]
  exact ExecFloat.Binary.ofModel_toModel _

private abbrev posInf : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff0000000000000

private abbrev negInf : Binary64 := ExecFloat.Binary.ofNatBits 0xfff0000000000000

private theorem add_posInf {a : Binary64} (ha : Fin64 a) : a + posInf = posInf :=
  add_infw ha (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem add_negInf {a : Binary64} (ha : Fin64 a) : a + negInf = negInf :=
  add_infw ha (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem sub_posInf {a : Binary64} (ha : Fin64 a) : a - posInf = negInf := by
  rw [sub_eq_add_neg64, show -posInf = negInf by decide +kernel]
  exact add_negInf ha

private theorem not_posInf_lt {a : Binary64} (ha : Fin64 a) : ¬ posInf < a := by
  intro h
  have h' := ExecFloat.Binary.lt_iff_compare_eq_lt.1 h
  have e1 : Model.toEReal? (ExecFloat.Binary.toModel posInf) = some ⊤ := by decide +kernel
  have e2 := Model.toEReal?_eq_some_toReal_of_isFinite_eq_true _ ha
  have := (Model.compare_eq_some_lt_iff_toEReal_lt e1 e2).1 h'
  exact not_top_lt this

/-- A sum of finite operands with `a + b ≤ 0`: finite and `≤ 0`, or `-∞`. -/
private theorem add_nonpos {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h0 : val a + val b ≤ 0) :
    (Fin64 (a + b) ∧ val (a + b) ≤ 0) ∨
      a + b = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  obtain ⟨d, hd, hdv⟩ := add_dyadic ha hb
  by_cases hle : |Model.roundAt fmt d.toReal| ≤ (Model.posMaxFinite fmt).toReal
  · obtain ⟨h1, -⟩ := (Model.roundDyadic_spec fmt d).1 hle
    have hf : Fin64 (a + b) := by
      unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact h1
    refine .inl ⟨hf, ?_⟩
    have := Model.roundAt_mono fmt h0
    rw [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero] at this
    rw [add_val hf]; exact this
  · right
    have hneg : d.toReal < 0 := by
      rw [hdv]
      refine lt_of_le_of_ne h0 (fun h => hle ?_)
      rw [hdv, h, show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero, abs_zero,
        posMax_eq]
      positivity
    have hn : d.negative = true := by
      rcases d with ⟨s, m, e⟩
      cases s
      · exfalso
        simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, Bool.false_eq_true,
          ite_false] at hneg
        have : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e :=
          mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
        linarith only [this, hneg]
      · rfl
    have ho := (Model.roundDyadic_spec fmt d).2 (lt_of_not_ge hle)
    rw [hn] at ho
    rw [← ExecFloat.Binary.ofModel_toModel (a + b), hd, ho]
    decide

/-! ## The error, with a margin below `w` -/

private theorem abs_two_rpow_sub_one {t dX : ℝ} (ht : |t| ≤ dX) (hdX : dX ≤ 1 / 2 ^ 80) :
    |(2 : ℝ) ^ t - 1| ≤ Real.log 2 * dX * (1 + 1 / 2 ^ 60) := by
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L1 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have dX0 : 0 ≤ dX := (abs_nonneg _).trans ht
  have hx : |t * Real.log 2| ≤ Real.log 2 * dX := by
    rw [abs_mul, abs_of_pos L0, mul_comm]
    exact mul_le_mul_of_nonneg_left ht L0.le
  have hx1 : Real.log 2 * dX ≤ 1 / 2 ^ 80 := by
    have := mul_le_mul L1 hdX dX0 zero_le_one
    linarith only [this]
  have q := Real.abs_exp_sub_one_sub_id_le (x := t * Real.log 2)
    (hx.trans (hx1.trans (by norm_num)))
  have q2 : (t * Real.log 2) ^ 2 ≤ Real.log 2 * dX * (1 / 2 ^ 80) := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul hx (hx.trans hx1) (abs_nonneg _) (mul_nonneg L0.le dX0)
  have e : (2 : ℝ) ^ t - 1 = (Real.exp (t * Real.log 2) - 1 - t * Real.log 2) +
      t * Real.log 2 := by rw [Mathri.Real.two_rpow_eq]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (q.trans q2) hx).trans ?_)
  have m := mul_nonneg L0.le dX0
  linarith only [m]

private theorem setup {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hg : (decide (d64 wM1021 < Xh) && decide (Xh < d64 wDd1022)) = true) :
    ∃ (K : ℤ) (Rh Rl : Binary64) (sb : BitVec 64) (d : ℝ),
      ddExp2 E Q Xh Xl = (Rh, Rl, sb) ∧ ((sb >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52) ∧
      Fin64 Rh ∧ Fin64 Rl ∧ 1 / 2 ≤ val Rh ∧ val Rh ≤ 2 ∧ |val Rl| ≤ val Rh / 2 ^ 50 ∧
      0 ≤ d ∧ d ≤ 1 / 2 ^ 79 ∧ d + 1 / 2 ^ 101 ≤ val w ∧
      |val Rh + val Rl - (2 : ℝ) ^ (X - K)| ≤ (2 : ℝ) ^ (X - K) * d ∧
      -1021 - 1 / 2 ≤ X ∧ X ≤ 1023 ∧ X - 1 + 1 / 16384 ≤ K ∧ (K : ℝ) ≤ X + 1 / 4096 := by
  obtain ⟨fm, vm⟩ := of_decodes (w := wM1021) (q := -1021) (by decide +kernel)
  obtain ⟨fp, vp⟩ := of_decodes (w := wDd1022) (q := 1022) (by decide +kernel)
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hg
  have vm' : val (d64 wM1021) = -1021 := vm.trans (by norm_num)
  have vp' : val (d64 wDd1022) = 1022 := vp.trans (by norm_num)
  have hlo : -1021 < val Xh := vm' ▸ (lt_iff (a := d64 wM1021) fm fXh).1 hg.1
  have hhi : val Xh < 1022 := vp' ▸ (lt_iff (b := d64 wDd1022) fXh fp).1 hg.2
  obtain ⟨K, hsc, fRh, fRl, lo, hi, al, herr, k1, k2⟩ :=
    ddExp2_err hE hQ fXh fXl hlo hhi hXl
  have dX0 : 0 ≤ dX := (abs_nonneg _).trans hX
  have aXh : |val Xh| ≤ 1022 := abs_le.2 ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have aXl : |val Xl| ≤ 1 / 2 ^ 42 := by linarith only [hXl, aXh]
  obtain ⟨u1, u2⟩ := abs_le.1 hX
  obtain ⟨l1, l2⟩ := abs_le.1 aXl
  have near1 : X - val Xh ≤ 1 / 2 ^ 41 := by linarith only [u1, l2, hdX]
  have near2 : val Xh - X ≤ 1 / 2 ^ 41 := by linarith only [u2, l1, hdX]
  have X1 : -1021 - 1 / 2 ≤ X := by linarith only [near2, hlo]
  have X2 : X ≤ 1023 := by linarith only [near1, hhi]
  have K1 : X - 1 + 1 / 16384 ≤ K := by linarith only [near1, k1]
  have K2 : (K : ℝ) ≤ X + 1 / 4096 := by linarith only [near2, k2]
  set Rh := (ddExp2 E Q Xh Xl).1 with hRh
  set Rl := (ddExp2 E Q Xh Xl).2.1 with hRl
  set sb := (ddExp2 E Q Xh Xl).2.2 with hsb
  have eq : ddExp2 E Q Xh Xl = (Rh, Rl, sb) := rfl
  clear_value Rh Rl sb
  have L0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have m0 := mul_nonneg L0.le dX0
  have m1 : Real.log 2 * dX ≤ 1 / 2 ^ 80 := by
    have L1 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith only [this]
    have := mul_le_mul L1 hdX dX0 zero_le_one
    linarith only [this]
  set M := Real.log 2 * dX with hM
  set d := 127 / 128 / 2 ^ 93 * (1 + 1 / 2 ^ 78) + M * (1 + 1 / 2 ^ 60) with hd
  have d0 : 0 ≤ d := by rw [hd]; linarith only [m0]
  refine ⟨K, Rh, Rl, sb, d, eq, hsc, fRh, fRl, lo, hi, al, d0, ?_, ?_, ?_, X1, X2, K1, K2⟩
  · rw [hd]; linarith only [m1]
  · have : M * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w := hw
    rw [hd]; linarith only [this, m0]
  · have ht : |val Xh + val Xl - X| ≤ dX := hX
    have p := abs_two_rpow_sub_one ht hdX
    rw [← hM] at p
    set X' := val Xh + val Xl with hX'
    have e2 : (2 : ℝ) ^ X' = (2 : ℝ) ^ X * (2 : ℝ) ^ (X' - X) := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have px : (0 : ℝ) < (2 : ℝ) ^ X := Mathri.Real.two_rpow_pos _
    have q : |(2 : ℝ) ^ X' - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X * (M * (1 + 1 / 2 ^ 60)) := by
      rw [e2, show (2 : ℝ) ^ X * (2 : ℝ) ^ (X' - X) - (2 : ℝ) ^ X =
        (2 : ℝ) ^ X * ((2 : ℝ) ^ (X' - X) - 1) by ring, abs_mul, abs_of_pos px]
      exact mul_le_mul_of_nonneg_left p px.le
    have r : (2 : ℝ) ^ X' ≤ (2 : ℝ) ^ X * (1 + 1 / 2 ^ 78) := by
      have := (abs_le.1 q).2
      have n : M * (1 + 1 / 2 ^ 60) ≤ 1 / 2 ^ 78 := by linarith only [m1, m0]
      have := mul_le_mul_of_nonneg_left n px.le
      linarith only [this, (abs_le.1 q).2]
    have V : |(val Rh + val Rl) * 2 ^ K - (2 : ℝ) ^ X| ≤ (2 : ℝ) ^ X * d := by
      have e : (val Rh + val Rl) * 2 ^ K - (2 : ℝ) ^ X =
          ((val Rh + val Rl) * 2 ^ K - (2 : ℝ) ^ X') + ((2 : ℝ) ^ X' - (2 : ℝ) ^ X) := by ring
      rw [e, hd]
      refine (abs_add_le _ _).trans ((add_le_add herr q).trans ?_)
      linarith only [r]
    have eX : (2 : ℝ) ^ X = (2 : ℝ) ^ (X - K) * 2 ^ K := by
      rw [← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add]; congr 1; ring
    have pk : (0 : ℝ) < 2 ^ K := two_zpow_pos K
    rw [eX, ← sub_mul, abs_mul, abs_of_pos pk, mul_right_comm] at V
    exact le_of_mul_le_mul_right V pk

/-! ## The test -/

private theorem fin_of_le {v : ℝ} (h : |v| ≤ 64) : |v| ≤ 2 ^ (1023 : ℤ) := by
  have : (2 : ℝ) ^ (6 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact h.trans (le_trans (by norm_num) this)

/-- The width `eps = RN(Rh·w)` for `w ≤ 16`: finite, at least `y·d + u·|Rl| + η`. -/
private theorem eps_small {Rh Rl w : Binary64} (fRh : Fin64 Rh) (fw : Fin64 w)
    (lo : 1 / 2 ≤ val Rh) (hi : val Rh ≤ 2) (al : |val Rl| ≤ val Rh / 2 ^ 50) {y d : ℝ}
    (y0 : 0 ≤ y) (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2 ^ 79) (dw : d + 1 / 2 ^ 101 ≤ val w)
    (herr : |val Rh + val Rl - y| ≤ y * d) (w16 : val w ≤ 16) :
    Fin64 (Rh * w) ∧ 0 ≤ val (Rh * w) ∧ val (Rh * w) ≤ 33 ∧
      y * d + val Rh / 2 ^ 102 ≤ val (Rh * w) ∧ y ≤ val Rh * (1 + 1 / 2 ^ 49) := by
  have w0 : 0 ≤ val w := le_trans (by positivity) ((le_add_of_nonneg_left d0).trans dw)
  have r0 : 0 ≤ val Rh := le_trans (by norm_num) lo
  have p0 : 0 ≤ val Rh * val w := mul_nonneg r0 w0
  have p1 : val Rh * val w ≤ 32 :=
    (mul_le_mul hi w16 w0 (by norm_num)).trans (by norm_num)
  have pa : |val Rh * val w| ≤ 32 := by rw [abs_of_nonneg p0]; exact p1
  have f : Fin64 (Rh * w) := mul_fin fRh fw (fin_of_le (pa.trans (by norm_num)))
  have v := mul_val f
  have yb : y ≤ val Rh * (1 + 1 / 2 ^ 49) := by
    have a := (abs_le.1 herr).1
    have b := (abs_le.1 al).2
    have c : y * d ≤ y * (1 / 2 ^ 79) := mul_le_mul_of_nonneg_left d1 y0
    linarith only [a, b, c, r0, y0]
  have e := abs_le.1 (rn_bound _ pa)
  rw [← v] at e
  have m : val Rh * (d + 1 / 2 ^ 101) ≤ val Rh * val w := mul_le_mul_of_nonneg_left dw r0
  refine ⟨f, ?_, ?_, ?_, yb⟩
  · rw [v]; exact roundAt_nonneg p0
  · linarith only [e.2, p1]
  · have q : y * d ≤ val Rh * d + val Rh / 2 ^ 120 := by
      have := mul_le_mul_of_nonneg_right yb d0
      have h2 : val Rh * d ≤ val Rh * (1 / 2 ^ 79) := mul_le_mul_of_nonneg_left d1 r0
      linarith only [this, h2, r0]
    -- the rounding of `Rh·w` loses at most `2^-53` of `Rh·(d + 2^-101)`
    have m0 : 0 ≤ val Rh * (d + 1 / 2 ^ 101) :=
      mul_nonneg r0 (add_nonneg d0 (by positivity))
    have le : val Rh * (d + 1 / 2 ^ 101) * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 ≤ val (Rh * w) := by
      have h1 : val Rh * (d + 1 / 2 ^ 101) * (1 - 1 / 2 ^ 53) ≤
          val Rh * val w * (1 - 1 / 2 ^ 53) := mul_le_mul_of_nonneg_right m (by norm_num)
      have h2 := (abs_le.1 (rn_bound (val Rh * val w) (le_of_eq (abs_of_nonneg p0)))).1
      rw [← v] at h2
      linarith only [h1, h2]
    have h3 : val Rh * d ≤ val Rh * (1 / 2 ^ 79) := mul_le_mul_of_nonneg_left d1 r0
    linarith only [le, q, h3, lo]

/-- For `w > 16` the width is `+∞` or at least `8`. -/
private theorem eps_big {Rh w : Binary64} (fRh : Fin64 Rh) (fw : Fin64 w) (lo : 1 / 2 ≤ val Rh)
    (w16 : 16 < val w) : (Fin64 (Rh * w) ∧ 8 ≤ val (Rh * w)) ∨ Rh * w = posInf := by
  have p : 8 ≤ val Rh * val w :=
    le_trans (by norm_num) (mul_le_mul lo w16.le (by norm_num) (le_trans (by norm_num) lo))
  rcases mul_ovf fRh fw (lt_of_lt_of_le (by norm_num) p) with ⟨f, v⟩ | ⟨h, -⟩
  · refine .inl ⟨f, ?_⟩
    have := Model.roundAt_mono fmt p
    rw [roundAt_of_onGrid (by simpa using onGrid_int 8 (by norm_num))] at this
    rw [v]; exact this
  · exact .inr h

private theorem word64_inj {a b : Binary64} (h : word64 a = word64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, this, ExecFloat.Binary.ofNatBits_toNatBits b]

/-- For `w > 16` the two ends differ. -/
private theorem ends_ne {Rh Rl w : Binary64} (fRh : Fin64 Rh) (fRl : Fin64 Rl) (fw : Fin64 w)
    (lo : 1 / 2 ≤ val Rh) (hi : val Rh ≤ 2) (al : |val Rl| ≤ val Rh / 2 ^ 50)
    (w16 : 16 < val w) : Rh + (Rl + Rh * w) ≠ Rh + (Rl - Rh * w) := by
  have al' : |val Rl| ≤ 1 := al.trans (by linarith only [hi])
  obtain ⟨a1, a2⟩ := abs_le.1 al'
  rcases eps_big fRh fw lo w16 with ⟨fe, he⟩ | he
  swap
  · rw [he, add_posInf fRl, add_posInf fRh, sub_posInf fRl, add_negInf fRh]
    decide +kernel
  intro h
  set eps := Rh * w with heps
  clear_value eps
  have g4 : Model.roundAt fmt 4 = 4 :=
    roundAt_of_onGrid (by simpa using onGrid_int 4 (by norm_num))
  have g0 : Model.roundAt fmt 0 = 0 := roundAt_of_onGrid onGrid_zero
  -- the upper end is at least `4`
  have up : Rh + (Rl + eps) = posInf ∨ (Fin64 (Rh + (Rl + eps)) ∧ 4 ≤ val (Rh + (Rl + eps))) := by
    rcases add_ovf fRl fe (by linarith only [a1, he]) with ⟨f1, v1⟩ | ⟨h1, -⟩
    · have t : 4 ≤ val (Rl + eps) := by
        rw [v1, ← g4]; exact Model.roundAt_mono fmt (by linarith only [a1, he])
      rcases add_ovf fRh f1 (by linarith only [t, lo]) with ⟨f2, v2⟩ | ⟨h2, -⟩
      · refine .inr ⟨f2, ?_⟩
        rw [v2, ← g4]; exact Model.roundAt_mono fmt (by linarith only [t, lo])
      · exact .inl h2
    · exact .inl (by rw [h1, add_posInf fRh])
  -- the lower end is at most `4`, or `-∞`
  have dn : Rh + (Rl - eps) = negInf ∨ (Fin64 (Rh + (Rl - eps)) ∧ val (Rh + (Rl - eps)) < 4) := by
    have fne : Fin64 (-eps) := neg_fin fe
    have s : val Rl + val (-eps) ≤ 0 := by rw [val_neg fe]; linarith only [a2, he]
    rw [sub_eq_add_neg64]
    rcases add_nonpos fRl fne s with ⟨f1, v1⟩ | h1
    swap
    · exact .inl (by rw [h1, add_negInf fRh])
    by_cases hs : 0 ≤ val Rh + val (Rl + -eps)
    · rcases add_ovf fRh f1 hs with ⟨f2, v2⟩ | ⟨-, h2⟩
      · refine .inr ⟨f2, ?_⟩
        have : val (Rh + (Rl + -eps)) ≤ 2 := by
          rw [v2, show (2 : ℝ) = Model.roundAt fmt 2 from
            (roundAt_of_onGrid (by simpa using onGrid_int 2 (by norm_num))).symm]
          exact Model.roundAt_mono fmt (by linarith only [v1, hi])
        linarith only [this]
      · have : (64 : ℝ) ≤ (Model.posMaxFinite fmt).toReal := by rw [posMax_eq]; norm_num
        linarith only [h2, this, v1, hi]
    · rcases add_nonpos fRh f1 (le_of_lt (not_le.1 hs)) with ⟨f2, v2⟩ | h2
      · exact .inr ⟨f2, by linarith only [v2]⟩
      · exact .inl h2
  have n1 : posInf ≠ negInf := by decide +kernel
  have n2 : ¬ Fin64 posInf := by decide +kernel
  have n3 : ¬ Fin64 negInf := by decide +kernel
  rcases up with u1 | ⟨u1, u2⟩ <;> rcases dn with d1 | ⟨d1, d2⟩
  · exact n1 (u1.symm.trans (h.trans d1))
  · rw [← h, u1] at d1; exact n2 d1
  · rw [h, d1] at u1; exact n3 u1
  · rw [h] at u2; linarith only [u2, d2]

/-! ## The words -/

theorem round_cr {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl) (fw : Fin64 w)
    (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hne : ddRoundW E Q Xh Xl w ≠ wUnd) :
    RN64 (ofW64 (ddRoundW E Q Xh Xl w)) ((2 : ℝ) ^ X) := by
  unfold ddRoundW at hne ⊢
  by_cases hg : (decide (d64 wM1021 < Xh) && decide (Xh < d64 wDd1022)) = true
  swap
  · rw [ite_eq_right hg] at hne; exact absurd rfl hne
  rw [ite_eq_left hg] at hne ⊢
  obtain ⟨K, Rh, Rl, sb, d, eq, hsc, fRh, fRl, lo, hi, al, d0, d1, dw, herr, X1, X2, K1, K2⟩ :=
    setup hE hQ fXh fXl hXl hdX hX hw hg
  rw [eq] at hne ⊢
  dsimp only at hne ⊢
  split at hne
  swap
  · exact absurd rfl hne
  rename_i ht
  rw [ite_eq_left ht]
  rw [decide_eq_true_eq] at ht
  have he := word64_inj ht
  have w16 : val w ≤ 16 := by
    by_contra hc
    exact ends_ne fRh fRl fw lo hi al (not_le.1 hc) he
  set y := (2 : ℝ) ^ (X - K) with hy
  have y0 : 0 ≤ y := (Mathri.Real.two_rpow_pos _).le
  obtain ⟨fe, e0, e1, e2, yb⟩ := eps_small fRh fw lo hi al y0 d0 d1 dw herr w16
  set eps := Rh * w with heps
  clear_value eps
  have al' : |val Rl| ≤ 1 := al.trans (by linarith only [hi])
  obtain ⟨a1, a2⟩ := abs_le.1 al'
  obtain ⟨b1, b2⟩ := abs_le.1 al
  obtain ⟨c1', c2'⟩ := abs_le.1 herr
  have s1 : |val Rl - val eps| ≤ 34 := abs_le.2 ⟨by linarith only [a1, e1],
    by linarith only [a2, e0]⟩
  have s2 : |val Rl + val eps| ≤ 34 := abs_le.2 ⟨by linarith only [a1, e0],
    by linarith only [a2, e1]⟩
  have f1 : Fin64 (Rl - eps) := sub_fin fRl fe (fin_of_le (s1.trans (by norm_num)))
  have f2 : Fin64 (Rl + eps) := add_fin fRl fe (fin_of_le (s2.trans (by norm_num)))
  have v1 := sub_val f1
  have v2 := add_val f2
  have r1 := abs_le.1 (rn_bound _ s1)
  have r2 := abs_le.1 (rn_bound _ s2)
  rw [← v1] at r1
  rw [← v2] at r2
  have s3 : |val Rh + val (Rl - eps)| ≤ 48 :=
    abs_le.2 ⟨by linarith only [r1.1, a1, e1, lo], by linarith only [r1.2, a2, e0, hi]⟩
  have s4 : |val Rh + val (Rl + eps)| ≤ 48 :=
    abs_le.2 ⟨by linarith only [r2.1, a1, e0, lo], by linarith only [r2.2, a2, e1, hi]⟩
  have f3 : Fin64 (Rh + (Rl - eps)) := add_fin fRh f1 (fin_of_le (s3.trans (by norm_num)))
  have f4 : Fin64 (Rh + (Rl + eps)) := add_fin fRh f2 (fin_of_le (s4.trans (by norm_num)))
  -- the errors of `Rl ∓ eps`
  have small : ∀ z t : ℝ, |z| ≤ val Rh / 2 ^ 50 + val eps →
      t = Model.roundAt fmt z → |t - z| ≤ (val Rh / 2 ^ 50 + val eps) / 2 ^ 53 + 1 / 2 ^ 200 :=
    fun z t h ht => ht ▸ rn_bound z h
  have q1 := abs_le.1 (small _ _ (abs_le.2 ⟨by linarith only [b1, e0],
    by linarith only [b2, e0]⟩) v1)
  have q2 := abs_le.1 (small _ _ (abs_le.2 ⟨by linarith only [b1, e0],
    by linarith only [b2, e0]⟩) v2)
  have key : y * d + (val Rh / 2 ^ 50 + val eps) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val eps := by
    have h1 : val eps * (1 - 1 / 2 ^ 53) ≥ (y * d + val Rh / 2 ^ 102) * (1 - 1 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_right e2 (by norm_num)
    have h2 : y * d ≤ val Rh * (1 + 1 / 2 ^ 49) * (1 / 2 ^ 79) :=
      mul_le_mul yb d1 d0 (by linarith only [lo])
    linarith only [h1, h2, lo]
  have l1 : val Rh + val (Rl - eps) ≤ y := by linarith only [q1.2, c2', key]
  have l2 : y ≤ val Rh + val (Rl + eps) := by linarith only [q2.1, c1', key]
  have m1 := Model.roundAt_mono fmt l1
  have m2 := Model.roundAt_mono fmt l2
  rw [← add_val f3] at m1
  rw [← add_val f4, he] at m2
  have vlb : val (Rh + (Rl - eps)) = Model.roundAt fmt y := le_antisymm m1 m2
  obtain ⟨g1, g2⟩ := cr_scale (X := X) (ie := K) (by
    have : (1023 : ℝ) ≤ 1024 - 1 / 2 ^ 45 := by norm_num
    exact X2.trans this) (by linarith only [X1]) K1 K2 f3 vlb
  have eW : ofW64 (word64 (Rh + (Rl - eps)) + ((sb >>> 12) <<< 52)) =
      (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (Rh + (Rl - eps))) + BitVec.ofInt 64 (K * 2 ^ 52)).toNat : Binary64) := by
    rw [hsc]
  rw [eW]
  have small2 : |(2 : ℝ) ^ X| < ovf64 := by
    rw [abs_of_pos (Mathri.Real.two_rpow_pos _), ovf64_def]
    have := Mathri.Real.two_rpow_le X2
    refine this.trans_lt ?_
    rw [show (1023 : ℝ) = ((1023 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]
    norm_num
  exact ⟨fun _ => ⟨g1, g2⟩, fun h => absurd h (not_le.2 small2)⟩

theorem round_in {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {Q : DdWords}
    (hQ : ddQOK Q = true) {Xh Xl w : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl) (fw : Fin64 w)
    (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) {X dX : ℝ} (hdX : dX ≤ 1 / 2 ^ 80)
    (hX : |val Xh + val Xl - X| ≤ dX)
    (hw : Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val w)
    (hne : ddRoundInW E Q Xh Xl w ≠ wUnd) :
    (ddRoundInW E Q Xh Xl w).toNat < 2 ^ 63 ∧
      InN64 (ddRoundInW E Q Xh Xl w).toNat ((2 : ℝ) ^ X) := by
  unfold ddRoundInW at hne ⊢
  by_cases hg : (decide (d64 wM1021 < Xh) && decide (Xh < d64 wDd1022)) = true
  swap
  · rw [ite_eq_right hg] at hne; exact absurd rfl hne
  rw [ite_eq_left hg] at hne ⊢
  obtain ⟨K, Rh, Rl, sb, d, eq, hsc, fRh, fRl, lo, hi, al, d0, d1, dw, herr, X1, X2, K1, K2⟩ :=
    setup hE hQ fXh fXl hXl hdX hX hw hg
  rw [eq] at hne ⊢
  dsimp only at hne ⊢
  split at hne
  swap
  · exact absurd rfl hne
  rename_i ht
  rw [ite_eq_left ht]
  rw [decide_eq_true_eq] at ht
  have al' : |val Rl| ≤ 1 / 2 ^ 49 := al.trans (by linarith only [hi])
  obtain ⟨a1, a2⟩ := abs_le.1 al'
  obtain ⟨b1, b2⟩ := abs_le.1 al
  -- `y = RN(Rh + Rl)`, `d' = (Rh - y) + Rl = Rh + Rl - y`
  have s0 : |val Rh + val Rl| ≤ 3 :=
    abs_le.2 ⟨by linarith only [a1, lo], by linarith only [a2, hi]⟩
  have fy : Fin64 (Rh + Rl) := add_fin fRh fRl (fin_of_le (s0.trans (by norm_num)))
  have vy := add_val fy
  have ry := abs_le.1 (rn_bound _ s0)
  rw [← vy] at ry
  set y := Rh + Rl with hyd
  clear_value y
  have y1 : val Rh / 2 ≤ val y := by linarith only [ry.1, b1, lo]
  have y2 : val y ≤ 2 * val Rh := by linarith only [ry.2, b2, lo]
  have s1 : |val Rh - val y| ≤ 1 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [ry.1, ry.2, a1, a2]
  have ft : Fin64 (Rh - y) := sub_fin fRh fy (fin_of_le (s1.trans (by norm_num)))
  have vt : val (Rh - y) = val Rh - val y := by
    rw [sub_val ft]
    exact sterbenz (onGrid_val fRh) (onGrid_val fy) (by linarith only [y1])
      (by linarith only [y2])
  have s2 : |val (Rh - y) + val Rl| ≤ 2 := by
    rw [vt]; refine (abs_add_le _ _).trans ((add_le_add s1 al').trans (by norm_num))
  have fd : Fin64 (Rh - y + Rl) := add_fin ft fRl (fin_of_le (s2.trans (by norm_num)))
  have vd : val (Rh - y + Rl) = val Rh + val Rl - val y := by
    rw [add_val fd, vt]
    have g := add_err_onGrid (onGrid_val fRh) (onGrid_val fRl)
    rw [← vy] at g
    rw [show val Rh - val y + val Rl = val Rh + val Rl - val y by ring]
    exact roundAt_of_onGrid g
  set dd := Rh - y + Rl with hdd
  clear_value dd
  obtain ⟨fab, vab⟩ := absF_spec fd
  have w16 : val w ≤ 16 := by
    by_contra hc
    have dsm : |val dd| ≤ 1 := by
      rw [vd]
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [ry.1, ry.2]
    rcases eps_big fRh fw lo (not_le.1 hc) with ⟨fe, he⟩ | he
    · have := (lt_iff fe fab).1 ht
      rw [vab] at this
      linarith only [this, he, dsm]
    · rw [he] at ht
      exact not_posInf_lt fab ht
  set t := (2 : ℝ) ^ (X - K) with htd
  have t0 : 0 ≤ t := (Mathri.Real.two_rpow_pos _).le
  obtain ⟨fe, e0, e1, e2, yb⟩ := eps_small fRh fw lo hi al t0 d0 d1 dw herr w16
  have lt1 := (lt_iff fe fab).1 ht
  rw [vab] at lt1
  have far : |val Rh + val Rl - t| < |val dd| := by
    refine lt_of_le_of_lt (herr.trans ?_) lt1
    linarith only [e2, lo]
  have dne : val dd ≠ 0 := abs_pos.1 (lt_of_le_of_lt (abs_nonneg _) far)
  -- the scaled values
  have pk : (0 : ℝ) < 2 ^ K := two_zpow_pos K
  have eX : (2 : ℝ) ^ X = t * 2 ^ K := by
    rw [htd, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have e1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have td : |val Rh + val Rl - t| ≤ t * (1 / 2 ^ 79) :=
    herr.trans (mul_le_mul_of_nonneg_left d1 t0)
  have tq : 1 / 4 ≤ t := by
    have := (abs_le.1 td).2
    linarith only [this, a1, lo, t0]
  have Rge : t * (1 - 1 / 2 ^ 79) ≤ val Rh + val Rl := by
    have := (abs_le.1 td).1
    linarith only [this]
  have Rle : val Rh + val Rl ≤ t * (1 + 1 / 2 ^ 79) := by
    have := (abs_le.1 td).2
    linarith only [this]
  have hR : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val Rh + val Rl| := by
    refine le_trans (e1022.trans ?_) (le_abs_self _)
    linarith only [a1, lo]
  have low : (2 : ℝ) ^ (-1022 : ℤ) * (4 / 3) ≤ t * 2 ^ K := by
    rw [← eX]
    have h1 := Mathri.Real.two_rpow_le
      (show ((-1022 : ℤ) : ℝ) + 1 / 2 ≤ X by push_cast; linarith only [X1])
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int] at h1
    have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    exact (mul_le_mul_of_nonneg_left h2 (two_zpow_pos _).le).trans h1
  have m1022 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
  have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ X := by
    rw [eX]
    generalize (2 : ℝ) ^ (-1022 : ℤ) = μ at low m1022 ⊢
    linarith only [low, m1022]
  have hRK : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(val Rh + val Rl) * 2 ^ K| := by
    refine le_trans ?_ (le_abs_self _)
    have h1 := mul_le_mul_of_nonneg_right Rge pk.le
    generalize (2 : ℝ) ^ (-1022 : ℤ) = μ at low m1022 ⊢
    linarith only [h1, low, m1022]
  have hsc2 := roundAt_mul_two_zpow K hR hRK
  rw [← vy] at hsc2
  have ry' := abs_le.1 (rn_bound (val Rh + val Rl) (B := 3) s0)
  rw [← vy] at ry'
  have yl : t * (7 / 8) ≤ val y := by linarith only [ry'.1, Rge, tq]
  have yu : val y ≤ t * (3 / 2) := by linarith only [ry'.2, Rle, tq]
  have vyK : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y * 2 ^ K := by
    have h1 := mul_le_mul_of_nonneg_right yl pk.le
    generalize (2 : ℝ) ^ (-1022 : ℤ) = μ at low m1022 ⊢
    linarith only [h1, low, m1022]
  have vyU : val y * 2 ^ K < 2 ^ (1024 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right yu pk.le
    have h2 : t * 2 ^ K ≤ 2 ^ (1023 : ℤ) := by
      rw [← eX, ← Mathri.Real.two_rpow_int]
      exact Mathri.Real.two_rpow_le (by push_cast; exact X2)
    have h3 : (2 : ℝ) ^ (1024 : ℤ) = 2 * 2 ^ (1023 : ℤ) := by
      rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    have h4 : (0 : ℝ) < 2 ^ (1023 : ℤ) := two_zpow_pos _
    linarith only [h1, h2, h3, h4]
  have m52 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y := le_trans (e1022.trans (by norm_num))
    (by linarith only [yl, tq] : (1 / 8 : ℝ) ≤ val y)
  obtain ⟨fc, vc⟩ := scale_word fy K m52 vyK vyU
  set c := (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
    BitVec.ofInt 64 (K * 2 ^ 52)).toNat : Binary64) with hcd
  have wc : word64 c = word64 y + ((sb >>> 12) <<< 52) := by
    rw [hsc, hcd]
    unfold word64
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _)]
    apply BitVec.eq_of_toNat_eq
    simp
  clear_value c
  rw [← wc]
  have c0 : 0 < val c := by
    rw [vc]; exact lt_of_lt_of_le (two_zpow_pos _) vyK
  have vcR : val c = Model.roundAt fmt ((val Rh + val Rl) * 2 ^ K) := by
    rw [vc, hsc2]
  have en : EnclX (endsF c (word64 dd)).1 (endsF c (word64 dd)).2 ((2 : ℝ) ^ X) := by
    refine enclX_near fc c0 (nearest_of_rn vcR) ?_ ?_ ?_
    · rw [eX, vc, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos pk]
      refine mul_lt_mul_of_pos_right ?_ pk
      rw [abs_sub_comm, ← vd]; exact far
    · have e : (val Rh + val Rl) * 2 ^ K - val c = val dd * 2 ^ K := by
        rw [vc, vd]; ring
      rw [e]
      exact signW_bits fd (fun h => absurd h dne) (fun h => mul_pos h pk)
        (fun h => mul_neg_of_neg_of_pos h pk)
    · rw [abs_of_pos (Mathri.Real.two_rpow_pos _)]
      refine le_trans ?_ big
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have dnz : (word64 dd).toNat % 2 ^ 63 ≠ 0 := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    exact word_nonzero fd dne
  refine ⟨?_, inN_of_endsF fc c0 dnz en⟩
  obtain ⟨w0, w1⟩ := word_pos fc c0
  have hW : (word64 c).toNat = ExecFloat.Binary.toNatBits c := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have hb : (word64 dd >>> 63).toNat ≤ 1 := by
    have := (word64 dd).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  rw [BitVec.toNat_sub_of_le]
  · omega
  · rw [BitVec.le_def, hW]; omega

end Mathri.Exp2.DdExp
