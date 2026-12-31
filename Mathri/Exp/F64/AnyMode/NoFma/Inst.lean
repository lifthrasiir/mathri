/-
The binary64 `exp` of the directed modes without FMA on every `x` (`wide`): the program of every mode
(`Mathri.Exp.expnAnyIR`) for `2^-56 ≤ |x| < 512`, the accurate path of `exp_cr` next to the ends of the range
(`Mathri.Exp2.wideFn`). `mathri_exp_p0` … `_p49` run it outside round-to-nearest (`Mathri.AltMode64`,
`Mathri.Registry.altModes64NoFma`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Faith
public import Mathri.Exp2.F64.AnyMode.NoFma.Wide
public import Mathri.Exp.F64.AnyMode.Inst
public import Mathri.Exp.F64.QuickInst
import Mathri.Exp.F64.CR.AccRed
import Mathri.Exp.F64.CR.LinAcc
import Mathri.Exp.F64.Spec
import Mathri.F64.Tight
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `expnAnyIR` in any context. -/
theorem expnAnyIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (expnAnyIR T).evalM m pool (.cons x ρ) = expnAny T m x := by
  unfold expnAnyIR expnAny expTQ expSB expZ expK expS anyTF anyTrF expnQF fixNoFma expIdxIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, ↓reduceIte, d64]
  rfl

/-- **Within `2^p` ulp in every mode of C**: `f` keeps it in round-to-nearest, and `g` keeps the
faithful promise in the directed modes, on every input. -/
theorem exp_alt64_wide {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : ExpSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ExpSpec64 (g.runM m) 0)
    (m : Mode) (hm : m.InC) : ExpSpec64 (f.runAlt64 g wEvery64 m) p := by
  have key : ∀ x : Binary64, (f.runAlt64 g wEvery64 m x = f.run x) ∨
      (f.runAlt64 g wEvery64 m x = g.runM m x ∧ (m = .down ∨ m = .up ∨ m = .towardZero)) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with hc
    · refine .inr ⟨rfl, ?_⟩
      rcases hm with h | h
      · exact absurd h hc.1
      · exact h
    · exact .inl rfl
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hf
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases key x with he | ⟨he, hd⟩ <;> rw [he]
    · exact hp0 x hx h1024
    obtain ⟨f1, e1⟩ := (hg m hd).1 x hx h1024
    refine ⟨f1, e1.trans ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
    have h0 : 0 ≤ ulp (Real.exp (val x)) :=
      le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
    rw [zpow_zero]
    exact mul_le_mul_of_nonneg_right h1 h0
  · rcases key x with he | ⟨he, hd⟩ <;> rw [he]
    · exact hhi x hx h
    exact (hg m hd).2.1 x hx h
  · rcases key x with he | ⟨he, hd⟩ <;> rw [he]
    · exact hlo x hx h
    exact (hg m hd).2.2.1 x hx h
  · rcases key x with he | ⟨he, hd⟩ <;> rw [he]
    · exact hnan x hx
    exact (hg m hd).2.2.2.1 x hx
  · rcases key inf64 with he | ⟨he, hd⟩ <;> rw [he]
    · exact hinf
    exact (hg m hd).2.2.2.2.1
  · rcases key ninf64 with he | ⟨he, hd⟩ <;> rw [he]
    · exact hninf
    exact (hg m hd).2.2.2.2.2

private theorem loE_margin : (6554261109157969 : ℝ) / 2 ^ 43 ≤ (1075 - 1 / 2 ^ 100) * Real.log 2 := by
  have h : (6554261109157969 / 2 ^ 43 : ℚ) ≤ (1075 - 1 / 2 ^ 100) * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this
  have hL := ln2_lo_le
  nlinarith only [this, hL]

/-- A binary64 above `-1075·log 2` is at least `-(1075 - 2^-100)·log 2`. -/
private theorem exp_lo_margin {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x) :
    -(1075 - 1 / 2 ^ 100) * Real.log 2 ≤ val x := by
  have hL := Mathri.Real.log2_pos
  rcases le_or_gt 0 (val x) with h0 | h0
  · nlinarith only [h0, hL]
  have hw := toNatBits_lt64 x
  rcases lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x40874910d52d3052 with h | h
  · have hb := word_le hx (c := 0x40874910d52d3051) (by norm_num) (by omega)
    rw [wordAbs_loE', abs_of_neg h0] at hb
    linarith only [hb, loE_margin]
  · have hb := word_ge hx (c := 0x40874910d52d3052) (by norm_num) (by omega)
    rw [wordAbs_loE, abs_of_neg h0] at hb
    linarith only [hb, loE_ge, hlo]

/-- The accurate path of `exp_cr` is faithful by its error bound, without the TMD axiom. -/
theorem accE_faith {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) {I : ℕ}
    (hI : AE64Inst I) {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x)
    (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    Fin64 (accFE I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      |val (accFE I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) - Real.exp (val x)| ≤
        ulp (Real.exp (val x)) := by
  have hl := Mathri.Real.log2_pos
  have hhi' : val x < 1024 * Real.log 2 := by nlinarith only [hhi, hl]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec hI hx hlo hhi' htiny
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  set Y := ae64Red I (ExecFloat.Binary.toNatBits x) with hYd
  set X := val x / Real.log 2 with hXd
  have hX1 : -(1075 - 1 / 2 ^ 100) ≤ X := by
    rw [hXd, le_div_iff₀ hl]; exact exp_lo_margin hx hlo
  have hX2 : X ≤ 1024 - 1 / 2 ^ 45 := by rw [hXd, div_le_iff₀ hl]; exact hhi
  have hie1 : 973 ≤ Y / 2 ^ 128 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ Y := by push_cast; nlinarith only [hY2, hX1]
    exact_mod_cast this
  have hie2 : Y / 2 ^ 128 ≤ 3071 := by
    have : (Y : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by push_cast; nlinarith only [hY1, hX2]
    have : Y < 3072 * 2 ^ 128 := by exact_mod_cast this
    omega
  have hm := accCallG_model "exp_accurate" hL (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (YV := Y) (fun ρ₀ xb => by
      have := gRedEY_spec ρ₀ (xb := xb) (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) hI
        (by rw [hw]; exact hE1) (by rw [hw]; exact hE2)
      rwa [hw] at this) hie1 hie2
  unfold accFE
  rw [Mathri.Real.exp_eq_two_rpow, show accCallE I D [] = accCallG "exp_accurate" (gRedEY I) D [] from rfl, hm]
  exact a64AccY_faith hD hY1 hY2 hie1 hie2 hX2

end Mathri.Exp

namespace Mathri.Exp.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The program, printed as `name`. -/
def wide (name : String) : Fn1D :=
  wideFn wHiE64 wLoE64 wExpAny (expnAnyIR Exp2.F64.AnyMode.Data.T512)
    (accCallE F64.Inst.I Mathri.Exp2.F64.Data.D _) false name

private theorem exp_le_m1075 {X : ℝ} (h : X ≤ -1075 * Real.log 2) : Real.exp X ≤ 2 ^ (-1075 : ℤ) := by
  rw [Mathri.Real.exp_eq_two_rpow, ← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  rw [div_le_iff₀ Mathri.Real.log2_pos]
  exact h

/-- **Faithful in the directed modes on every input**, with the ends of `ExpSpecEnds64`. -/
theorem wide_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    ExpSpec64 ((wide name).runM m) 0 := by
  have run : (wide name).runM m = wideF wExpAny (expnAny Exp2.F64.AnyMode.Data.T512 m)
      (e64ShellG wHiE64 wLoE64 (fun x => accFE F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))) := by
    funext x
    refine wideFn_runM m name (fun y => expnAnyIR_evalM _ _ _ _ _) (fun y ax => ?_)
      (by decide) (by decide) (by decide) x
    rw [Exp.evalM_of_noRnd _ _ _ (accCallG_noRnd _ _ _ _)]
    exact accCallE_ir _ _ _ _ _
  rw [run]
  have hfar := wideF_far expAny_cond (expnAny Exp2.F64.AnyMode.Data.T512 m)
    (e64ShellG wHiE64 wLoE64 (fun x => accFE F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))
  obtain ⟨e1, e2, e3, e4, e5⟩ := efShell_ends (fun x => accFE F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))
  have hL := Real.log_two_gt_d9
  refine ⟨fun x hx hhi => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  rotate_left
  · rw [hfar.1 x (le_trans (by linarith only [h, hL] : (690 : ℝ) ≤ val x) (le_abs_self _))]; exact e1 x hx h
  · rw [hfar.1 x (le_trans (by linarith only [h, hL] : (690 : ℝ) ≤ -val x) (neg_le_abs _))]; exact e2 x hx h
  · rw [hfar.2 x fun hc => Bool.false_ne_true
      ((FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx).symm.trans hc)]
    exact e3 x hx
  · rw [hfar.2 inf64 (by decide)]; exact e4
  · rw [hfar.2 ninf64 (by decide)]; exact e5
  rw [zpow_zero, one_mul]
  by_cases hc : alt64Cond wExpAny x ∧ ¬alt64Cond wTiny64 x
  · rw [show wideF wExpAny _ _ x = expnAny Exp2.F64.AnyMode.Data.T512 m x from ite_eq_left hc]
    exact expnAny_spec Exp2.F64.AnyMode.Data.tab512OK hm hx (expAny_cond hc.1).2
  rw [show wideF wExpAny (expnAny Exp2.F64.AnyMode.Data.T512 m) _ x = e64ShellG wHiE64 wLoE64 _ x from ite_eq_right hc]
  have h0 := Real.exp_pos (val x)
  rcases efShell_fin (fun x => accFE F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) hx hhi with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he]
    obtain ⟨fz, vz⟩ := zero64_spec
    refine ⟨fz, ?_⟩
    rw [vz, zero_sub, abs_neg, abs_of_pos h0]
    have h1 := exp_le_m1075 hl
    have h2 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 := ulp64_ge_min (Real.exp (val x))
    linarith only [h1, h2, h3]
  · rw [he]
    obtain ⟨f1, v1⟩ := wOne64_spec
    refine ⟨f1, ?_⟩
    have ht' : |Real.exp (val x) - 1| ≤ 1 / 2 ^ 55 := by
      have := Real.abs_exp_sub_one_le (x := val x) (by linarith only [ht])
      linarith only [this, ht]
    have hg := ulp_ge (Real.exp (val x))
    rw [abs_of_pos h0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
    rw [v1, abs_sub_comm]
    refine ht'.trans ?_
    have := abs_le.1 ht'
    linarith only [this.1, hg]
  · rw [he]
    exact accE_faith Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK F64.Inst.instI hx hl hX ht

/-- `c`, with `wide` (printed as `name`) outside round-to-nearest. -/
def alt (c : CertifiedExp) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp, expOn64, fun _ a => by cases a <;> exact Iff.rfl, ofExp c, wide name, wEvery64,
    fun m hm => exp_alt64_wide hp c.sound (wide_spec name) m hm, thm⟩

def p0 : AltMode64 :=
  alt F64.QuickInst.p0NoFma le_rfl "mathri_exp_p0_any" "Mathri.Exp.F64.AnyMode.NoFma.Inst.p0"
def p1 : AltMode64 :=
  alt F64.QuickInst.p1NoFma zero_le_one "mathri_exp_p1_any" "Mathri.Exp.F64.AnyMode.NoFma.Inst.p1"
def p4 : AltMode64 :=
  alt F64.QuickInst.p4NoFma (by decide) "mathri_exp_p4_any" "Mathri.Exp.F64.AnyMode.NoFma.Inst.p4"
def p30 : AltMode64 :=
  alt F64.QuickInst.p30NoFma (by decide) "mathri_exp_p30_any" "Mathri.Exp.F64.AnyMode.NoFma.Inst.p30"
def p49 : AltMode64 :=
  alt F64.QuickInst.p49NoFma (by decide) "mathri_exp_p49_any" "Mathri.Exp.F64.AnyMode.NoFma.Inst.p49"

end Mathri.Exp.F64.AnyMode.NoFma.Inst
