/-
The binary64 `exp10` of the directed modes without FMA on every `x` (`wide`): the program of every mode
(`Mathri.Exp10.e10nAnyIR`) for `2^-56 ≤ |x| < 256`, the accurate path of `exp10_cr` next to the ends of the range
(`Mathri.Exp2.wideFn`). `mathri_exp10_p0` … `_p49` run it outside round-to-nearest (`Mathri.AltMode64`,
`Mathri.Registry.altModes64NoFma`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Faith
public import Mathri.Exp2.F64.AnyMode.NoFma.Wide
public import Mathri.Exp10.F64.QuickInst
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.CR.LinAcc
import Mathri.Exp10.F64.CR.LinRed
public import Mathri.Exp2.F64.Inst
import Mathri.Exp10.F64.Spec
import Mathri.Exp10.F64.CR.AccRed
import Mathri.Exp10.Real
import Mathri.F64.Tight
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `e10nAnyIR` in any context. -/
theorem e10nAnyIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (e10nAnyIR T).evalM m pool (.cons x ρ) = e10nAny T m x := by
  unfold e10nAnyIR e10nAny e10TQ e10SB e10Z e10K e10S anyTF anyTrF e10nQF fixNoFma e10IdxIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, ↓reduceIte, d64]
  rfl

/-- **Within `2^p` ulp in every mode of C**: `f` keeps it in round-to-nearest, and `g` keeps the
faithful promise in the directed modes, on every input. -/
theorem exp10_alt64_wide {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Exp10Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → Exp10Spec64 (g.runM m) 0)
    (m : Mode) (hm : m.InC) : Exp10Spec64 (f.runAlt64 g wEvery64 m) p := by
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
    have h0 : 0 ≤ ulp ((10 : ℝ) ^ val x) :=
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

/-- The accurate path of `exp10_cr` is faithful by its error bound, without the TMD axiom. -/
theorem accE10_faith {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true) {I : ℕ}
    (hI : AE10Inst I) {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x * (Real.log 10 / Real.log 2))
    (hhi : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    Fin64 (accFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) ∧
      |val (accFE10 I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) - (10 : ℝ) ^ val x| ≤
        ulp ((10 : ℝ) ^ val x) := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have hlo' := e10_lo_margin hx hlo
  set X := val x * (Real.log 10 / Real.log 2) with hXd
  have hab : |X| < 1075 := abs_lt.2 ⟨by linarith only [hlo], by linarith only [hhi]⟩
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae10Red_spec hI hx hab htiny
  set Y := Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) with hYd
  have hie1 : 973 ≤ Y / 2 ^ 128 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ Y := by push_cast; nlinarith only [hY2, hlo']
    exact_mod_cast this
  have hie2 : Y / 2 ^ 128 ≤ 3071 := by
    have : (Y : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by push_cast; nlinarith only [hY1, hhi]
    have : Y < 3072 * 2 ^ 128 := by exact_mod_cast this
    omega
  have hm := accCallG_model "exp10_accurate" hL (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (YV := Y) (fun ρ₀ xb => by
      have := gRedE10Y_spec ρ₀ (xb := xb) (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) hI
        (by rw [hw]; exact hE1) (by rw [hw]; exact hE2)
      rwa [hw] at this) hie1 hie2
  unfold accFE10
  rw [exp10_eq_two_rpow, show accCallE10 I D [] = accCallG "exp10_accurate" (Mathri.Exp.gRedEY I) D [] from rfl, hm]
  exact a64AccY_faith hD hY1 hY2 hie1 hie2 hhi

end Mathri.Exp10

namespace Mathri.Exp10.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Exp10 Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- Stop at 256 for a power-of-two bound on the shifted word range. -/
def wWide : BitVec 64 := 0x4070000000000000#64

private theorem wWide_cond {x : Binary64} (h : alt64Cond wWide x) : Fin64 x ∧ |val x| < 300 :=
  e10Any_cond (lt_of_lt_of_le h (by decide : wWide.toNat ≤ wExp10Any.toNat))

/-- The program, printed as `name`. -/
def wide (name : String) : Fn1D :=
  wideFn wHiT64 wLoT64 wWide (e10nAnyIR Exp2.F64.AnyMode.Data.T512)
    (accCallE10 F64.Inst.I Mathri.Exp2.F64.Data.D _) false name

private theorem tiny {x : ℝ} (h : |x| < 1 / 2 ^ 56) : |(10 : ℝ) ^ x - 1| ≤ 6 / 2 ^ 56 := by
  have hw : |x * Real.log 10| ≤ 3 / 2 ^ 56 := by
    rw [abs_mul, abs_of_pos log10_pos]
    have : Real.log 10 ≤ 3 := by
      have := ln10_mem.2
      have h2 : (ln10Hi : ℝ) ≤ 3 := by unfold ln10Hi; norm_num
      linarith only [this, h2]
    have := mul_le_mul h.le this log10_pos.le (by norm_num)
    linarith only [this]
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have := Real.abs_exp_sub_one_le (x := x * Real.log 10) (by linarith only [hw])
  linarith only [this, hw]

/-- **Faithful in the directed modes on every input**, with the ends of `Exp10SpecEnds64`. -/
theorem wide_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Exp10Spec64 ((wide name).runM m) 0 := by
  have run : (wide name).runM m = wideF wWide (e10nAny Exp2.F64.AnyMode.Data.T512 m)
      (e64ShellG wHiT64 wLoT64 (fun x => accFE10 F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))) := by
    funext x
    refine wideFn_runM m name (fun y => e10nAnyIR_evalM _ _ _ _ _) (fun y ax => ?_)
      (by decide) (by decide) (by decide) x
    rw [Exp.evalM_of_noRnd _ _ _ (accCallG_noRnd _ _ _ _)]
    exact accCallE10_ir _ _ _ _ _
  rw [run]
  have hfar := wideF_far wWide_cond (e10nAny Exp2.F64.AnyMode.Data.T512 m)
    (e64ShellG wHiT64 wLoT64 (fun x => accFE10 F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))
  obtain ⟨e1, e2, e3, e4, e5⟩ := e10Shell_ends (fun x => accFE10 F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))
  have hL := Real.log_two_gt_d9
  have hL10 : Real.log 10 ≤ 2302585093 / 10 ^ 9 := by
    have := ln10_mem.2
    have h2 : (ln10Hi : ℝ) ≤ 2302585093 / 10 ^ 9 := by unfold ln10Hi; norm_num
    linarith only [this, h2]
  refine ⟨fun x hx hhi => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  rotate_left
  · rw [hfar.1 x (le_trans (by nlinarith only [h, hL, hL10, log10_pos] : (300 : ℝ) ≤ val x) (le_abs_self _))]; exact e1 x hx h
  · rw [hfar.1 x (le_trans (by nlinarith only [h, hL, hL10, log10_pos] : (300 : ℝ) ≤ -val x) (neg_le_abs _))]; exact e2 x hx h
  · rw [hfar.2 x fun hc => Bool.false_ne_true
      ((FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx).symm.trans hc)]
    exact e3 x hx
  · rw [hfar.2 inf64 (by decide)]; exact e4
  · rw [hfar.2 ninf64 (by decide)]; exact e5
  rw [zpow_zero, one_mul]
  by_cases hc : alt64Cond wWide x ∧ ¬alt64Cond wTiny64 x
  · rw [show wideF wWide _ _ x = e10nAny Exp2.F64.AnyMode.Data.T512 m x from ite_eq_left hc]
    exact e10nAny_spec Exp2.F64.AnyMode.Data.tab512OK hm hx (wWide_cond hc.1).2
  rw [show wideF wWide (e10nAny Exp2.F64.AnyMode.Data.T512 m) _ x = e64ShellG wHiT64 wLoT64 _ x from ite_eq_right hc]
  have hhi' := mul_log10_lt_iff.1 hhi
  have h0 := exp10_pos (val x)
  rcases e10Shell_fin (fun x => accFE10 F64.Inst.I Mathri.Exp2.F64.Data.D
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) hx hhi' with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he]
    obtain ⟨fz, vz⟩ := zero64_spec
    refine ⟨fz, ?_⟩
    rw [vz, zero_sub, abs_neg, abs_of_pos h0]
    have h1 : (10 : ℝ) ^ val x ≤ 2 ^ (-1074 : ℤ) := by
      rw [exp10_eq_two_rpow, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hl])
    have h3 := ulp64_ge_min ((10 : ℝ) ^ val x)
    linarith only [h1, h3]
  · rw [he]
    obtain ⟨f1, v1⟩ := wOne64_spec
    refine ⟨f1, ?_⟩
    have ht' := tiny ht
    have hg := ulp_ge ((10 : ℝ) ^ val x)
    rw [abs_of_pos h0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
    rw [v1, abs_sub_comm]
    refine ht'.trans ?_
    have := abs_le.1 ht'
    linarith only [this.1, hg]
  · rw [he]
    exact accE10_faith Mathri.Exp2.F64.Inst.dataOK Mathri.Exp2.F64.Inst.linOK F64.Inst.instI hx hl hX ht

/-- `c`, with `wide` (printed as `name`) outside round-to-nearest. -/
def alt (c : CertifiedExp10) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp10, exp10On64, fun _ a => by cases a <;> exact Iff.rfl, ofExp10 c, wide name, wEvery64,
    fun m hm => exp10_alt64_wide hp c.sound (wide_spec name) m hm, thm⟩

def p0 : AltMode64 :=
  alt F64.QuickInst.p0NoFma le_rfl "mathri_exp10_p0_any" "Mathri.Exp10.F64.AnyMode.NoFma.Inst.p0"
def p1 : AltMode64 :=
  alt F64.QuickInst.p1NoFma zero_le_one "mathri_exp10_p1_any" "Mathri.Exp10.F64.AnyMode.NoFma.Inst.p1"
def p4 : AltMode64 :=
  alt F64.QuickInst.p4NoFma (by decide) "mathri_exp10_p4_any" "Mathri.Exp10.F64.AnyMode.NoFma.Inst.p4"
def p30 : AltMode64 :=
  alt F64.QuickInst.p30NoFma (by decide) "mathri_exp10_p30_any" "Mathri.Exp10.F64.AnyMode.NoFma.Inst.p30"
def p49 : AltMode64 :=
  alt F64.QuickInst.p49NoFma (by decide) "mathri_exp10_p49_any" "Mathri.Exp10.F64.AnyMode.NoFma.Inst.p49"

end Mathri.Exp10.F64.AnyMode.NoFma.Inst
