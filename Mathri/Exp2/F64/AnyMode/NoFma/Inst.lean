/-
The binary64 `exp2` of the directed modes without FMA on every `x` (`wide`): the program of every mode
(`Mathri.Exp2.anynFastIR`) for `2^-56 ≤ |x| < 1000`, the accurate path of `exp2_cr` next to the ends of the range
(`Mathri.Exp2.wideFn`). `mathri_exp2_p0` … `_p49` run it outside round-to-nearest (`Mathri.AltMode64`,
`Mathri.Registry.altModes64NoFma`).
-/
module

public import Mathri.Exp2.F64.AnyMode.NoFma.Faith
public import Mathri.Exp2.F64.AnyMode.NoFma.Wide
public import Mathri.Exp2.F64.QuickInst
public import Mathri.Exp2.F64.Inst
import Mathri.Exp2.F64.CR.AccRed
import Mathri.Exp2.F64.Spec
import Mathri.F64.Tight
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `anynFastIR` in any context. -/
theorem anynFastIR_evalM (m : Mode) (pool : Nat → Binary32) (W : E64Words) (T : List (BitVec 64))
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (anynFastIR W T).evalM m pool (.cons x ρ) = anynFast W T m x := by
  unfold anynFastIR anynFast anynTQ anyR anySB anyTF anyTrF anynPF fixNoFma anyHeadIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get]
  rfl

/-- **Within `2^p` ulp in every mode of C**: `f` keeps it in round-to-nearest, and `g` keeps the
faithful promise in the directed modes, on every input. -/
theorem exp2_alt64_wide {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Exp2Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → Exp2Spec64 (g.runM m) 0)
    (m : Mode) (hm : m.InC) : Exp2Spec64 (f.runAlt64 g wEvery64 m) p := by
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
    have h0 : 0 ≤ ulp ((2 : ℝ) ^ val x) :=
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

end Mathri.Exp2

namespace Mathri.Exp2.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The program, printed as `name`. -/
def wide (name : String) : Fn1D :=
  wideFn wHi64 wLo64 wAny (anynFastIR Exp2.F64.Data.W AnyMode.Data.T512)
    (accCall Exp2.F64.Data.D _) true name

/-- **Faithful in the directed modes on every input**, with the ends of `Exp2SpecEnds64`. -/
theorem wide_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Exp2Spec64 ((wide name).runM m) 0 := by
  have run : (wide name).runM m = wideF wAny (anynFast Exp2.F64.Data.W AnyMode.Data.T512 m)
      (e64ShellG wHi64 wLo64 (fun x => Exp2.F64.Inst.accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))) := by
    funext x
    refine wideFn_runM m name (fun y => anynFastIR_evalM _ _ _ _ _ _) (fun y ax => ?_)
      (by decide) (by decide) (by decide) x
    rw [Exp.evalM_of_noRnd _ _ _ (accCallG_noRnd _ _ _ _)]
    exact accCall_ir _ _ _ _
  rw [run]
  have hfar := wideF_far any_cond (anynFast Exp2.F64.Data.W AnyMode.Data.T512 m)
    (e64ShellG wHi64 wLo64 (fun x => Exp2.F64.Inst.accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))))
  obtain ⟨e1, e2, e3, e4, e5⟩ := e64Shell_ends (fun x => Exp2.F64.Inst.accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))
  refine ⟨fun x hx hhi => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  rotate_left
  · rw [hfar.1 x (le_trans (by linarith only [h] : (1000 : ℝ) ≤ val x) (le_abs_self _))]; exact e1 x hx h
  · rw [hfar.1 x (le_trans (by linarith only [h] : (1000 : ℝ) ≤ -val x) (neg_le_abs _))]; exact e2 x hx h
  · rw [hfar.2 x fun hc => Bool.false_ne_true
      ((FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx).symm.trans hc)]
    exact e3 x hx
  · rw [hfar.2 inf64 (by decide)]; exact e4
  · rw [hfar.2 ninf64 (by decide)]; exact e5
  rw [zpow_zero, one_mul]
  by_cases hc : alt64Cond wAny x ∧ ¬alt64Cond wTiny64 x
  · rw [show wideF wAny _ _ x = anynFast Exp2.F64.Data.W AnyMode.Data.T512 m x from ite_eq_left hc]
    exact anynFast_spec AnyMode.Inst.inst hm hx (any_cond hc.1).2
  rw [show wideF wAny (anynFast Exp2.F64.Data.W AnyMode.Data.T512 m) _ x = e64ShellG wHi64 wLo64 _ x from ite_eq_right hc]
  have h0 : (0 : ℝ) < 2 ^ val x := Mathri.Real.two_rpow_pos _
  rcases e64Shell_fin (fun x => Exp2.F64.Inst.accF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) hx hhi with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, ht, he⟩
  · change e64ShellG wHi64 wLo64 _ x = _ at he
    rw [he]
    obtain ⟨fz, vz⟩ := zero64_spec
    refine ⟨fz, ?_⟩
    rw [vz, zero_sub, abs_neg, abs_of_pos h0]
    have h1 : (2 : ℝ) ^ val x ≤ 2 ^ (-1074 : ℤ) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hl])
    have h3 := ulp64_ge_min ((2 : ℝ) ^ val x)
    linarith only [h1, h3]
  · change e64ShellG wHi64 wLo64 _ x = _ at he
    rw [he]
    obtain ⟨f1, v1⟩ := wOne64_spec
    refine ⟨f1, ?_⟩
    have ht' : |(2 : ℝ) ^ val x - 1| ≤ 1 / 2 ^ 55 := by
      rw [Mathri.Real.two_rpow_eq]
      have hL := Mathri.Real.log2_pos
      have hL1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith only [this]
      have ha : |val x * Real.log 2| ≤ 1 / 2 ^ 56 := by
        rw [abs_mul, abs_of_pos hL]
        exact le_trans (mul_le_mul ht.le hL1 hL.le (by norm_num)) (by norm_num)
      have := Real.abs_exp_sub_one_le (x := val x * Real.log 2) (ha.trans (by norm_num))
      linarith only [this, ha]
    have hg := ulp_ge ((2 : ℝ) ^ val x)
    rw [abs_of_pos h0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
    rw [v1, abs_sub_comm]
    refine ht'.trans ?_
    have := abs_le.1 ht'
    linarith only [this.1, hg]
  · change e64ShellG wHi64 wLo64 _ x = _ at he
    rw [he]
    have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
    obtain ⟨h1, h2, h3, h4⟩ := a64_domain (D := Exp2.F64.Data.D) hx hl hhi ht
    have hmd := accCall_model Exp2.F64.Inst.linOK (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
      (by rw [hw]; exact h1) (by rw [hw]; exact h2) (by rw [hw]; exact h3) (by rw [hw]; exact h4)
    rw [hw] at hmd
    change Fin64 (Exp2.F64.Inst.accF _) ∧ |val (Exp2.F64.Inst.accF _) - _| ≤ _
    unfold Exp2.F64.Inst.accF
    rw [hmd]
    exact a64Acc_faith Exp2.F64.Inst.dataOK hx hl hhi ht

/-- `c`, with `wide` (printed as `name`) outside round-to-nearest. -/
def alt (c : CertifiedExp2) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp2, exp2On64, fun _ a => by cases a <;> exact Iff.rfl, ofExp2 c, wide name, wEvery64,
    fun m hm => exp2_alt64_wide hp c.sound (wide_spec name) m hm, thm⟩

def p0 : AltMode64 :=
  alt F64.QuickInst.p0NoFma le_rfl "mathri_exp2_p0_any" "Mathri.Exp2.F64.AnyMode.NoFma.Inst.p0"
def p1 : AltMode64 :=
  alt F64.QuickInst.p1NoFma zero_le_one "mathri_exp2_p1_any" "Mathri.Exp2.F64.AnyMode.NoFma.Inst.p1"
def p4 : AltMode64 :=
  alt F64.QuickInst.p4NoFma (by decide) "mathri_exp2_p4_any" "Mathri.Exp2.F64.AnyMode.NoFma.Inst.p4"
def p49 : AltMode64 :=
  alt F64.QuickInst.p49NoFma (by decide) "mathri_exp2_p49_any" "Mathri.Exp2.F64.AnyMode.NoFma.Inst.p49"

end Mathri.Exp2.F64.AnyMode.NoFma.Inst
