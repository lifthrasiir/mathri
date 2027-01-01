/-
How the program writes a root `x` (`Enc`): `z ≈ x`, or `-z` with `z ≈ 1 - x`, told apart by the sign bit, a zero's too. The sign bit of a product
(`mul_sb`), of an absolute value (`absD_sb`).
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.EFT
public import Mathri.Special.GammaIncInv.F64.IrA
public import Mathri.Special.BetaincReg.F64.KerC
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.F64.EnclNeg
import Mathri.F64.Scale
import Mathri.Special.BetaincReg.F64.SmallE
import Mathri.F64.Sign
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaIncInv.F64 (absD)
open Mathri.Special.BetaincReg.F64

/-- `r` stands for `x` within `K` ulp: `x ≈ r` if its sign bit is clear, else `x ≈ 1 + r`. -/
def Enc (K : ℝ) (r : Binary64) (x : ℝ) : Prop :=
  Fin64 r ∧ (signBit r = false ∧ 0 ≤ val r ∧ |val r - x| ≤ K * ulp x ∨ signBit r = true ∧ val r ≤ 0 ∧ |1 + val r - x| ≤ K * ulp x)

/-- The sign bit as the model has it. -/
private theorem sb_model (x : Binary64) : signBit x = Model.signBit (ExecFloat.Binary.toModel x) := by
  obtain ⟨hs, -, -⟩ := fields_of_word (ExecFloat.Binary.toModel x)
  have hw := toNatBits_lt64 x
  have e : decide (ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1) = decide ((ExecFloat.Binary.toModel x).bits.toNat / 2 ^ 63 = 1) := rfl
  refine Eq.trans ?_ (e.trans hs.symm)
  unfold signBit
  exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩

/-- **The sign bit of a product** of finite numbers, zero or not. -/
theorem mul_sb {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) : signBit (a * b) = (signBit a != signBit b) := by
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite fa
  obtain ⟨e, he⟩ := Model.exists_toDyadic?_of_isFinite fb
  have h : Model.mul (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b) = Model.roundDyadic fmt (Model.mulDyadic d e) :=
    Model.mul_eq_roundDyadic hd he
  have h1 : Model.signBit (ExecFloat.Binary.toModel (a * b)) = (Model.mulDyadic d e).negative := by
    rw [ExecFloat.Binary.toModel_hMul]
    exact (congrArg Model.signBit h).trans (Model.signBit_roundDyadic (by decide) _)
  have h2 := Model.sign_eq_signBit_of_toDyadic?_some hd
  have h3 := Model.sign_eq_signBit_of_toDyadic?_some he
  refine (sb_model _).trans (h1.trans ?_)
  rw [show signBit a = d.negative from (sb_model a).trans h2.symm, show signBit b = e.negative from (sb_model b).trans h3.symm]
  rfl

/-- The sign bit of an absolute value is clear. -/
theorem absD_sb (x : Binary64) : signBit (absD x) = false := by
  unfold signBit absD
  rw [decide_eq_false_iff_not, not_le, toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)

/-- The sign bit of a positive number. -/
theorem sb_pos {x : Binary64} (fx : Fin64 x) (h : 0 < val x) : signBit x = false := by
  unfold signBit
  rw [decide_eq_false_iff_not]
  exact fun c => absurd ((val_word_sign x fx).2.1 c) (not_le.2 h)

/-- A clear sign bit is that of a number `≥ 0`. -/
theorem sb_nn {x : Binary64} (fx : Fin64 x) (h : signBit x = false) : 0 ≤ val x := by
  unfold signBit at h
  rw [decide_eq_false_iff_not] at h
  exact (val_word_sign x fx).1 (not_le.1 h)

/-- **A scaling** of a positive number has a clear sign bit, even where it is 0. -/
theorem scD_sb {k : BitVec 64} {K : ℤ} {v : Binary64} (hk : (k.toNat : ℤ) = K + 2048) (k0 : -1902 ≤ K) (k1 : K ≤ 1010) (fv : Fin64 v) (h0 : 0 < val v)
    (h4 : val v ≤ 4) : signBit (scD k v) = false := by
  have s1 : (k >>> 1).toNat = k.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have t1 : (((k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, s1, show (1024#64).toNat = 1024 from rfl]; omega
  have t2 : ((k - (k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, s1, show (1024#64).toNat = 1024 from rfl]; omega
  obtain ⟨f1, v1⟩ := smP2_ok t1 (by omega) (by omega)
  obtain ⟨f2, v2⟩ := smP2_ok t2 (by omega) (by omega)
  have p1 : (0 : ℝ) < val (smP2 ((k >>> 1) + 1024#64)) := by rw [v1]; positivity
  have p2 : (0 : ℝ) < val (smP2 (k - (k >>> 1) + 1024#64)) := by rw [v2]; positivity
  have g := mul_fin fv f1 (by
    rw [abs_of_pos (mul_pos h0 p1), v1]
    have e : (2 : ℝ) ^ (((k.toNat / 2 : ℕ) : ℤ) - 1024) ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine (mul_le_mul h4 e (by positivity) (by norm_num)).trans (le_of_eq ?_)
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num)
  unfold scD
  rw [mul_sb g f2, mul_sb fv f1, sb_pos fv h0, sb_pos f1 p1, sb_pos f2 p2]
  rfl

end Mathri.Special.BetaincInv.F64
