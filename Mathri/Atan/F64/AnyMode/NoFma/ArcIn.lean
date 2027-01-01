/-
The binary64 `asin_in` and `acos_in` of every rounding mode without FMA, on the double-doubles
`Mathri.Atan.anfAsinHL` and `anfAcosHL`: the shell of `Mathri.F64.endsDD` with the accurate paths of
`asin_in` and `acos_in`, which are in integer arithmetic. The other inputs take the ends of the
round-to-nearest programs, which are constants or `x`.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.ArcSpec
public import Mathri.Atan.F64.IN.Inst
public import Mathri.F64.InShellM
import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.IN.Strict
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan

open _root_.Real Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

private theorem anfArc_acc_noRnd (name : String) (b : Exp [.u64] .f64) (h : b.noRnd = true)
    (Γ : List Ty) : (F64.CR.Inst.accCall name b Γ).noRnd = true := by
  simp only [F64.CR.Inst.accCall, Exp.noRnd, Bool.and_true]; exact h

/-- Both ends NaN. -/
def anfArcNaNIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "nan" (.note (.rem "|x| > 1 or NaN: both ends are NaN.")
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- `asin_in` outside `2^-26 ≤ |x| < 1`. -/
def anfAsinRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3e50000000000000#64))
    (.note (.rem "|x| < 2^-26: asin x is just beyond x, so the ends are x and its neighbour away \
        from zero (zeros: both are x).")
      (.let_ "x" (v# 2) (.let_ "e" (v# 2) endsSIR)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.note (.rem "|x| = 1: asin x = +-pi/2.") (.ult (v# 1) (.word 0x8000000000000000#64)))
        (.tcons (.f64 wPI2h) (.tcons (.f64 wPI2hU) .tnil))
        (.tcons (.f64 wNPI2hU) (.tcons (.f64 wNPI2h) .tnil)))
      anfArcNaNIR)

/-- `acos_in` outside `2^-55 ≤ |x| < 1`. -/
def anfAcosRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.note (.rem "|x| < 2^-55: acos x is just above RN(pi/2).")
      (.tcons (.f64 wPI2h) (.tcons (.f64 wPI2hU) .tnil)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.note (.rem "|x| = 1: acos x is 0 or pi.") (.ult (v# 1) (.word 0x8000000000000000#64)))
        (.tcons (.f64 wZero64) (.tcons (.f64 wZero64) .tnil))
        (.tcons (.f64 wPIh) (.tcons (.f64 wPIhU) .tnil)))
      anfArcNaNIR)

/-- `2^-26 ≤ |x| < 1`, on the words. -/
def anfAsinMidIR : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 0) (.word 0x3e50000000000000#64)) (.word 0x01a0000000000000#64)

/-- `2^-55 ≤ |x| < 1`, on the words. -/
def anfAcosMidIR : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 0) (.word 0x3c80000000000000#64)) (.word 0x0370000000000000#64)

/-- `asin_in` of every rounding mode on the program `hlB` of a double-double near `asin x`, a call `hn`. -/
def asinInOfFn (hlB : Exp [.f64] (.tup [.f64, .f64])) (hn name : String) : Fn1DI :=
  ⟨name, inShellIR "asin_in: the two neighboring doubles around asin x, the lower one first. The float \
      operations may round in any mode." anfAsinMidIR
    (.call (ps := [.f64]) (params := ["x"]) hn .hot hlB (.tcons (v# 2) .tnil)) wAmE
    (truncEndsIR (.let_ "ux" (v# 7)
      (F64.CR.Inst.accCall "asin_accurate_in" F64.IN.Inst.asinBody _))) anfAsinRestIR⟩

/-- `asin_in` without FMA. -/
def anfAsinInFn (name : String) : Fn1DI := asinInOfFn anfAsinHLIR "asin_hl_any_nf" name

/-- `acos_in` of every rounding mode on the program `hlB` of a double-double near `acos x`, a call `hn`. -/
def acosInOfFn (hlB : Exp [.f64] (.tup [.f64, .f64])) (hn name : String) : Fn1DI :=
  ⟨name, inShellIR "acos_in: the two neighboring doubles around acos x, the lower one first. The float \
      operations may round in any mode." anfAcosMidIR
    (.call (ps := [.f64]) (params := ["x"]) hn .hot hlB (.tcons (v# 2) .tnil)) wAmE
    (truncEndsIR (.let_ "ux" (v# 7)
      (F64.CR.Inst.accCall "acos_accurate_in" F64.IN.Inst.acosBody _))) anfAcosRestIR⟩

/-- `acos_in` without FMA. -/
def anfAcosInFn (name : String) : Fn1DI := acosInOfFn anfAcosHLIR "acos_hl_any_nf" name

private theorem anfAsin_mid_eval (x : Binary64) :
    anfAsinMidIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 := by
  simp only [anfAsinMidIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem anfAcos_mid_eval (x : Binary64) :
    anfAcosMidIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 := by
  simp only [anfAcosMidIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem anfAsin_rest_eval (acc : BitVec 64 → Binary64) (x : Binary64)
    (h : ¬ (997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52)) :
    ((anfAsinRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
      (anfAsinRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) =
      asin64SqInF false acc x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  unfold asin64SqInF
  rw [sp64_absW]
  simp only [anfAsinRestIR, anfArcNaNIR, env3, Exp.evalP, Env.get, decide_eq_true_eq,
    endsSIR_eval, F64.word64_abs_toNat, hw, wOne64, BitVec.toNat_ofNat]
  split_ifs <;> first | rfl | omega

private theorem anfAcos_rest_eval (acc : BitVec 64 → Binary64) (x : Binary64)
    (h : ¬ (968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52)) :
    ((anfAcosRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
      (anfAcosRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) =
      acos64SqInF false acc x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  unfold acos64SqInF
  rw [sp64_absW]
  simp only [anfAcosRestIR, anfArcNaNIR, env3, Exp.evalP, Env.get, decide_eq_true_eq,
    F64.word64_abs_toNat, hw, wOne64, BitVec.toNat_ofNat]
  split_ifs <;> first | rfl | omega

/-- **`asin_in` in the mode `m`** on a double-double `HL` near `asin x` (axiom `Mathri.TMD.asin_in_tmd`). -/
theorem asinInOf_spec (m : Mode) {hlB : Exp [.f64] (.tup [.f64, .f64])} {HL : Binary64 → Binary64 × Binary64}
    (hB : ∀ x, hlB.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HL x).1, (HL x).2, ()))
    (hS : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 1 → Fin64 (HL x).1 ∧ Fin64 (HL x).2 ∧
      |val (HL x).1 + val (HL x).2 - Real.arcsin (val x)| ≤ 11 / 2 ^ 66 * |Real.arcsin (val x)| ∧
      |val (HL x).2| ≤ |Real.arcsin (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ |Real.arcsin (val x)|) (hn name : String) :
    AsinSpec64In ((asinInOfFn hlB hn name).runM m) := by
  have run : ∀ x, (asinInOfFn hlB hn name).runM m x = _ := fun x =>
    inShellIR_cases m rfl (by
        simp only [truncEndsIR, Exp.noRnd, anfArc_acc_noRnd _ F64.IN.Inst.asinBody
          (compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _), Bool.true_and]; rfl) rfl name x
      (h := (HL x).1) (l := (HL x).2) (hB x)
      (S := truncEnds (asinAccInF F64.CR.AccData.D (bits64 x)))
      fun d ub lb w => truncEndsIR_eval _ _ rfl
  have old : AsinSpec64In (asin64SqInF false (asinAccInF F64.CR.AccData.D)) :=
    asin64SqInF_spec F64.IN.Inst.accInAsin
  have out : ∀ x, ¬ (997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52) →
      (asinInOfFn hlB hn name).runM m x = asin64SqInF false (asinAccInF F64.CR.AccData.D) x := by
    intro x h
    rw [run, ite_eq_right (mt (anfAsin_mid_eval x).1 h)]
    exact anfAsin_rest_eval _ x h
  have mid : ∀ x, Fin64 x → 997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 →
      EnclX ((asinInOfFn hlB hn name).runM m x).1 ((asinInOfFn hlB hn name).runM m x).2 (Real.arcsin (val x)) := by
    intro x hx h1 h2
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    have hhi := abs_lt_of_word hx (T := 1023) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 by norm_num] at hlo
    rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at hhi
    rw [run, ite_eq_left ((anfAsin_mid_eval x).2 ⟨h1, h2⟩)]
    obtain ⟨f1, f2, er, el, v0⟩ := hS hx (le_trans (by norm_num) hlo) hhi
    have v1 : |Real.arcsin (val x)| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith only [Real.neg_pi_div_two_le_arcsin (val x),
        Real.arcsin_le_pi_div_two (val x), Real.pi_le_four]
    obtain ⟨-, hE⟩ := F64.IN.Inst.accInAsin x hx hlo hhi
    refine endsDD_enclX m (anf_dd f1 f2 er el v0 v1) (asin_strict hx hE (fun e => ?_) hhi.le)
    rw [e, abs_zero] at hlo; norm_num at hlo
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h : 997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52
    · exact mid x hx h.1 h.2
    · rw [out x h]; exact old.1 x hx hx1
  · rw [out x]
    · exact old.2.1 x hx
    · intro h
      have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
      have := abs_lt_of_word fx (T := 1023) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at this
      exact hx ⟨fx, this.le⟩
  · rw [out x (by have := sp64_zero hx h0; omega)]
    exact old.2.2 x hx h0

/-- **`asin_in` without FMA in the mode `m`** (axiom `Mathri.TMD.asin_in_tmd`). -/
theorem anfAsinIn_spec (name : String) (m : Mode) : AsinSpec64In ((anfAsinInFn name).runM m) :=
  asinInOf_spec m (HL := anfAsinHL m) (anfAsinHLIR_evalM m _) (anfAsinHL_spec m) _ name

/-- **`acos_in` in the mode `m`** on a double-double `HL` near `acos x` (axiom `Mathri.TMD.acos_in_tmd`). -/
theorem acosInOf_spec (m : Mode) {hlB : Exp [.f64] (.tup [.f64, .f64])} {HL : Binary64 → Binary64 × Binary64}
    (hB : ∀ x, hlB.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HL x).1, (HL x).2, ()))
    (hS : ∀ {x : Binary64}, Fin64 x → |val x| < 1 → Fin64 (HL x).1 ∧ Fin64 (HL x).2 ∧
      |val (HL x).1 + val (HL x).2 - Real.arccos (val x)| ≤ 11 / 2 ^ 66 * |Real.arccos (val x)| ∧
      |val (HL x).2| ≤ |Real.arccos (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 40 ≤ |Real.arccos (val x)|) (hn name : String) :
    AcosSpec64In ((acosInOfFn hlB hn name).runM m) := by
  have run : ∀ x, (acosInOfFn hlB hn name).runM m x = _ := fun x =>
    inShellIR_cases m rfl (by
        simp only [truncEndsIR, Exp.noRnd, anfArc_acc_noRnd _ F64.IN.Inst.acosBody
          (compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _), Bool.true_and]; rfl) rfl name x
      (h := (HL x).1) (l := (HL x).2) (hB x)
      (S := truncEnds (acosAccInF F64.CR.AccData.D (bits64 x)))
      fun d ub lb w => truncEndsIR_eval _ _ rfl
  have old : AcosSpec64In (acos64SqInF false (acosAccInF F64.CR.AccData.D)) :=
    acos64SqInF_spec F64.IN.Inst.accIn
  have out : ∀ x, ¬ (968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52) →
      (acosInOfFn hlB hn name).runM m x = acos64SqInF false (acosAccInF F64.CR.AccData.D) x := by
    intro x h
    rw [run, ite_eq_right (mt (anfAcos_mid_eval x).1 h)]
    exact anfAcos_rest_eval _ x h
  have mid : ∀ x, Fin64 x → 968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 →
      EnclX ((acosInOfFn hlB hn name).runM m x).1 ((acosInOfFn hlB hn name).runM m x).2 (Real.arccos (val x)) := by
    intro x hx h1 h2
    have hlo := (le_abs_of_word hx (T := 968) (by norm_num) (by omega)).1
    have hhi := abs_lt_of_word hx (T := 1023) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((968 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 55 by norm_num] at hlo
    rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at hhi
    rw [run, ite_eq_left ((anfAcos_mid_eval x).2 ⟨h1, h2⟩)]
    obtain ⟨f1, f2, er, el, v0⟩ := hS hx hhi
    have v1 : |Real.arccos (val x)| ≤ 4 := by
      rw [abs_of_nonneg (Real.arccos_nonneg _)]
      exact (Real.arccos_le_pi _).trans Real.pi_le_four
    obtain ⟨-, hE⟩ := F64.IN.Inst.accIn x hx hlo hhi
    refine endsDD_enclX m (anf_dd f1 f2 er el v0 v1) (acos_strict hx hE ⟨hhi.le, fun e => ?_⟩)
    rw [e, abs_one] at hhi; exact lt_irrefl _ hhi
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · by_cases h : 968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52
    · exact mid x hx h.1 h.2
    · rw [out x h]; exact old.1 x hx hx1
  · rw [out x]
    · exact old.2 x hx
    · intro h
      have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
      have := abs_lt_of_word fx (T := 1023) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at this
      exact hx ⟨fx, this.le⟩

/-- **`acos_in` without FMA in the mode `m`** (axiom `Mathri.TMD.acos_in_tmd`). -/
theorem anfAcosIn_spec (name : String) (m : Mode) : AcosSpec64In ((anfAcosInFn name).runM m) :=
  acosInOf_spec m (HL := anfAcosHL m) (anfAcosHLIR_evalM m _) (anfAcosHL_spec m) _ name

end Mathri.Atan
