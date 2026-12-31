/-
`mathri_atan2_in` without FMA in every rounding mode (`Mathri.AnyModeIn`). Where the FMA-free program
of `Mathri.Atan2.F64.AnyMode.NoFma.Fn` has `(h, l)` unscaled, the rounding test of
`Mathri.F64.endsDDIR` takes the ends from it. Elsewhere, the slow path
(`Mathri.Atan2.F64.AnyMode.NoFma.InSlow`) runs.
-/
module

public import Mathri.Atan2.F64.AnyMode.NoFma.Spec
public import Mathri.Atan2.F64.AnyMode.NoFma.InSlow
public import Mathri.Atan2.F64.IN.Inst
public import Mathri.Atan2.Promise
public import Mathri.Atan2.EndsIn
public import Mathri.Promise.AnyModeIn
public import Mathri.IR.LinMode
import Mathri.Atan2.F64.AnyMode.Spec
import all Mathri.Atan2.F64.IN.TailSpec
import all Mathri.Atan2.F64.IN.Fn
import all Mathri.Atan2.F64.IN.GenSpec
import all Mathri.Atan2.F64.IN.Spec
import Mathri.Atan2.F64.Spec
import Mathri.F64.EndsX
import Mathri.F64.Special
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan2 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (atan2R)
open Mathri.Atan (a64Pool wPI2h wPIh)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The function -/

/-- The slow path, or the ends by the rounding test on `(h, l)`. -/
noncomputable def inF (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  if (nfBad y x).toNat < (1#64).toNat then
    if (bits64 (nfSc y x)).toNat < (0x3ff0000000000000#64).toNat then inSlowF m y x
    else endsDD m (ExecFloat.Binary.ofNatBits wAoE) (nfHL m y x).1 (nfHL m y x).2 (inSlowF m y x)
  else inSlowF m y x

/-- The slow path by a call. -/
def inSlowCall {Γ : List Ty} (y x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2_in_slow_any_nf" .cold inSlowIR
    (.tcons y (.tcons x .tnil))

private theorem inSlowCall_evalM (m : Mode) {Γ : List Ty} (y x : Exp Γ .f64) (ρ : Env Γ) :
    (inSlowCall y x).evalM m a64Pool ρ =
      ((inSlowF m (y.evalM m a64Pool ρ) (x.evalM m a64Pool ρ)).1,
        (inSlowF m (y.evalM m a64Pool ρ) (x.evalM m a64Pool ρ)).2, ()) :=
  inSlow_evalM m _ _

/-- The program, on `[x, y]`. -/
def inIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In the caller's rounding mode, without FMA: the ends by the rounding test on h + l,") <|
  .note (.rem "or by the slow path (integer accurate path) where that does not decide.") <|
  nfCall (v# 1) (v# 0)
    (.ite (.expect (.ult (v# 3) (.word 1#64)) true)
      (.ite (.expect (.ult (.bits64 (v# 2)) (.word 0x3ff0000000000000#64)) false)
        (inSlowCall (v# 5) (v# 4))
        (endsDDIR wAoE (inSlowCall (v# 9) (v# 8))))
      (inSlowCall (v# 5) (v# 4)))

/-- The interval program. -/
def inFn : Fn2DI := ⟨"mathri_atan2_in", inIR⟩

theorem inFn_runM (m : Mode) (y x : Binary64) : inFn.runM m y x = inF m y x := by
  have key : inIR.evalM m a64Pool (.cons x (.cons y .nil)) = ((inF m y x).1, (inF m y x).2, ()) := by
    simp only [inIR, Exp.evalM, Env.get, nfCall_evalM, inSlowCall_evalM, decide_eq_true_eq]
    unfold inF
    split_ifs
    · rfl
    · refine endsDDIR_evalM m wAoE _ _ _ _ (inSlowF m y x) fun d ub lb w => ?_
      rw [show (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = a64Pool from rfl,
        inSlowCall_evalM]
      rfl
    · rfl
  have hp : (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = a64Pool := rfl
  unfold Fn2DI.runM inFn
  dsimp only
  rw [hp, key]

/-- Where the test is taken, the factor is `1`. -/
private theorem sc_one {y x : Binary64} (hb : (nfBad y x).toNat < (1#64).toNat)
    (hs : ¬ (bits64 (nfSc y x)).toNat < (0x3ff0000000000000#64).toNat) : val (nfSc y x) = 1 := by
  have one : (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 := by decide
  have d1 : val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨-, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    rw [show d64 0x3ff0000000000000 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl, v,
      Rat.cast_one]
  cases hx : nfFarX y x
  · have e : nfSc y x = d64 0x3ff0000000000000 := by
      unfold nfSc; rw [hx, ite_eq_right (by decide), one]
    rw [e, d1]
  -- far with `x > 0`: the factor is below `1`
  exfalso
  have deep : nfDeep y x = false := by
    cases hd : nfDeep y x
    · rfl
    unfold nfBad at hb
    simp only [hx, hd, ite_true] at hb
    split_ifs at hb <;> simp at hb
  have far : nfFar y x = true := by
    unfold nfFarX at hx
    exact (Bool.and_eq_true _ _ ▸ hx).1
  have e1 : (0x0400000000000000#64).toNat < (nfEw y x).toNat := of_decide_eq_true far
  have e2 : ¬ (0x3fb0000000000000#64).toNat < (nfEw y x).toNat := of_decide_eq_false deep
  rw [show (0x0400000000000000#64).toNat = 0x0400000000000000 by decide] at e1
  rw [show (0x3fb0000000000000#64).toNat = 0x3fb0000000000000 by decide] at e2
  apply hs
  have w : (0x3ff0000000000000#64 - nfEw y x).toNat = 0x3ff0000000000000 - (nfEw y x).toNat := by
    rw [BitVec.toNat_sub, one]; omega
  have e : nfSc y x = d64 (0x3ff0000000000000#64 - nfEw y x).toNat := by
    unfold nfSc; rw [hx, deep, ite_eq_left rfl, ite_eq_right (by decide)]
  rw [e, sp64_bits, bits_lt64 _ (by omega), w, one]
  omega

/-- **`atan2_in` without FMA keeps its promise in every rounding mode.** -/
theorem inFn_spec (m : Mode) : Atan2Spec64In (inFn.runM m) := by
  have g : Atan2Spec64In (Mathri.Atan2.F64.IN.Inst.atan2_inNoFma.fn.run) :=
    Mathri.Atan2.F64.IN.Inst.atan2_inNoFma.sound
  refine spec64In_of (g := Mathri.Atan2.F64.IN.Inst.atan2_inNoFma.fn.run) (fun y x => ?_) g
  rw [inFn_runM]
  have gv : Mathri.Atan2.F64.IN.Inst.atan2_inNoFma.fn.run y x =
      atan2GIn (a2GenIn false Mathri.Atan.F64.XData.W inAcc) y x :=
    atan2InFn_run (fm := false) _ _ _ y x
  by_cases h : Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0
  · obtain ⟨fy, fx, y0, x0⟩ := h
    refine .inr ⟨fy, fx, y0, x0, ?_⟩
    have slow := inSlow_enclX m fy fx y0 x0
    unfold inF
    split_ifs with hb hs
    · exact slow
    · obtain ⟨-, -, -, -, K, -, -, -, vs, v, ev, -, -, -, -, H⟩ := nf_hl m hb
      have K0 : (2 : ℝ) ^ K = 1 := by rw [← vs, sc_one hb hs]
      rw [K0, mul_one] at ev
      rw [ev]
      exact endsDD_enclX m H (ev ▸ slow)
    · exact slow
  · -- the general case is not reached
    refine .inl ?_
    have eq : inSlowF m y x = atan2GIn (a2GenIn false Mathri.Atan.F64.XData.W inAcc) y x := by
      unfold inSlowF atan2GIn a2MagIn
      dsimp only
      have key : ¬ (¬ (bits64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat ∧
          (bits64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat ∧
          ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat ∧
          (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) := by
        rintro ⟨y1, y2, x1, x2⟩
        have ok : ∀ z : Binary64, ¬ (bits64 z &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat →
            (bits64 z &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat →
            aoOk z = true := by
          intro z z1 z2
          unfold aoOk
          rw [decide_eq_true_eq, BitVec.toNat_sub, show (1#64).toNat = 1 from rfl,
            show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff by decide]
          rw [show (1#64).toNat = 1 from rfl] at z1
          rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 by decide] at z2
          have : (absW z) = bits64 z &&& 0x7fffffffffffffff#64 := rfl
          rw [this]; omega
        obtain ⟨fy, y0, -⟩ := ao_ok (ok y y1 y2)
        obtain ⟨fx, x0, -⟩ := ao_ok (ok x x1 x2)
        exact h ⟨fy, fx, y0, x0⟩
      split_ifs
      all_goals first
        | exact absurd ⟨by assumption, by assumption, by assumption, by assumption⟩ key
        | rfl
    have ev : inF m y x = inSlowF m y x := by
      unfold inF
      split_ifs with hb hs
      · rfl
      · obtain ⟨fy, fx, y0, x0, -⟩ := nf_hl m hb
        exact absurd ⟨fy, fx, y0, x0⟩ h
      · rfl
    rw [ev, eq, gv]

/-- `mathri_atan2_in` without FMA in every rounding mode. -/
def inAny : AnyModeIn where
  F := atan2In
  onRun f := Atan2Spec64In f
  promise_iff f := by
    show Atan2Spec64In f.run ↔ Atan2Spec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := inFn
  implThm := "Mathri.Atan2.F64.AnyMode.inFn_spec"
  anyMode := inFn_spec
  theorem_ := "Mathri.Atan2.F64.AnyMode.inFn_spec"

end Mathri.Atan2.F64.AnyMode
