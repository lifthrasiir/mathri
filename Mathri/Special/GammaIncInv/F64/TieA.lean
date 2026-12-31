/-
The parts of the program for `a ≥ 1` (`se4T`, `fr4T`) are the forms with a proof (`serFR`, `fracR`).
-/
module

public import Mathri.Special.GammaIncInv.F64.IrB
public import Mathri.Special.GammaIncInv.F64.SerRows
public import Mathri.Special.GammaIncInv.F64.FracRows

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

private theorem run_eq (f : Bool) (T : Tabs) (r : BitVec 32) (s y : Binary64) :
    SL.run (SL.flat (if f then fo1F else fo1N)) ([s, y] ++ (rowF T r).co.map SL.word) =
      SL.run (fo1V f) (s :: y :: fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32)) := by rw [rowF_co]; rfl

private theorem ser1_eq (f : Bool) (T : Tabs) (a A ia sa x : Binary64) (r : BitVec 32) : ser1T f T a A ia sa x r false =
    (let s := if decide (r = 0#32) = true then (d64 4616189618054758400 - (A + A) - A) * ia else
        ma f (rd T.B (row32 T.fR r * 79#32 + 77#32)) ia (rd T.B (row32 T.fR r * 79#32 + 78#32))
     let y := d64 4607182418800017408 - ((A - (if decide (r = 4#32) = true then x + x + (x + x) else x + x)) + (A - (if decide (r = 4#32) = true then x + x + (x + x) else x + x))) /
        (A - (if decide (r = 4#32) = true then x else x * d64 4600877379321698714))
     let p := slF (fo1V f) 14 0 (s :: y :: fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32))
     let m := pMul f p.1 (p.2.1 + d64 0) (gPair f A ia sa).1 (gPair f A ia sa).2
     (m.1, m.2, ())) := by
  unfold ser1T
  simp only [bnd_one, Bool.false_eq_true, ite_false, gpairT_eq, pMulP_eq]
  rfl

private theorem serR_eq (f : Bool) (T : Tabs) (r : BitVec 32) (s y A ia : Binary64) : serR f (rowF T r).co s y A ia =
    (let p := slF (fo1V f) 14 0 (s :: y :: fVal T (row32 T.fR r * 112#32 + 1374#32) (row32 T.fR r * 79#32))
     pMul f p.1 (p.2.1 + d64 0) (gPair f A ia (ExecFloat.Binary.sqrt A)).1 (gPair f A ia (ExecFloat.Binary.sqrt A)).2) := by
  unfold serR; dsimp only; rw [run_eq]; rfl

theorem se4T_eq (f : Bool) (T : Tabs) {n : ℕ} (hn : n < 5) (a A ia x : Binary64) :
    se4T f T a A ia (ExecFloat.Binary.sqrt A) x (BitVec.ofNat 32 n) false =
      (let m := serFR f ((rowsOf T).F n) n A ia x; (m.1, m.2, m.1, m.2, ())) := by
  unfold serFR se4T
  simp only [bnd_one, Bool.false_eq_true, ite_false]
  rw [show (rowsOf T).F n = rowF T (BitVec.ofNat 32 n) from rfl, serR_eq, ser1_eq]
  dsimp only
  have e0 : decide (BitVec.ofNat 32 n = 0#32) = decide (n = 0) := by interval_cases n <;> rfl
  have e4 : decide (BitVec.ofNat 32 n = 4#32) = decide (n = 4) := by interval_cases n <;> rfl
  have hs : (if decide (n = 0) = true then (d64 4616189618054758400 - (A + A) - A) * ia else
      ma f (rd T.B (row32 T.fR (BitVec.ofNat 32 n) * 79#32 + 77#32)) ia (rd T.B (row32 T.fR (BitVec.ofNat 32 n) * 79#32 + 78#32))) = sS f (rowF T (BitVec.ofNat 32 n)) n A ia := by
    unfold sS; simp only [decide_eq_true_eq]; rfl
  have hy : d64 4607182418800017408 - ((A - (if decide (n = 4) = true then x + x + (x + x) else x + x)) + (A - (if decide (n = 4) = true then x + x + (x + x) else x + x))) /
        (A - (if decide (n = 4) = true then x else x * d64 4600877379321698714)) = if n = 4 then yS3 A x else yS4 A x := by
    unfold yS3 yS4; by_cases h : n = 4 <;> simp only [h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]
  rw [e0, e4, hs, hy]

theorem fr4T_eq (f : Bool) (T : Tabs) {n : ℕ} (hn : n < 5) (a A ia x : Binary64) :
    fr4T f T a A ia (ExecFloat.Binary.sqrt A) x (BitVec.ofNat 32 n) false =
      (let m := fracR f ((rowsOf T).C n) A ia x (one / x); (m.1, m.2, d64 0, d64 0, ())) := by
  unfold fracR
  dsimp only
  rw [show (rowsOf T).C n = rowC T (BitVec.ofNat 32 n) from rfl, cS_eq]
  interval_cases n <;> rfl

end Mathri.Special.GammaIncInv.F64
