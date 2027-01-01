/-
The interval versions of `sinh`, `cosh` and `tanh` outside round-to-nearest, with FMA, in the caller's mode: the
kernels of `sinh_cr`, `cosh_cr` and `tanh_cr` (`Mathri.Sinh.hdSinh`, `hdCosh`, `tdQ`) from `2^-8` to 40 (`tanh`: 20)
and the two-ended test `Mathri.Expm1.endsW` on their widths, which returns NaN where it cannot decide; elsewhere the
programs without FMA.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhDdFn
public import Mathri.Sinh.F64.AnyMode.NoFma.TryIn
public import Mathri.Sinh.F64.AnyMode.NoFma.CoshTryIn
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhTryIn
public import Mathri.Expm1.F64.AnyMode.NoFma.TryEnds

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64 rangeE rangeE_iff)
open Mathri.Expm1 (endsW endsWIR endsWIR_evalM)

/-! ## The Lean models -/

noncomputable def hdSinhIn (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  endsW m (hdW m T (hyAbs x)) (hySgn (hdSinh m T (hyAbs x)).1 x) (hySgn (hdSinh m T (hyAbs x)).2 x) id
noncomputable def hdCoshIn (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  endsW m (hdW m T (hyAbs x)) (hdCosh m T (hyAbs x)).1 (hdCosh m T (hyAbs x)).2 id
noncomputable def tdIn (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let p := tdQ m (hdSinh m T (hyAbs x)) (hdCosh m T (hyAbs x))
  endsW m (d64 wTdW) (hySgn p.1 x) (hySgn p.2 x) id

/-! ## The programs -/

/-- The ends, on the scopes of `hdSinhEnd`, `hdCoshEnd` and `tdEnd`. -/
def hdSinhInEnd : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) (.tup [.f64, .f64]) :=
  .let_ "sh" (hySgnIR (v# 2) (v# 26)) (.let_ "sl" (hySgnIR (v# 1) (v# 27))
    (.let_ "w" (.mul64 (v# 11) (.f64 wHdW)) (endsWIR (v# 2))))
def hdCoshInEnd : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) (.tup [.f64, .f64]) :=
  .let_ "h" (v# 2) (.let_ "l" (v# 1) (.let_ "w" (.mul64 (v# 11) (.f64 wHdW)) (endsWIR (v# 2))))
def tdInEnd : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64])
    (.tup [.f64, .f64]) :=
  .note (.rem "tanh a = Q + R") <|
  .let_ "iD" (.div64 (.f64 wTd1) (.add64 (v# 2) (v# 0)))
  (.let_ "Q" (.mul64 (v# 8) (v# 0))
  (.let_ "R" (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 4) (v# 9)) (.fma64 (.neg64 (v# 0)) (v# 2) (v# 7))) (v# 1))
  (.let_ "sh" (hySgnIR (v# 1) (v# 34))
  (.let_ "sl" (hySgnIR (v# 1) (v# 35))
  (.let_ "w" (.f64 wTdW) (endsWIR (v# 2)))))))

def hdSinhInTail : Exp (HdCtx [.f64]) (.tup [.f64, .f64]) :=
  .note (.rem "sinh a = h cosh r + c sinh r, as t + l") (hdSumIR hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS hdSinhInEnd)
def hdCoshInTail : Exp (HdCtx [.f64]) (.tup [.f64, .f64]) :=
  .note (.rem "cosh a = c cosh r + h sinh r, as t + l") (hdSumIR hvCh hvCe hvH hvHe hvG hvD hvR hvC hvS hdCoshInEnd)
def tdInCosh : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: HdCtx [.f64]) (.tup [.f64, .f64]) :=
  .note (.rem "cosh a = c cosh r + h sinh r, as t + l") <|
  hdSumIR hvCh.succ.succ.succ.succ.succ hvCe.succ.succ.succ.succ.succ hvH.succ.succ.succ.succ.succ
    hvHe.succ.succ.succ.succ.succ hvG.succ.succ.succ.succ.succ hvD.succ.succ.succ.succ.succ
    hvR.succ.succ.succ.succ.succ hvC.succ.succ.succ.succ.succ hvS.succ.succ.succ.succ.succ tdInEnd
def tdInTail : Exp (HdCtx [.f64]) (.tup [.f64, .f64]) :=
  .note (.rem "sinh a = h cosh r + c sinh r, as t + l") (hdSumIR hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS tdInCosh)

/-- The kernel and `tail` on `2^-8 ≤ |x| < H`, else `slow`. -/
def hdInFn (H : ℕ) (T : List (BitVec 64)) (tail : Exp (HdCtx [.f64]) (.tup [.f64, .f64])) (slow : Fn1DI)
    (slowName name : String) : Fn1DI := ⟨name,
  .ite (.expect (rangeE wHdLo H) true) (.let_ "a" hyAbsIR (hdIR T tail)) (slow.cold slowName (v# 0))⟩

/-! ## What they compute -/

theorem hdInFn_runM {H : ℕ} (hS : wHdLo < H) (hH : H < 2 ^ 63) (T : List (BitVec 64))
    {tail : Exp (HdCtx [.f64]) (.tup [.f64, .f64])} {slow : Fn1DI} (slowName name : String) (m : Mode) (x : Binary64)
    {y : Binary64 × Binary64} (hb : (Exp.let_ "a" hyAbsIR (hdIR T tail)).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (y.1, y.2, ())) :
    (hdInFn H T tail slow slowName name).runM m x = if wHdLo ≤ aw x ∧ aw x < H then y else slow.runM m x := by
  have h := rangeE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x hS hH
  have e : (hdInFn H T tail slow slowName name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if wHdLo ≤ aw x ∧ aw x < H then (y.1, y.2, ())
      else slow.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
    rw [← hb]
    unfold hdInFn Fn1DI.cold
    simp only [Exp.evalM, h]
    rfl
  unfold Fn1DI.runM
  dsimp only
  rw [e]
  split_ifs <;> rfl

theorem hdSinhIn_evalM (T : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (Exp.let_ "a" hyAbsIR (hdIR T hdSinhInTail)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((hdSinhIn m T x).1, (hdSinhIn m T x).2, ()) := by
  obtain ⟨q, lm, tm, i', u, lp, tp, i, v, kk, t, e⟩ := hdIR_evalM T hdSinhInTail m
    (fun w => ExecFloat.Binary.ofNatBits w) (hyAbs x) (.cons x .nil)
  refine e.trans ?_
  obtain ⟨_, _, _, e2⟩ := hdSumIR_evalM hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS hdSinhInEnd m
    (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e2.trans ?_
  unfold hdSinhInEnd hySgnIR
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ id fun _ _ _ => rfl

theorem hdCoshIn_evalM (T : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (Exp.let_ "a" hyAbsIR (hdIR T hdCoshInTail)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((hdCoshIn m T x).1, (hdCoshIn m T x).2, ()) := by
  obtain ⟨q, lm, tm, i', u, lp, tp, i, v, kk, t, e⟩ := hdIR_evalM T hdCoshInTail m
    (fun w => ExecFloat.Binary.ofNatBits w) (hyAbs x) (.cons x .nil)
  refine e.trans ?_
  obtain ⟨_, _, _, e2⟩ := hdSumIR_evalM hvCh hvCe hvH hvHe hvG hvD hvR hvC hvS hdCoshInEnd m
    (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e2.trans ?_
  unfold hdCoshInEnd
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ id fun _ _ _ => rfl

theorem tdIn_evalM (T : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (Exp.let_ "a" hyAbsIR (hdIR T tdInTail)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((tdIn m T x).1, (tdIn m T x).2, ()) := by
  obtain ⟨q, lm, tm, i', u, lp, tp, i, v, kk, t, e⟩ := hdIR_evalM T tdInTail m
    (fun w => ExecFloat.Binary.ofNatBits w) (hyAbs x) (.cons x .nil)
  refine e.trans ?_
  obtain ⟨_, _, _, e2⟩ := hdSumIR_evalM hvH hvHe hvCh hvCe hvG hvD hvR hvC hvS tdInCosh m
    (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e2.trans ?_
  obtain ⟨_, _, _, e3⟩ := hdSumIR_evalM hvCh.succ.succ.succ.succ.succ hvCe.succ.succ.succ.succ.succ
    hvH.succ.succ.succ.succ.succ hvHe.succ.succ.succ.succ.succ hvG.succ.succ.succ.succ.succ
    hvD.succ.succ.succ.succ.succ hvR.succ.succ.succ.succ.succ hvC.succ.succ.succ.succ.succ
    hvS.succ.succ.succ.succ.succ tdInEnd m (fun w => ExecFloat.Binary.ofNatBits w) _
  refine e3.trans ?_
  unfold tdInEnd hySgnIR
  simp only [Exp.evalM, Env.get]
  exact endsWIR_evalM m _ _ _ _ _ id fun _ _ _ => rfl

end Mathri.Sinh
