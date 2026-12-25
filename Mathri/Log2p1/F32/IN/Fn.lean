/-
`mathri_log2p1f_in` on the arms of `mathri_log2p1f_cr`: the shell `Mathri.Log2p1.lpShell` with both
ends of the arm, or of the binary64 listed for the word of `x` (`Mathri.F32.cpTailFM`), in place of
its rounding (`lpShellIn`). `tailFM` gives `[k, k]` at `x = 2^k - 1`, where the main arm is exactly
`k`. The special inputs are those of `lpShell` at both ends (`lpShellIn_fst`, `lpShellIn_snd`).
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.F32.CellIn
public import Mathri.F32.EndsEx
public import Mathri.IR.ModeIn
public import Mathri.Log2.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR)

/-- The interval shell around the arms and the ends `fin` (on the word of `x` and the arm). -/
def lpShellIn (fin : BitVec 32 → Binary64 → Ends32) (ys ym : BitVec 32 → Binary32 → Binary64)
    (x : Binary32) : Ends32 :=
  if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 then (x, x, ())
  else if lpDom (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    fin (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (if lpSmall (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        then ys (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x
        else ym (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) x)
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0xbf800000#32 then
    endsW 0xff800000#32 0xff800000#32
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The lower end is `lpShell` with the lower ends. -/
theorem lpShellIn_fst (fin : BitVec 32 → Binary64 → Ends32) (ys ym : BitVec 32 → Binary32 → Binary64)
    (x : Binary32) :
    (lpShellIn fin ys ym x).1 = lpShell (fun u k => (fin u k).1) ys ym x := by
  unfold lpShellIn lpShell
  split_ifs <;> rfl

/-- The upper end is `lpShell` with the upper ends. -/
theorem lpShellIn_snd (fin : BitVec 32 → Binary64 → Ends32) (ys ym : BitVec 32 → Binary32 → Binary64)
    (x : Binary32) :
    (lpShellIn fin ys ym x).2.1 = lpShell (fun u k => (fin u k).2.1) ys ym x := by
  unfold lpShellIn lpShell
  split_ifs <;> rfl

/-- The interval program around the arms and the ends `fin`. -/
def lpShellInIR (fin : Exp [.u32, .f32] .f64 → Exp [.u32, .f32] (.tup [.f32, .f32]))
    (ys ym : Exp [.u32, .f32] .f64) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "Interval version: as _cr, with both ends equal on the special inputs.") <|
   .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.tcons (v# 1) (.tcons (v# 1) .tnil))
    (.ite (.ult (v# 0) (.iadd (.word 0x7f800000#32) (.shl (.shr (v# 0) 31) 30)))
      (fin (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39000000#32)) ys ym))
      (.ite (.eq (v# 0) (.word 0xbf800000#32)) (endsWIR 0xff800000#32 0xff800000#32)
        (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
          (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

theorem lpShellInIR_evalM (m : Mode)
    {fin : Exp [.u32, .f32] .f64 → Exp [.u32, .f32] (.tup [.f32, .f32])}
    {finF : BitVec 32 → Binary64 → Ends32}
    (hf : ∀ (e : Exp [.u32, .f32] .f64) (ux : BitVec 32) (x : Binary32),
      (fin e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        finF ux (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))))
    {ys ym : Exp [.u32, .f32] .f64} {ysF ymF : BitVec 32 → Binary32 → Binary64}
    (hs : ∀ (ux : BitVec 32) (x : Binary32),
      ys.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = ysF ux x)
    (hm : ∀ (ux : BitVec 32) (x : Binary32),
      ym.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = ymF ux x)
    (x : Binary32) :
    (lpShellInIR fin ys ym).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lpShellIn finF ysF ymF x := by
  unfold lpShellInIR lpShellIn lpDom lpSmall
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hf, endsWIR, endsW]
  split_ifs <;> simp_all

/-- `mathri_log2p1f_in`, around the kernel words `W`, `C` of `mathri_log2f_cr`, the kernel printed
as the C function `kname`. -/
def lpfInFn (kname : String) (W : Log2.L2Words) (C : Log2.CPWords) (E : List (ℕ × ℕ))
    (H : ExHash) (name : String) : Fn1I :=
  ⟨name, lpShellInIR (fun e => F32.cpTailIR H E e) (lpSmallIR lpW)
    (lpMainIR kname (Log2.lcpKerIR W C) lpW)⟩

end Mathri.Log2p1
