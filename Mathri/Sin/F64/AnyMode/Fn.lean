/-
The kernel of the binary64 `sin` and `cos` of every rounding mode (`Mathri.Sin.F64.AnyMode.Kernel`) at a row of
the table, as a Lean model and a MathriIR program: what the FMA-free programs run
(`Mathri.Sin.F64.AnyMode.NoFma.Fn`), and `tan` with FMA for `|x| < 2^29` (`anHL`). `sin` and `cos` with FMA
have another (`Mathri.Sin.F64.AnyMode.Head`).
-/
module

public import Mathri.Sin.F64.AnyMode.Red
public import Mathri.Sin.F64.AnyMode.Kernel
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeDD
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- The kernel at the table's row `i mod 256`, with FMA (`f`) or without: `(h, l)`. -/
def anKer (ws : List (BitVec 64)) (m : Mode) (f : Bool) (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  let r := ExecFloat.Binary.add rh rl m
  anSide m f (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat) rh
    (anPoly m f r rl).1 (anPoly m f r rl).2

/-- `(h, l)` close to `sin(x + off·π/128)`. -/
noncomputable def anHL (ws : List (BitVec 64)) (m : Mode) (x : Binary64) (off : BitVec 32) :
    Binary64 × Binary64 :=
  let s := anS m x
  let rr := anRR m (near36K m s) x
  anKer ws m true ((near36B s >>> 16).setWidth 32 + off) rr.1 rr.2

/-- The width of the rounding test, `384·2^-69 = 1.5·2^-61`. -/
def wAnE : Nat := 0x3c28000000000000

/-! ## The programs -/

variable {Γ : List Ty}

/-- The kernel `anKer`, in the context `[rl, rh, i, …]`. -/
def anKerIR (ws : List (BitVec 64)) (f : Bool) : Exp (.f64 :: .f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "r" (.add64 (v# 1) (v# 0))
  (.note (.rem "\nThe table row i mod 256 holds sin and cos of i*pi/128 as sh + sl and ch + cl.") <|
    .let_ "j" (.shl (v# 3) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "\nPolynomials: v ~ sin r - r + rl and c ~ cos r - 1.") <|
    .let_ "z" (.mul64 (v# 5) (v# 5))
  (.let_ "r3" (.mul64 (v# 6) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (maIR f (v# 1) (maIR f (v# 2) (maIR f (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 9))
  (.let_ "c" (.mul64 (v# 3) (maIR f (v# 1) (.f64 wqC6) (maIR f (v# 3) (.f64 wqC4) (.f64 wNH))))
  (.note (.rem "\nh = sh + ch*rh, he its rounding error (rounded once more), pe that of ch*rh (exact).") <|
    .let_ "p" (.mul64 (v# 6) (v# 12))
  (.let_ "pe" (peIR f (v# 7) (v# 13) (v# 0))
  (.let_ "h" (.add64 (v# 10) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 11) (v# 0)) (v# 2))
    (.note (.rem "l collects all below h: he, sl, cl*rh, sh*(cos r - 1) and ch*(sin r - r + rl).") <|
     .tcons (v# 1) (.tcons (maIR f (v# 10) (v# 5) (maIR f (v# 12) (v# 4) (.add64 (.add64 (v# 0) (v# 11))
      (maIR f (v# 9) (v# 16) (v# 2))))) .tnil))))))))))))))))

theorem anKerIR_evalM (ws : List (BitVec 64)) (f : Bool) (m : Mode) (pool : Nat → Binary32)
    (i : BitVec 32) (rh rl : Binary64) (ρ : Env Γ) :
    (anKerIR ws f).evalM m pool (.cons rl (.cons rh (.cons i ρ))) =
      ((anKer ws m f i rh rl).1, (anKer ws m f i rh rl).2, ()) := by
  simp only [anKerIR, Exp.evalM, maIR_evalM, peIR_evalM, Env.get, anKer, anSide, anPoly]

end Mathri.Sin
