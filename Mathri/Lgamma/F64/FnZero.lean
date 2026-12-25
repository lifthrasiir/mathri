/-
The zero cells of the binary64 `lgamma`'s middle path as a MathriIR program: `zCellIR`, which computes
`Mathri.Lgamma.zCellAt`.
-/
module

public import Mathri.Lgamma.F64.FnPiece

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64Pre w1024 w1076 w2p52 wMinN)
open Mathri.Pow.F64.Ln (wLN2H wLN2L)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

section
variable {Γ : List Ty}

/-- A column of the zero cells' table at `i`. -/
def zTabIR (r : ℕ) (i : Exp Γ .u32) : Exp Γ .f64 := .ofBits64 (.table "" (ZTb.getD r []) i)

/-- The polynomial of the zero cell `i` at `u` (`DCell.eval`), context `[u, i, …]`. -/
def zPolyIR : Exp (.f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  -- [c0h, u, i]; [c0l, c0h, u, i]; [c1h, c0l, c0h, u, i]; z: [z, c1h, c0l, c0h, u, i]
  .note (.rem "polynomial of zero cell i at u, as hi + lo: c0h + c0l + c1h*z + z*r") <|
  .let_ "c0h" (zTabIR 5 (v# 1)) <|
  .let_ "c0l" (zTabIR 6 (v# 2)) <|
  .let_ "c1h" (zTabIR 7 (v# 3)) <|
  .let_ "z" (v# 3) <|
  -- r: [r, z, c1h, c0l, c0h, u, i]
  .let_ "r" (.add64 (zTabIR 8 (v# 5)) (.mul64 (v# 0) (hornerTIR (v# 0) (v# 5) (ZTb.drop 9))))
  hddIR

/-- The zero cell of the index `i` at `x` (`zCellAt`), context `[i, x, …]`. -/
def zCellIR (nf : Bool) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- h1: [h1, i, x]; cl: [cl, h1, i, x]; hs: [hs, cl, h1, i, x]; h2: [h2, hs, cl, h1, i, x]
  .note (.rem "near a zero of log|Gamma|: h = x - c, c = ch + cl the zero, as hs + h2") <|
  .let_ "h1" (.sub64 (v# 1) (zTabIR 0 (v# 0))) <|
  .let_ "cl" (zTabIR 1 (v# 1)) <|
  .let_ "hs" (.sub64 (v# 1) (v# 0)) <|
  .let_ "h2" (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- S: [S, h2, hs, cl, h1, i, x]; u: [u, S, h2, hs, cl, h1, i, x]
  .note (.rem "u = h*S, S the cell's scale factor") <|
  .let_ "S" (zTabIR 3 (v# 4)) <|
  .let_ "u" (.mul64 (v# 2) (v# 0)) <|
  -- [u, i, u, S, …]; [a2, a1, u, i, u, S, h2, hs, cl, h1, i, x]
  .let_ "i" (v# 6) <| .let_ "u" (v# 1) <|
  .unpack (names := ["a1", "a2"]) zPolyIR <|
  -- ah: [ah, a2, a1, …]; al: [al, ah, a2, a1, …]
  .let_ "ah" (.add64 (v# 1) (v# 0)) <|
  .let_ "al" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- p: [p, al, ah, a2, a1, u, i, u, S, h2, hs, cl, h1, i, x]
  .note (.rem "value = u*(ah + al) + tail of h*S + constant term, small terms summed first") <|
  .let_ "p" (.mul64 (v# 4) (v# 1)) <|
  .add64 (v# 0) (.add64 (.add64 (pdTPIR nf (v# 5) (v# 2) (v# 0)) (.mul64 (v# 5) (v# 1)))
    (.add64 (.mul64 (.mul64 (v# 9) (v# 8)) (v# 2)) (zTabIR 4 (v# 6))))

private theorem zWs_get (i : BitVec 32) (k : ℕ) (hk : k < 18) :
    (zWs i).getD k 0 = erfTab (ZTb.getD (5 + k) []) i := by
  have hl : ZTb.length = 23 := by decide
  unfold zWs
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega), List.getD_eq_getElem _ _ (by simp [hl]; omega)]
  simp [Nat.add_comm]

private theorem zWs_drop (i : BitVec 32) :
    (zWs i).drop 4 = (ZTb.drop 9).map fun T => erfTab T i := by
  unfold zWs; rw [← List.map_drop, List.drop_drop]

theorem zPolyIR_evalP (pool : Nat → Binary32) (u : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (zPolyIR (Γ := Γ)).evalP pool (.cons u (.cons i ρ)) =
      (((⟨zWs i, 0⟩ : DCell).eval .nearest u).1, ((⟨zWs i, 0⟩ : DCell).eval .nearest u).2, ()) := by
  rw [← evalM_nearest64]
  simp only [zPolyIR, zTabIR, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  unfold DCell.eval DCell.w
  rw [zWs_get i 0 (by norm_num), zWs_get i 1 (by norm_num), zWs_get i 2 (by norm_num),
    zWs_get i 3 (by norm_num), zWs_drop]
  rfl

set_option maxRecDepth 100000 in
theorem zCellIR_evalP (nf : Bool) (pool : Nat → Binary32) (i : BitVec 32) (x : Binary64)
    (ρ : Env Γ) : (zCellIR (Γ := Γ) nf).evalP pool (.cons i (.cons x ρ)) = zCellAt nf x i := by
  simp only [zCellIR, zTabIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, zPolyIR_evalP,
    pdTPIR_eval]
  unfold zCellAt zEv zCo
  rfl

end

end Mathri.Lgamma
