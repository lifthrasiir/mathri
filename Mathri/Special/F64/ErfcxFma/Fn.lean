/-
`erfcx a` and `e^x` as one binary64 each, with FMA in every rounding mode, for kernels that multiply them on:

* `ecP`: on the cells of the binary64 `erfc` (`Mathri.Erfc.c64CellM`), `c₀ + z·(c₁ + … + c₉·z⁸)` by Estrin's scheme, from
  the leading words of the cell's coefficients, of `c₁` both;
* `expEF`: `t + t·q` from `exp`'s table and polynomial with FMA (`Mathri.Exp.expTQ false`).
-/
module

public import Mathri.Erfc.F64.Fn
public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.Special.Ndtri.F64.AnyMode.Row.Rel

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 Mathri.Erfc FloatLib.Floats
open Mathri.Erf (erfTab)
open Mathri.Exp (expTQ expIdxIR wInvLn2 wNL2H wNL2L wE2 wE3 wE4 wE5)
open Mathri.Exp2 (wSH43)
open Mathri.Special.Ndtri.F64.AnyMode.Row (q9M)

/-- `erfcx a` on the cell of `a`, from its word. -/
noncomputable def ecP (m : Mode) (W : C64Words) (ax : BitVec 64) : Binary64 :=
  let i := c64Idx ax
  let z := sub64M m (f64w ax.toNat) (f64w (erfTab W.C i))
  let c := fun k => c64Co W k i
  fma64M m z (q9M m z (add64M m (c 2) (c 3)) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11)) (c 0)

/-- `e^x`. -/
noncomputable def expEF (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fma64M m (expTQ false T m x).1 (expTQ false T m x).2 (expTQ false T m x).1

/-! ## The programs -/

variable {Γ : List Ty}

/-- `ecP`, on `[ax, …]`. -/
def ecPIR (W : C64Words) : Exp (.u64 :: Γ) .f64 :=
  .note (.rem "erfcx(a) on the cell of a: i = (ax >> 48) - 0x3fdc, 16 cells a binade from 7/16, z = a - center; a") <|
  .note (.rem "polynomial of degree 9 in z by Estrin's scheme.") <|
  .let_ "i" (.trunc (.isub (.shr (v# 0) 48) (.word 0x3fdc#64))) <|
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.ofBits64 (.table "" W.C (v# 0)))) <|
  .let_ "c1" (.add64 (.ofBits64 (.table "" (W.T.getD 2 []) (v# 1))) (.ofBits64 (.table "" (W.T.getD 3 []) (v# 1)))) <|
  .let_ "z2" (.mul64 (v# 1) (v# 1)) <| .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  -- [z4, z2, c1, z, i, ax, …]
  let c := fun k => (Exp.ofBits64 (.table "" (W.T.getD k []) (v# 4)) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u64 :: Γ) .f64)
  .fma64 (v# 3)
    (.fma64 (v# 0) (.fma64 (v# 0) (c 11) (.fma64 (v# 1) (.fma64 (v# 3) (c 10) (c 9)) (.fma64 (v# 3) (c 8) (c 7))))
      (.fma64 (v# 1) (.fma64 (v# 3) (c 6) (c 5)) (.fma64 (v# 3) (c 4) (v# 2)))) (c 0)

/-- `expEF`, on `[x, …]`. -/
def expEFIR (T : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "E, about e^x: s = 1.5*2^43 + n/512 with n about x*512/log(2).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wInvLn2) (.f64 wSH43)) <|
  .let_ "k" (.sub64 (v# 0) (.f64 wSH43)) <|
  .note (.rem "z = x - n*log(2)/512, with log(2)/512 in two parts.") <|
  .let_ "z" (.fma64 (v# 0) (.f64 wNL2L) (.fma64 (v# 0) (.f64 wNL2H) (v# 2))) <|
  expIdxIR T <|
  -- [tr, t, idx, sb, z, k, s, x, …]
  .note (.rem "q is about e^z - 1 plus the table's tail; E = t + t*q.") <|
  .let_ "z2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wE5) (.f64 wE4)) (.fma64 (v# 5) (.f64 wE3) (.f64 wE2))) <|
  .let_ "q" (.fma64 (v# 1) (v# 0) (.add64 (v# 6) (v# 2))) <|
  .fma64 (v# 4) (v# 0) (v# 4)

theorem ecPIR_evalM (m : Mode) (pool : ℕ → Binary32) (W : C64Words) (ax : BitVec 64) (ρ : Env Γ) :
    (ecPIR (Γ := Γ) W).evalM m pool (.cons ax ρ) = ecP m W ax := by
  simp only [ecPIR, ecP, q9M, Exp.evalM, Env.get, c64Co, erfTab, c64Idx]

theorem expEFIR_evalM (m : Mode) (pool : ℕ → Binary32) (T : List (BitVec 64)) (x : Binary64) (ρ : Env Γ) :
    (expEFIR (Γ := Γ) T).evalM m pool (.cons x ρ) = expEF T m x := by
  unfold expEFIR expEF expTQ Mathri.Exp.expSB Mathri.Exp.expZ Mathri.Exp.expK Mathri.Exp.expS Mathri.Exp2.anyTF
    Mathri.Exp2.anyTrF Mathri.Exp.expQF expIdxIR Mathri.Exp2.tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, Bool.false_eq_true, ↓reduceIte, d64]
  rfl

end Mathri.Special.F64
