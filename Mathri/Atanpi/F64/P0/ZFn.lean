/-
The core of the binary64 `atanpi_p0` with FMA (`ap64Q`): the reduction of the first stage of
`atanpi_cr` (`Mathri.Atanpi.ap64KZ`) in plain binary64, on its table `Th + Tl ≈ arctan(t)/π`. With
`t` the point of the table next to `a`, `K + Kl ≈ 1/π` and the coefficients over `π`:

    z = RN(a - t)/RN(a·t + 1),  S = z·z,  Q = fma(S, fma(S, C5, C3), K)
    Th[j] + fma(z, Q, Tl[j])

`z` is at most `2^-6.9·arctan a`, so that every error but the last rounding's is small against an
ulp of the result. Below the table, `S = a·a`: `fma(a, K, fma(a·S, P(S), a·Kl))`.
-/
module

public import Mathri.Atanpi.F64.CR.ZFn
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- The core on the table, `2^-8·(1 + 2^-7) ≤ a < 255`. -/
def ap64QT (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  let tw := a64TW a
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let z := (a - t) / ExecFloat.Binary.fma a t (d64 wOne64)
  let S := z * z
  let Q := ExecFloat.Binary.fma S
    (ExecFloat.Binary.fma S (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3)) (d64 wIPh)
  a64Tab Th j + ExecFloat.Binary.fma z Q (a64Tab Tl j)

/-- The core below the table, `2^-27 ≤ a < 2^-8·(1 + 2^-7)`. -/
def ap64Q0 (a : Binary64) : Binary64 :=
  let S := a * a
  ExecFloat.Binary.fma a (d64 wIPh)
    (ExecFloat.Binary.fma (a * S) (ap64ZP S) (a * d64 wIPl))

/-- The core. -/
def ap64Q (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < 0x3f70200000000000 then ap64Q0 a else ap64QT Th Tl a

section
variable {Γ : List Ty}

/-- `ap64QT`, on `[a, …]`. -/
def ap64QTIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  -- [tw, a, …]
  .let_ (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
  -- [t, tw, a, …]
  (.let_ (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.let_ (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [z, j, t, tw, a, …]
  (.let_ (.div64 (.sub64 (v# 3) (v# 1)) (.fma64 (v# 3) (v# 1) (.f64 wOne64)))
  -- [S, z, j, …]
  (.let_ (.mul64 (v# 0) (v# 0))
  -- [Q, S, z, j, …]
  (.let_ (.fma64 (v# 0) (.fma64 (v# 0) (.f64 F64.CR.ZData.wC5) (.f64 F64.CR.ZData.wC3)) (.f64 wIPh))
  (.add64 (.ofBits64 (.table Th (v# 3))) (.fma64 (v# 2) (v# 0) (.ofBits64 (.table Tl (v# 3))))))))))

/-- `ap64Q0`, on `[a, …]`. -/
def ap64Q0IR : Exp (.f64 :: Γ) .f64 :=
  -- [S, a, …], then [P, S, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  (.let_ ap64ZPIR
  (.fma64 (v# 2) (.f64 wIPh)
    (.fma64 (.mul64 (v# 2) (v# 1)) (v# 0) (.mul64 (v# 2) (.f64 wIPl)))))

/-- `ap64Q`, on `[a, …]`. -/
def ap64QIR (Th Tl : List (BitVec 64)) : Exp (.f64 :: Γ) .f64 :=
  .ite (.expect (.ult (.bits64 (v# 0)) (.word 0x3f70200000000000#64)) false) ap64Q0IR
    (ap64QTIR Th Tl)

/-- On tables given as variables, so that `rfl` never unfolds them. -/
private theorem ap64QTIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64)
    (ρ : Env Γ) : (ap64QTIR Th Tl).evalP pool (.cons a ρ) = ap64QT Th Tl a := by
  unfold ap64QTIR ap64QT; rfl

private theorem ap64Q0IR_eval (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    ap64Q0IR.evalP pool (.cons a ρ) = ap64Q0 a := by
  unfold ap64Q0IR ap64Q0; rfl

theorem ap64QIR_eval (pool : Nat → Binary32) (Th Tl : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) :
    (ap64QIR Th Tl).evalP pool (.cons a ρ) = ap64Q Th Tl a := by
  unfold ap64QIR ap64Q
  by_cases h : (bits64 a).toNat < 0x3f70200000000000
  · rw [ite_eq_left h]
    refine (a64ite_T _ ?_).trans (ap64Q0IR_eval _ _ _)
    exact decide_eq_true h
  · rw [ite_eq_right h]
    refine (a64ite_F _ ?_).trans (ap64QTIR_eval _ _ _ _ _)
    exact decide_eq_false h

end

end Mathri.Atanpi
