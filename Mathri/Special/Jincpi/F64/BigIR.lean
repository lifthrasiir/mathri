/-
The program of `Big.lean` (`bigIR`): `bigR` in round-to-nearest, `bigD` in the directed modes.
-/
module

public import Mathri.Special.Jincpi.F64.Big
public import Mathri.Special.BesselJ.F64.FnM
public import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Special.Jincpi.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.BesselJ.F64 FloatLib.Floats

section
variable {Γ : List Ty}

/-- The scaling by `2^-3k`. -/
def bigDn (v : Exp Γ .f64) (K : Exp Γ .u64) : Exp Γ .f64 :=
  .mul64 (.ofBits64 (.isub (.bits64 v) (.shr K 1))) (.ofBits64 (.isub (.word (BitVec.ofNat 64 ((1023 + 0) * 2 ^ 52))) K))

/-- The kernel and its end, on `[B, K, …]`. -/
def bigKIR (dir : Bool) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "s = sqrt(B) and D + d = B*sqrt(B).") <|
  .let_ "s" (.sqrt64 (v# 0)) <|
  .let_ "r" (.fma64 (.neg64 (v# 0)) (v# 0) (v# 1)) <|
  .let_ "D" (.mul64 (v# 2) (v# 1)) <|
  .let_ "d" (.fma64 (v# 1) (.mul64 (v# 2) (.f64 0x3fe0000000000000)) (.fma64 (v# 3) (v# 2) (.neg64 (v# 0)))) <|
  .note (.rem "q + c = 2/pi^2/(D + d).") <|
  .let_ "q" (.div64 (.f64 0x3fc9f02f6222c720) (v# 1)) <|
  .let_ "e" (.add64 (.fma64 (.neg64 (v# 0)) (v# 2) (.f64 0x3fc9f02f6222c720)) (.fma64 (.neg64 (v# 0)) (v# 1) (.f64 0xbc624a918f92ba3d))) <|
  .let_ "c" (.mul64 (v# 0) (.mul64 (v# 1) (.f64 0x4013bd3cc9be45de))) <|
  -- [c, e, q, d, D, r, s, B, K, …]
  .let_ "h" (.neg64 (v# 2)) <|
  .let_ "l" (.neg64 (v# 1)) <|
  .let_ "v" (if dir then fixDDIR else .add64 (v# 1) (v# 0)) <|
  .note (.rem "Times 2^-3k.") <|
  -- [v, l, h, c, e, q, d, D, r, s, B, K, …]
  bigDn (v# 0) (v# 11)

end

/-- The value from `2^55` on, on `[a]`. -/
def bigIR (dir : Bool) : Exp [.f64] .f64 :=
  .note (.rem "a >= 2^55 is a multiple of 8: -2/pi^2*a^(-3/2), a = B*4^k, 1 <= B < 4, K = k << 53.") <|
  .let_ "u" (.bits64 (v# 0)) <|
  .let_ "K" (.and (.isub (v# 0) (.word 0x3ff0000000000000#64)) (.word 0x7fe0000000000000#64)) <|
  .let_ "B" (.ofBits64 (.isub (v# 1) (v# 0))) (bigKIR dir)

theorem bigIR_dir (m : Mode) (x : Binary64) : (bigIR true).evalM m rw32 (.cons x .nil) = bigD m x := by
  unfold bigIR bigKIR bigD
  rw [note_evM, let_evM, let_evM, let_evM, note_evM, let_evM, let_evM, let_evM, let_evM, note_evM, let_evM, let_evM, let_evM, let_evM, let_evM, let_evM, note_evM,
    ite_eq_left rfl, fixDDIR_evalM]
  generalize hk : fixDD m _ _ = v
  dsimp only
  rw [show fixDD m (-(bigK m (bF (wd x))).1) (-(bigK m (bF (wd x))).2) = v from hk]
  rfl

theorem bigIR_rn (x : Binary64) : (bigIR false).evalP rw32 (.cons x .nil) = bigR x := by
  rw [← Exp.evalM_nearest]
  unfold bigIR bigKIR bigR bigK
  rw [note_evM, let_evM, let_evM, let_evM, note_evM, let_evM, let_evM, let_evM, let_evM, note_evM, let_evM, let_evM, let_evM, let_evM, let_evM, let_evM, note_evM]
  rfl

end Mathri.Special.Jincpi.F64
