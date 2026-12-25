/-
The tail of the correctly rounded `atan2f`: Ziv's test on `r`, then the accurate path.

    lo = RN32(r·(1 - 2^-47)),  hi = RN32(r·(1 + 2^-47))      (products in binary64)
    lo = hi        → hi
    otherwise      → atan2f_accurate(a, b, x < 0, inv)          (`Mathri.Atan2.a2fAccIR`)

`r` is within `12·2^-53·G` of the magnitude `G`, so `r·(1 ∓ 2^-47)` rounded to binary64 lies
below and above `G`: when both round to the same binary32, so does `G`.
-/
module

public import Mathri.Atan2.F32.Fn
public import Mathri.Atan2.F32.CR.Lin

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (ArcAccData)

/-- `1 - 2^-47` and `1 + 2^-47` in binary64. -/
def wZlo : Nat := 0x3fefffffffffffc0
def wZhi : Nat := 0x3ff0000000000020

/-- The words of the accurate path's arguments: `a`, `b`, `x < 0`, `inv`. -/
def accEnv (a b : Binary64) (xpos inv : Bool) : Env [.u64, .u64, .u64, .u64] :=
  .cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b))
      (.cons (if xpos then 0#64 else 1#64) (.cons (if inv then 1#64 else 0#64) .nil)))

/-- The tail of `atan2f_cr` (the accurate path as its program computes it). -/
def a2fTailCR (pool : Nat → Binary32) (D : ArcAccData) (r a b : Binary64) (xpos inv : Bool) :
    BitVec 32 :=
  let lo := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZlo)))
  let hi := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZhi)))
  if decide (hi = lo) then hi
  else (a2fAccIR D [.u64, .u64, .u64, .u64]).evalP pool (accEnv a b xpos inv)

/-- Ziv's test on `r` in the context `[r, a, b, xpos, inv, …]`, with `acc` (in the context
`[hi, lo, r, …]`) when it fails. -/
def zivIR {Γ : List Ty} (acc : Exp (.u32 :: .u32 :: TailCtx Γ) .u32) : Exp (TailCtx Γ) .u32 :=
  -- [lo, r, a, b, xpos, inv, …]
  .note (.rem "\nZiv's test: r is within 12*2^-53 of the magnitude G, relative. lo and hi are") <|
  .note (.rem "r*(1 -+ 2^-47) rounded to binary32; if equal, that is the rounding of G.") <|
  .note (.rem "Otherwise the accurate path.") <|
  .let_ "lo" (.bits (.rnd (.mul64 (v# 0) (.f64 wZlo))))
  -- [hi, lo, r, a, b, xpos, inv, …]
  (.let_ "hi" (.bits (.rnd (.mul64 (v# 1) (.f64 wZhi))))
  (.ite (.eq (v# 0) (v# 1)) (v# 0) acc))

/-- The tail of `atan2f_cr`, in the context `[r, a, b, xpos, inv, …]`. -/
def a2fTailCRIR (D : ArcAccData) {Γ : List Ty} : Exp (TailCtx Γ) .u32 :=
  zivIR (a2fAccCall D (.bits64 (v# 3)) (.bits64 (v# 4)) (.ite (v# 5) (.word 0#64) (.word 1#64))
    (.ite (v# 6) (.word 1#64) (.word 0#64)))

private theorem zivIR_eval (pool : Nat → Binary32) {Γ : List Ty} (acc : Exp (.u32 :: .u32 :: TailCtx Γ) .u32)
    (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (zivIR acc).evalP pool (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) =
      let lo := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZlo)))
      let hi := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wZhi)))
      if decide (hi = lo) then hi
      else acc.evalP pool (.cons hi (.cons lo (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))))) :=
  rfl

/-- The call of the accurate path from `[hi, lo, r, a, b, xpos, inv, …]`, for any body (the kernel
then never unfolds the body). -/
private theorem call4_eval (pool : Nat → Binary32) (name : String) (B : Exp [.u64, .u64, .u64, .u64] .u32)
    {Γ : List Ty} (hi lo : BitVec 32) (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (Exp.call (Γ := .u32 :: .u32 :: TailCtx Γ) (ps := [.u64, .u64, .u64, .u64]) name .cold B
      (.tcons (.ite (v# 6) (.word 1#64) (.word 0#64)) (.tcons (.ite (v# 5) (.word 0#64) (.word 1#64))
        (.tcons (.bits64 (v# 4)) (.tcons (.bits64 (v# 3)) .tnil))))
      (params := ["inv", "xneg", "wb", "wa"])).evalP pool
        (.cons hi (.cons lo (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))))) =
      B.evalP pool (accEnv a b xp iv) := by
  unfold accEnv
  cases xp <;> cases iv <;> rfl

private theorem accCall_eval (pool : Nat → Binary32) (D : ArcAccData) {Γ : List Ty} (hi lo : BitVec 32)
    (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (a2fAccCall D (Γ := .u32 :: .u32 :: TailCtx Γ) (.bits64 (v# 3)) (.bits64 (v# 4))
        (.ite (v# 5) (.word 0#64) (.word 1#64)) (.ite (v# 6) (.word 1#64) (.word 0#64))).evalP pool
        (.cons hi (.cons lo (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))))) =
      (a2fAccIR D [.u64, .u64, .u64, .u64]).evalP pool (accEnv a b xp iv) :=
  call4_eval pool _ _ hi lo r a b xp iv ρ

theorem a2fTailCR_ok (pool : Nat → Binary32) (D : ArcAccData) :
    TailOK pool (a2fTailCRIR D) (a2fTailCR pool D) := by
  intro Γ' r a b xp iv ρ
  unfold a2fTailCRIR
  rw [zivIR_eval]
  simp only [accCall_eval]
  rfl

end Mathri.Atan2
