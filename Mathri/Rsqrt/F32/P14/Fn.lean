/-
`mathri_rsqrtf_p14` as MathriIR and as its Lean model in the rounding mode `m`: on a finite
`x > 0`, the bit-trick seed `y0 = ofBits(0x5f37642f - bits(x)/2)` and one Newton step
`y0·(c1 - (x/2)·y0·y0)`, `c1 = 0x3fc01cf0`, in binary32 arithmetic without FMA (`p14K`), inside
the shell of `Mathri.Rsqrt.F32.Shell`. A subnormal `x` (below `2^-100`) is scaled by `2^48`, and the
result by `2^24`.
-/
module

public import Mathri.Rsqrt.F32.Shell
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Rsqrt.F32.P14

open Mathri.IR FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats

/-- The word of `1.0f`. -/
def oneW : Nat := 0x3f800000
/-- The word of `0.5f`. -/
def halfW : Nat := 0x3f000000
/-- The word of `2^48`. -/
def sc48W : Nat := 0x57800000
/-- The word of `2^24`. -/
def sc24W : Nat := 0x4b800000
/-- The word of `c1 = 3/2 + 7408/2^23`. -/
def c1W : Nat := 0x3fc01cf0
/-- Words below this one (`2^-100`) are scaled. -/
def thrW : BitVec 32 := 0x0d800000#32
/-- The magic constant of the seed. -/
def magicW : BitVec 32 := 0x5f37642f#32

/-- The Newton step on the normal `xs` (between `2^-101` and `2^128`), with the result scaled by
`sc2`, in the mode `m`. -/
noncomputable def coreK (m : Mode) (xs sc2 : Binary32) : Binary32 :=
  let y : Binary32 := ExecFloat.Binary.ofNatBits
    (magicW - (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits xs) >>> 1)).toNat
  let h := ExecFloat.Binary.mul xs (ExecFloat.Binary.ofNatBits halfW : Binary32) m
  let t1 := ExecFloat.Binary.mul h y m
  let t2 := ExecFloat.Binary.mul t1 y m
  let r := ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits c1W : Binary32) t2 m
  let ys := ExecFloat.Binary.mul y sc2 m
  ExecFloat.Binary.mul ys r m

/-- The kernel in the mode `m`. -/
noncomputable def p14K (m : Mode) (x : Binary32) : Binary32 :=
  let c := decide ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < thrW.toNat)
  let sc : Binary32 :=
    if c then ExecFloat.Binary.ofNatBits sc48W else ExecFloat.Binary.ofNatBits oneW
  let sc2 : Binary32 :=
    if c then ExecFloat.Binary.ofNatBits sc24W else ExecFloat.Binary.ofNatBits oneW
  coreK m (ExecFloat.Binary.mul x sc m) sc2

/-- The kernel in the context `[w, x]`. -/
def kerIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "rsqrt by a bit-trick seed and one Newton step; x below 2^-100 is scaled by 2^48") <|
  .let_ "c" (.ult (v# 0) (.word thrW))
  (.let_ "sc" (.ite (v# 0) (.f32 sc48W) (.f32 oneW))
  (.let_ "sc2" (.ite (v# 1) (.f32 sc24W) (.f32 oneW))
  (.let_ "xs" (.mul (v# 4) (v# 1))
  (.note (.rem "Seed y0 = bits(0x5f37642f - bits(x)/2)")
  (.let_ "y" (.ofBits (.isub (.word magicW) (.shr (.bits (v# 0)) 1)))
  (.note (.rem "Newton step y*(c1 - (x/2)*y*y), then undo the scaling")
  (.let_ "h" (.mul (v# 1) (.f32 halfW))
  (.let_ "t1" (.mul (v# 0) (v# 1))
  (.let_ "t2" (.mul (v# 0) (v# 2))
  (.let_ "r" (.sub (.f32 c1W) (v# 0))
  (.let_ "ys" (.mul (v# 4) (v# 6))
  (.mul (v# 0) (v# 1)))))))))))))

/-- The program. -/
def fn : Fn1 := ⟨"mathri_rsqrtf_p14", rsOfKer kerIR⟩

theorem fn_runM (m : Mode) (x : Binary32) : fn.runM m x = rsShellF (p14K m) x :=
  rsOfKer_runM kerIR p14K "mathri_rsqrtf_p14"
    (fun _ _ => by unfold kerIR p14K; simp only [Exp.evalM, Env.get]; rfl) m x

end Mathri.Rsqrt.F32.P14
