/-
`mathri_rsqrt_p43` as MathriIR and as its Lean model in the rounding mode `m`: on a finite
`x > 0`, the bit-trick seed `y0 = ofBits(0x5fe6ec85e0000000 - bits(x)/2)` and one Newton step
`y0·(c1 - (x/2)·y0·y0)`, `c1 = 3/2 + 7408/2^23`, in binary64 arithmetic without FMA (`p43K`),
inside the shell of `Mathri.Rsqrt.F64.Shell`. An `x` below `2^-1000` (every subnormal) is scaled
by `2^108`, and the result by `2^54`.
-/
module

public import Mathri.Rsqrt.F64.Shell
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Rsqrt.F64.P43

open Mathri.IR FloatLib.Floats

/-- The word of `1.0`. -/
def oneW : Nat := 0x3ff0000000000000
/-- The word of `0.5`. -/
def halfW : Nat := 0x3fe0000000000000
/-- The word of `2^108`. -/
def sc108W : Nat := 0x46b0000000000000
/-- The word of `2^54`. -/
def sc54W : Nat := 0x4350000000000000
/-- The word of `c1 = 3/2 + 7408/2^23`. -/
def c1W : Nat := 0x3ff8039e00000000
/-- Words below this one (`2^-1000`) are scaled. -/
def thrW : BitVec 64 := 0x0170000000000000#64
/-- The magic constant of the seed. -/
def magicW : BitVec 64 := 0x5fe6ec85e0000000#64

/-- The Newton step on the normal `xs` (between `2^-1000` and `2^1024`), with the result scaled
by `sc2`, in the mode `m`. -/
noncomputable def coreK (m : Mode) (xs sc2 : Binary64) : Binary64 :=
  let y : Binary64 := ExecFloat.Binary.ofNatBits
    (magicW - (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs) >>> 1)).toNat
  let h := ExecFloat.Binary.mul xs (ExecFloat.Binary.ofNatBits halfW : Binary64) m
  let t1 := ExecFloat.Binary.mul h y m
  let t2 := ExecFloat.Binary.mul t1 y m
  let r := ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits c1W : Binary64) t2 m
  let ys := ExecFloat.Binary.mul y sc2 m
  ExecFloat.Binary.mul ys r m

/-- The kernel in the mode `m`. -/
noncomputable def p43K (m : Mode) (x : Binary64) : Binary64 :=
  let c := decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < thrW.toNat)
  let sc : Binary64 :=
    if c then ExecFloat.Binary.ofNatBits sc108W else ExecFloat.Binary.ofNatBits oneW
  let sc2 : Binary64 :=
    if c then ExecFloat.Binary.ofNatBits sc54W else ExecFloat.Binary.ofNatBits oneW
  coreK m (ExecFloat.Binary.mul x sc m) sc2

/-- The kernel in the context `[w, x]`. -/
def kerIR : Exp [.u64, .f64] .f64 :=
  .note (.rem "1/sqrt(x) by a bit-trick seed and one Newton step, without FMA.") <|
  .note (.rem "x below 2^-1000 (all subnormals) is scaled by 2^108, the result by 2^54.") <|
  .let_ "small" (.ult (v# 0) (.word thrW))
  (.let_ "sc" (.ite (v# 0) (.f64 sc108W) (.f64 oneW))
  (.let_ "sc2" (.ite (v# 1) (.f64 sc54W) (.f64 oneW))
  (.let_ "xs" (.mul64 (v# 4) (v# 1))
  (.note (.rem "\nSeed y from the bits: a magic constant minus half the word.") <|
  .let_ "y" (.ofBits64 (.isub (.word magicW) (.shr (.bits64 (v# 0)) 1)))
  (.note (.rem "\nNewton step y * (c1 - (xs/2) * y^2), c1 = 3/2 + 7408/2^23.") <|
  .let_ "h" (.mul64 (v# 1) (.f64 halfW))
  (.let_ "t1" (.mul64 (v# 0) (v# 1))
  (.let_ "t2" (.mul64 (v# 0) (v# 2))
  (.let_ "r" (.sub64 (.f64 c1W) (v# 0))
  (.let_ "ys" (.mul64 (v# 4) (v# 6))
  (.mul64 (v# 0) (v# 1)))))))))))

/-- The program. -/
def fn : Fn1D := ⟨"mathri_rsqrt_p43", rsOfKer64 kerIR⟩

theorem fn_runM (m : Mode) (x : Binary64) : fn.runM m x = rsShell64 (p43K m) x :=
  rsOfKer64_runM kerIR p43K "mathri_rsqrt_p43"
    (fun _ _ => by unfold kerIR p43K; simp only [Exp.evalM, Env.get]; rfl) m x

end Mathri.Rsqrt.F64.P43
