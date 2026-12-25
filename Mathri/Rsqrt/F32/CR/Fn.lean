/-
`mathri_rsqrtf_cr` as MathriIR and as its Lean model in the rounding mode `m` (every operation
rounding in `m`, `rsF`, `fn_runM`). With `d = x` in binary64 (exact) and its word `wd`:

    0 < x < ∞:   y = √d · (1/d)        within 3·2^-52 relative (`ker_err`)
      the low 28 bits of y's word within 32 of a multiple of 2^28   → the cold path `rsHard`
      otherwise                                                    → rnd(y)
    ±0:          ±∞ (division by zero)
    +∞:          +0
    otherwise:   NaN (invalid; x < 0, -∞ and NaN)

A binary32 value or midpoint is a binary64 whose low 28 bits are zero. The cold path takes the
nearest such `b = B·2^e` (word `cb·2^28`, `B` of 25 bits) and the sign of `b²·x - 1`, exactly in
64-bit integers: `b²·x = B²·X·2^-K` for the 24-bit significand `X` of `x` and some `K ≥ 64`, and
`B²·X` is within `2^63` of `2^K`, so `D = X·B·B` modulo `2^64` is `B²·X - 2^K` as a signed word.
Then `z = b` on `D = 0` (`x = b⁻²`), else `b` nudged by one binary64 ulp toward `1/√x`, and
`rnd(z)`. The program uses no FMA.
-/
module

public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

section
variable (m : Mode)

/-- The binary64 of the cold path, from the words `wy` of `y > 0` and `wd` of `x`: `cb` the index of
the nearest point `b` of the 25-bit grid (word `cb·2^28`, `B = 2^24 + cb mod 2^24`), nudged by one
word toward `1/√x` unless `x = b⁻²`. -/
def rsHardZ (wy wd : BitVec 64) : Binary64 :=
  let cb := (wy + 0x8000000#64) >>> 28
  let D := (((wd &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29) *
    ((cb &&& 0xffffff#64) ||| 0x1000000#64) * ((cb &&& 0xffffff#64) ||| 0x1000000#64)
  ExecFloat.Binary.ofNatBits
    (if D = 0#64 then cb <<< 28 else if D.toNat < (0x8000000000000000#64).toNat then (cb <<< 28) - 1#64
      else (cb <<< 28) + 1#64).toNat

/-- The cold path: `rnd` of `rsHardZ`. -/
noncomputable def rsHard (wy wd : BitVec 64) : Binary32 := rndM m (rsHardZ wy wd)

/-- `y = √d · (1/d)`. -/
noncomputable def rsY (d : Binary64) : Binary64 :=
  mul64M m (ExecFloat.Binary.sqrt d m) (div64M m (f64w wOne64) d)

/-- The kernel, on a finite `x > 0`. -/
noncomputable def rsKer (x : Binary32) : Binary32 :=
  let wd := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x))
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rsY m (extM m x)))
  if ((wy + 32#64) &&& 0xfffffff#64).toNat < (64#64).toNat then rsHard m wy wd
  else rndM m (rsY m (extM m x))

/-- The model of `rsqrtf`. -/
noncomputable def rsF (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    rsKer m x
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x80000000#32) ||| 0x7f800000#32).toNat
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The MathriIR -/

/-- The binary64 of the cold path, in the context `[wb, D, B, cb, wd, wy]`. -/
def rsHardZIR : Exp [.u64, .u64, .u64, .u64, .u64, .u64] .f64 :=
  .ofBits64
    (.ite (.eq (v# 1) (.word 0#64)) (v# 0)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.isub (v# 0) (.word 1#64))
        (.iadd (v# 0) (.word 1#64))))

/-- The cold path around `body`, of the parameters `[wy, wd]` (context `[wd, wy]`). -/
def rsHardLets {τ : Ty} (body : Exp [.u64, .u64, .u64, .u64, .u64, .u64] τ) :
    Exp [.u64, .u64] τ :=
  -- cb: [cb, wd, wy]
  .note (.rem "b = B*2^e: the nearest 25-bit point to y; D = X*B^2 mod 2^64 = b^2*x*2^K - 2^K") <|
  .let_ "cb" (.shr (.iadd (v# 1) (.word 0x8000000#64)) 28)
  -- B: [B, cb, wd, wy]
  (.let_ "B" (.or (.and (v# 0) (.word 0xffffff#64)) (.word 0x1000000#64))
  -- D: [D, B, cb, wd, wy]
  (.let_ "D" (.imul (.imul (.shr (.or (.and (v# 2) (.word 0xfffffffffffff#64))
      (.word 0x10000000000000#64)) 29) (v# 0)) (v# 0))
  -- wb: [wb, D, B, cb, wd, wy]
  (.let_ "wb" (.shl (v# 2) 28)
  body)))

/-- The cold path, of the parameters `[wy, wd]` (context `[wd, wy]`). -/
def rsHardIR : Exp [.u64, .u64] .f32 :=
  .note (.rem "Hard case: y is close to a binary32 value or midpoint. Sign of b^2*x - 1 (=") <|
  .note (.rem "D),") <|
  .note (.rem "then z = b if x = b^-2, else b moved one binary64 ulp toward 1/sqrt(x), and") <|
  .note (.rem "round z.") <|
  rsHardLets (.rnd rsHardZIR)

/-- The program for the inputs that are no finite positive `x`, in the context `[w, x]`. -/
def rsShellIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "+-0 gives +-inf, +inf gives +0, anything else (x < 0, NaN) gives NaN") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
    (.flag .divByZero (v# 1)
      (.ofBits (.or (.and (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def rsIR : Exp [.f32] .f32 :=
  -- w: [w, x]
  .note (.rem "rsqrt(x) = sqrt(d)*(1/d) in binary64 with d = x, then rounded") <|
  .let_ "w" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    -- d: [d, w, x]
    (.let_ "d" (.ext (v# 1))
    -- wy: [wy, d, w, x]
    (.let_ "wy" (.bits64 (.mul64 (.sqrt64 (v# 0)) (.div64 (.f64 wOne64) (v# 0))))
      (.note (.rem "y is within 3*2^-52 relative: rounding is safe unless its low 28 bits") <|
      .note (.rem "are within") <|
      .note (.rem "32 of a multiple of 2^28")
      (.ite (.ult (.and (.iadd (v# 0) (.word 32#64)) (.word 0xfffffff#64)) (.word 64#64))
        (.call (ps := [.u64, .u64]) (params := ["wy", "wd"]) "rsqrtf_hard" .cold rsHardIR
          (.tcons (v# 0) (.tcons (.bits64 (v# 1)) .tnil)))
        (.rnd (.ofBits64 (v# 0)))))))
    rsShellIR)

/-- The program. -/
def fn : Fn1 := ⟨"mathri_rsqrtf_cr", rsIR⟩

/-! ## The program runs as its model -/

private theorem rsHardIR_evalM' (m : Mode) (wy wd : BitVec 64) :
    rsHardIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons wd (.cons wy .nil)) =
      rsHard m wy wd := by
  simp only [rsHardIR, rsHardLets, rsHardZIR, rsHard, rsHardZ, Exp.evalM, Env.get,
    decide_eq_true_eq]
  rfl

/-- `rsHardZIR` on the words of its context. -/
theorem rsHardZIR_evalM (m : Mode) (pool : Nat → Binary32) (wb D B cb wd wy : BitVec 64) :
    rsHardZIR.evalM m pool (.cons wb (.cons D (.cons B (.cons cb (.cons wd (.cons wy .nil)))))) =
      ExecFloat.Binary.ofNatBits
        ((if D = 0#64 then wb else if D.toNat < (0x8000000000000000#64).toNat then wb - 1#64
          else wb + 1#64)).toNat := by
  simp only [rsHardZIR, Exp.evalM, Env.get, decide_eq_true_eq]

/-- `rsHardLets body` runs `body` on the words of the cold path, as `rsHardZ` computes them. -/
theorem rsHardLets_evalM {τ : Ty} (body : Exp [.u64, .u64, .u64, .u64, .u64, .u64] τ) (m : Mode)
    (pool : Nat → Binary32) (wy wd : BitVec 64) :
    (rsHardLets body).evalM m pool (.cons wd (.cons wy .nil)) =
      let cb := (wy + 0x8000000#64) >>> 28
      let B := (cb &&& 0xffffff#64) ||| 0x1000000#64
      let D := (((wd &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>> 29) * B * B
      body.evalM m pool
        (.cons (cb <<< 28) (.cons D (.cons B (.cons cb (.cons wd (.cons wy .nil)))))) := by
  simp only [rsHardLets, Exp.evalM, Env.get]

/-- The same, at the type of a call's body (`ps.reverseAux []`). -/
private theorem rsHardIR_evalM (m : Mode) (wy wd : BitVec 64) :
    @Exp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ([Ty.u64, Ty.u64].reverseAux []) .f32
      rsHardIR (.cons wd (.cons wy .nil)) = rsHard m wy wd :=
  rsHardIR_evalM' m wy wd

/-- The bits of a binary64 are a word: `ofBits64 (bits64 y) = y`. -/
theorem ofBits_bits (y : Binary64) :
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat : Binary64) = y := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y), ExecFloat.Binary.ofNatBits_toNatBits]

/-- **`rsqrtf` in the mode `m` is its model.** -/
theorem fn_runM (m : Mode) (x : Binary32) : fn.runM m x = rsF m x := by
  unfold fn Fn1.runM rsIR rsShellIR rsF rsKer rsY
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, ofBits_bits, rsHardIR_evalM]
  rfl

end Mathri.Rsqrt.F32
