/-
`mathri_rsqrtf_in` on the kernel of `mathri_rsqrtf_cr` (`Mathri.Rsqrt.F32.rsKer`), in every rounding
mode, as a MathriIR program and its Lean model `rsInF`. The cr program ends with `rnd(y)` on the
fast path and `rnd(z)` on the cold path (`rsHardZ`: the grid point `b`, or `b` nudged by one
binary64 word); this one takes the two ends of the same binary64 instead:

    ±0, +∞, x < 0, NaN      `[r, r]` for the result `r` of the cr program: `[±∞, ±∞]`, `[+0, +0]`,
                            `[NaN, NaN]`
    fast path               the ends of `y` by one comparison (`Mathri.F32.tail2IR`: `y` lies
                            strictly inside a cell of the 25-bit grid, `fast_cell`)
    cold path (`rsHardZ`)   the ends of `z` by two comparisons (`Mathri.F32.tail3IR`: `z` lies
                            strictly inside a cell or is the binary32 `1/√x`, `hard_cell`)
-/
module

public import Mathri.Rsqrt.F32.CR.Fn
public import Mathri.F32.EndsSelEx
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 tail2FM tail2IR tail2IR_evalM tail3FM tail3IR tail3IR_evalM)

/-! ## The Lean model -/

section
variable (m : Mode)

/-- The kernel's ends, on a finite `x > 0`. -/
noncomputable def rsInKer (x : Binary32) : Ends32 :=
  let wd := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x))
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rsY m (extM m x)))
  if ((wy + 32#64) &&& 0xfffffff#64).toNat < (64#64).toNat then tail3FM m (rsHardZ wy wd)
  else tail2FM m (rsY m (extM m x))

/-- The model of `mathri_rsqrtf_in`. -/
noncomputable def rsInF (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    rsInKer m x
  else (rsF m x, rsF m x, ())

end

/-! ## The MathriIR -/

/-- The cold path's ends, of the parameters `[wy, wd]` (context `[wd, wy]`). -/
def rsHardInIR : Exp [.u64, .u64] (.tup [.f32, .f32]) :=
  rsHardLets (.note (.rem "Hard case: ends around z, the exactly decided binary64") <|
    .let_ "z" rsHardZIR tail3IR)

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def rsInIR : Exp [.f32] (.tup [.f32, .f32]) :=
  -- w: [w, x]
  .note (.rem "Ends of rsqrt(x): y = sqrt(d)*(1/d) in binary64 with d = x") <|
  .let_ "w" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    -- d: [d, w, x]
    (.let_ "d" (.ext (v# 1))
    -- wy: [wy, d, w, x]
    (.let_ "wy" (.bits64 (.mul64 (.sqrt64 (v# 0)) (.div64 (.f64 wOne64) (v# 0))))
      (.note (.rem "Near a binary32 value or midpoint: the hard path, else y decides both ends")
      (.ite (.ult (.and (.iadd (v# 0) (.word 32#64)) (.word 0xfffffff#64)) (.word 64#64))
        (.call (ps := [.u64, .u64]) (params := ["wy", "wd"]) "rsqrtf_hard_in" .cold rsHardInIR
          (.tcons (v# 0) (.tcons (.bits64 (v# 1)) .tnil)))
        -- y: [y, wy, d, w, x]
        (.let_ "y" (.ofBits64 (v# 0)) tail2IR)))))
    -- r: [r, w, x]
    (.note (.rem "Special inputs: the same value at both ends")
    (.let_ "r" rsShellIR (.tcons (v# 0) (.tcons (v# 0) .tnil)))))

/-- The program. -/
def inFn : Fn1I := ⟨"mathri_rsqrtf_in", rsInIR⟩

/-! ## The program runs as its model -/

private theorem rsHardInIR_evalM' (m : Mode) (wy wd : BitVec 64) :
    rsHardInIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons wd (.cons wy .nil)) =
      tail3FM m (rsHardZ wy wd) := by
  unfold rsHardInIR
  rw [rsHardLets_evalM]
  simp -zeta only [Exp.evalM, tail3IR_evalM, rsHardZIR_evalM]
  rfl

/-- The same, at the type of a call's body (`ps.reverseAux []`). -/
private theorem rsHardInIR_evalM (m : Mode) (wy wd : BitVec 64) :
    @Exp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ([Ty.u64, Ty.u64].reverseAux [])
      (.tup [.f32, .f32]) rsHardInIR (.cons wd (.cons wy .nil)) = tail3FM m (rsHardZ wy wd) :=
  rsHardInIR_evalM' m wy wd

/-- **`mathri_rsqrtf_in` in the mode `m` is its model.** -/
theorem inFn_runM (m : Mode) (x : Binary32) :
    inFn.runM m x = ((rsInF m x).1, (rsInF m x).2.1) := by
  unfold inFn Fn1I.runM rsInIR rsInF rsInKer
  by_cases h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat <
      (0x7f7fffff#32).toNat
  · simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, ofBits_bits, rsHardInIR_evalM,
      tail2IR_evalM, h, ite_true]
    rfl
  · simp only [rsShellIR, Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, h, ite_false]
    unfold rsF
    simp only [h, ite_false]

end Mathri.Rsqrt.F32
