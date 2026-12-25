/-
`mathri_cbrtf_in` on the kernel of `mathri_cbrtf_cr` (`Mathri.Cbrt.F32.cbKer`), in every rounding
mode, as a MathriIR program and its Lean model `cbInF`. The cr program ends with `rnd(y)` on the
fast path and `rnd(z)` on the cold path (`cbHardZ`: the grid point `b`, or `b` nudged by one
binary64 word); this one takes the two ends of the same binary64 instead:

    ±0, ±∞, NaN             `[x + x, x + x]`: `[±0, ±0]`, `[±∞, ±∞]`, `[NaN, NaN]`
    fast path               the ends of `y` by one comparison (`Mathri.F32.tail2IR`: `y` lies
                            strictly inside a cell of the 25-bit grid, `fast_cell`)
    cold path (`cbHardZ`)   the ends of `z` by two comparisons (`Mathri.F32.tail3IR`: `z` lies
                            strictly inside a cell or is the binary32 `∛x`, `hard_cell`)
-/
module

public import Mathri.Cbrt.F32.Fn
public import Mathri.F32.EndsSelEx
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 tail2FM tail2IR tail2IR_evalM tail3FM tail3IR tail3IR_evalM)

/-! ## The Lean model -/

section
variable (m : Mode)

/-- The kernel's ends, on a finite nonzero `x`. -/
noncomputable def cbInKer (x : Binary32) : Ends32 :=
  let wd := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x))
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cbY m wd))
  if ((wy + 32#64) &&& 0xfffffff#64).toNat < (64#64).toNat then tail3FM m (cbHardZ wy wd)
  else tail2FM m (cbY m wd)

/-- The model of `mathri_cbrtf_in`. -/
noncomputable def cbInF (x : Binary32) : Ends32 :=
  let a := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if (a - 1#32).toNat < (0x7f7fffff#32).toNat then cbInKer m x
  else (ExecFloat.Binary.add x x m, ExecFloat.Binary.add x x m, ())

end

/-! ## The MathriIR -/

/-- The cold path's ends, of the parameters `[wy, wd]` (context `[wd, wy]`). -/
def cbHardInIR : Exp [.u64, .u64] (.tup [.f32, .f32]) :=
  cbHardLets (.let_ "z" (.note (.rem "\nCold path: the interval ends of z by two comparisons.")
      cbHardZIR)
    tail3IR)

/-- The program, on `x` in context `[a, w, x]` (`w` its word, `a` that of `|x|`). -/
def cbInIR : Exp [.f32] (.tup [.f32, .f32]) :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrtf_in: [lo, hi] around cbrt(x), from the double y of cbrtf_cr.")
      (.bits (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    -- wd: [wd, a, w, x]
    (.let_ "wd" (.bits64 (.ext (v# 2)))
    -- wy: [wy, wd, a, w, x]
    (.let_ "wy" (.bits64 cbYIR)
      (.ite (.ult (.and (.iadd (v# 0) (.word 32#64)) (.word 0xfffffff#64)) (.word 64#64))
        (.call (ps := [.u64, .u64]) (params := ["wy", "wd"]) "cbrtf_hard_in" .cold cbHardInIR
          (.tcons (v# 0) (.tcons (v# 1) .tnil)))
        -- y: [y, wy, wd, a, w, x]
        (.let_ "y"
            (.note
              (.rem "\ny is strictly inside a cell of the 25-bit grid: ends by one comparison.")
          (.ofBits64 (v# 0))) tail2IR))))
    -- r: [r, a, w, x]
    (.let_ "r" (.note (.rem "\nZero, infinities and NaN: both ends x + x.")
        (.add (v# 2) (v# 2))) (.tcons (v# 0) (.tcons (v# 0) .tnil)))))

/-- The program. -/
def inFn : Fn1I := ⟨"mathri_cbrtf_in", cbInIR⟩

/-! ## The program runs as its model -/

private theorem cbHardInIR_evalM' (m : Mode) (wy wd : BitVec 64) :
    cbHardInIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons wd (.cons wy .nil)) =
      tail3FM m (cbHardZ wy wd) := by
  unfold cbHardInIR
  rw [cbHardLets_evalM]
  simp -zeta only [Exp.evalM, tail3IR_evalM, cbHardZIR_evalM]
  rfl

/-- The same, at the type of a call's body (`ps.reverseAux []`). -/
private theorem cbHardInIR_evalM (m : Mode) (wy wd : BitVec 64) :
    @Exp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ([Ty.u64, Ty.u64].reverseAux [])
      (.tup [.f32, .f32]) cbHardInIR (.cons wd (.cons wy .nil)) = tail3FM m (cbHardZ wy wd) :=
  cbHardInIR_evalM' m wy wd

/-- **`mathri_cbrtf_in` in the mode `m` is its model.** -/
theorem inFn_runM (m : Mode) (x : Binary32) :
    inFn.runM m x = ((cbInF m x).1, (cbInF m x).2.1) := by
  unfold inFn Fn1I.runM cbInIR cbInF cbInKer
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cbYIR_evalM, Env.pushT, ofBits_bits,
    cbHardInIR_evalM, tail2IR_evalM]
  rfl

end Mathri.Cbrt.F32
