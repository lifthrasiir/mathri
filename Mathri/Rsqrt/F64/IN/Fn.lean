/-
`mathri_rsqrt_in` as MathriIR and as its Lean model in the rounding mode `m`: the grid point
`(b, side, Eb)` of `mathri_rsqrt_cr` (`Mathri.Rsqrt.F64.rsPt`), then the binary64 ends of the cell
of `1/√x` (`Mathri.F64.cellPtIn`, shared with `mathri_cbrt_in`) in place of the last rounded
addition. `±0` give `[±∞, ±∞]` (division by zero), `+∞` gives `[+0, +0]`, the rest (`x < 0`, NaN)
`[NaN, NaN]` (invalid), as `mathri_rsqrt_cr`.
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.F64.CellPtIn
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The model of `rsqrt_in`. -/
noncomputable def rsInF (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (w - 1#64).toNat < (0x7fefffffffffffff#64).toNat then rsPt m w x (cellPtIn 0#64)
  else if w <<< 1 = 0#64 then
    (ExecFloat.Binary.ofNatBits ((w &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64).toNat,
      ExecFloat.Binary.ofNatBits ((w &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64).toNat)
  else if w = 0x7ff0000000000000#64 then
    (ExecFloat.Binary.ofNatBits (0#64).toNat, ExecFloat.Binary.ofNatBits (0#64).toNat)
  else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

/-- The kernel of `rsqrt_in`, in context `[w, x]`. -/
def rsKerInIR : Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  rsKerWith% (cellPtInIR (.word 0#64))

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def rsInIR : Exp [.f64] (.tup [.f64, .f64]) :=
  -- w: [w, x]
  .note (.rem "Enclosure [lo, hi] of 1/sqrt(x) in doubles, rounded down and up.") <|
  .let_ "w" (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    rsKerInIR
    (.note (.rem "+-0: [+-inf, +-inf] (divide by zero), +inf: [+0, +0], else NaN (invalid).") <|
    .ite (.eq (.shl (v# 0) 1) (.word 0#64))
      (.flag .divByZero (v# 1)
        (.let_ "r"
          (.ofBits64 (.or (.and (v# 0) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64)))
          (.tcons (v# 0) (.tcons (v# 0) .tnil))))
      (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
        (.let_ "r" (.ofBits64 (.word 0#64)) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
        (.flag .invalid (v# 1)
          (.let_ "r" (.ofBits64 (.word 0x7ff8000000000000#64))
            (.tcons (v# 0) (.tcons (v# 0) .tnil)))))))

/-- The program. -/
def rsInFn : Fn1DI := ⟨"mathri_rsqrt_in", rsInIR⟩

/-- **`rsqrt_in` in the mode `m` is its model.** -/
theorem rsInFn_runM (m : Mode) (x : Binary64) : rsInFn.runM m x = rsInF m x := by
  unfold rsInFn Fn1DI.runM rsInIR rsKerInIR rsInF rsPt rsR0 rsWk rsN rsSel
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, mrrIR_evalM, rsSideIR_evalM,
    cellPtInIR_evalM]
  by_cases hq : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat
  · simp only [hq, ↓reduceIte]
    rfl
  · by_cases hz : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) <<< 1 = 0#64
    · simp only [hq, hz, ↓reduceIte]
    · by_cases hi : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64
      · simp only [hq, hz, ↓reduceIte]
        simp only [hi, ↓reduceIte]
      · simp only [hq, hz, hi, ↓reduceIte]

end Mathri.Rsqrt.F64
