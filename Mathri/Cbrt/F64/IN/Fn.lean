/-
`mathri_cbrt_in` as MathriIR and as its Lean model in the rounding mode `m`: the grid point
`(b, side, Eb)` of `mathri_cbrt_cr` (`Mathri.Cbrt.F64.cbPt`), then the binary64 ends of the cell
of `∛|x|` (`Mathri.F64.cellPtIn`) in place of the last rounded addition. `±0`, `±∞` give
`[x, x]`, NaN gives `[NaN, NaN]` (`x + x`).
-/
module

public import Mathri.Cbrt.F64.CR.Fn
public import Mathri.F64.CellPtIn
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The model of `cbrt_in`. -/
noncomputable def cbInF (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let a := w &&& 0x7fffffffffffffff#64
  if (a - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
    cbPt m a (ExecFloat.Binary.ofNatBits a.toNat) (cellPtIn (w &&& 0x8000000000000000#64))
  else (add64M m x x, add64M m x x)

/-- The kernel of `cbrt_in`, in context `[sg, a, w, x]`. -/
def cbKerInIR : Exp [.u64, .u64, .u64, .f64] (.tup [.f64, .f64]) :=
  cbKerWith% (cellPtInIR (v# 20))

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def cbInIR : Exp [.f64] (.tup [.f64, .f64]) :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt_in: the double cell of cbrt(x), from the grid point of cbrt_cr.")
      (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    -- sg: [sg, a, w, x]
    (.let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64)) cbKerInIR)
    -- s: [s, a, w, x]
    (.let_ "s" (.note (.rem "\nZero, infinities and NaN: [x + x, x + x].")
        (.add64 (v# 2) (v# 2))) (.tcons (v# 0) (.tcons (v# 0) .tnil)))))

/-- The program. -/
def cbInFn : Fn1DI := ⟨"mathri_cbrt_in", cbInIR⟩

/-- **`cbrt_in` in the mode `m` is its model.** -/
theorem cbInFn_runM (m : Mode) (x : Binary64) : cbInFn.runM m x = cbInF m x := by
  unfold cbInFn Fn1DI.runM cbInIR cbKerInIR cbInF cbPt cbR0 cbQd cbWk cbN cbSel cubeHi
    cbG asrvIR asrv asrIR asr cbPolyIR cbPolyM cbSig cbR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, mrrIR_evalM, cbSideIR_evalM,
    cellPtInIR_evalM]
  by_cases hq :
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat
  · simp only [hq, ↓reduceIte]
    rfl
  · simp only [hq, ↓reduceIte]

end Mathri.Cbrt.F64
