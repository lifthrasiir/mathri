/-
The binary32 `exp10` programs `p0`, as MathriIR, and their Lean models in a rounding mode `m`:
the shell `Mathri.Exp2.e2IRGB` of `mathri_exp2f_p0` and `mathri_expf_p0` (the last rounding
`Mathri.F32.rndBIR`: the conversion in round-to-nearest, on the words in the other modes) with the
thresholds of `exp10`,

    x not finite             → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 0x1.344136p5         → +∞      (the least binary32 above 128·log10 2)
    x ≤ -0x1.693c6cp5        → +0      (the greatest binary32 below -150·log10 2)
    otherwise                → rnd(y)

around the binary32 `exp`'s kernels (`Mathri.Exp.efKerFmaIR`, `efKerIR`) with `log2 10 ≈ IH + IL`
in place of `1/log 2`: `x·log2 10 = k/64 + r`, then the core of `exp2`.
-/
module

public import Mathri.Exp.F32.P0.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats

/-- `0x1.344136p5`, the least binary32 above `128·log10 2`: `x < cHi` is `x < 128·log10 2`. -/
def wHiT32 : Nat := 0x421a209b

/-- `-0x1.693c6ap5`, the binary32 next to the greatest one below `-150·log10 2`: `x < cLo` is
`x ≤ -150·log10 2`. -/
def wLoT32 : Nat := 0xc2349e35

theorem efKerFmaIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerFmaIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerFmaM m E x := by
  simp only [efKerFmaIR, Exp.evalM, Env.get, e2CoreFmaIR_evalM]
  rfl

theorem efKerIR_evalM (m : Mode) (E : EfWords) (ux : BitVec 32) (x : Binary32) :
    (efKerIR E).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      efKerM m E x := by
  simp only [efKerIR, Exp.evalM, Env.get, e2CoreIR_evalM]
  rfl

/-- The program with FMA: `mathri_exp10f_p0`. -/
def e10FnFma (E : EfWords) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHiT32 wLoT32 (efKerFmaIR E)⟩

/-- The FMA-free program with the same last rounding: `mathri_exp10f_p0` without FMA. -/
def e10FnB (E : EfWords) (name : String) : Fn1 :=
  ⟨name, e2IRGB wHiT32 wLoT32 (efKerIR E)⟩

/-- **The program with FMA in the mode `m` is the model.** -/
theorem e10FnFma_runM (m : Mode) (E : EfWords) (name : String) (x : Binary32) :
    (e10FnFma E name).runM m x =
      e2FGW wHiT32 wLoT32 (fun x => F32.rndBF m (efKerFmaM m E x)) x :=
  e2IRGB_evalM m wHiT32 wLoT32 (efKerFmaIR_evalM m E) x

/-- **The FMA-free program in the mode `m` is the model.** -/
theorem e10FnB_runM (m : Mode) (E : EfWords) (name : String) (x : Binary32) :
    (e10FnB E name).runM m x = e2FGW wHiT32 wLoT32 (fun x => F32.rndBF m (efKerM m E x)) x :=
  e2IRGB_evalM m wHiT32 wLoT32 (efKerIR_evalM m E) x

end Mathri.Exp10
