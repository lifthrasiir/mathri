/-
The last rounding of the binary32 any-mode programs, binary64 to binary32, in any
rounding mode (`rndBIR`): one plain conversion (`rnd`) in round-to-nearest, the rounding on the
words (`Mathri.F32.rndWIR`) in every other mode. The mode is told by binary64 arithmetic, with no
read of a mode register and independent of the argument (`rnTestIR`): with `a = 1` behind an
optimization barrier,

    a - 2^-60 < a + 2^-53

is false in round-to-nearest-even only (both sides 1; ties away gives `1 + 2^-52` on the right,
upward the same, downward and toward zero `1 - 2^-53` on the left). So the conversion runs only
in round-to-nearest-even, where it is `RN` itself; `rndBF_spec`: either way a finite binary32 at
least as close as `RN`, as `Mathri.F32.rndWF_spec`.
-/
module

public import Mathri.F32.RndW
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Whether the mode is not round-to-nearest-even, by binary64 arithmetic on `1` behind a barrier:
`1 - 2^-60 < 1 + 2^-53`. -/
def rnTestIR {Γ : List Ty} : Exp Γ .bool :=
  .note (.rem "True unless rounding to nearest even: 1 - 2^-60 < 1 + 2^-53 is false only") <|
  .note (.rem "there. The barrier keeps the compiler from folding it.") <|
  .let_ "one" (.opq64 (.f64 0x3ff0000000000000))
    (.lt64 (.sub64 (v# 0) (.f64 0x3c30000000000000)) (.add64 (v# 0) (.f64 0x3ca0000000000000)))

theorem rnTestIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    (rnTestIR (Γ := Γ)).evalM m pool ρ = !(decide (m = .nearest)) := by
  cases m <;> simp only [rnTestIR, Exp.evalM, Env.get] <;> decide +kernel

/-- The last rounding of `a`: the conversion in round-to-nearest-even, else on the words. -/
def rndBIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32 :=
  .note (.rem "Last rounding to float: the plain conversion in round-to-nearest, else the") <|
  .note (.rem "rounding on the bits.") <|
  .let_ "y" a (.ite rnTestIR (F32.rndWIR (v# 0)) (.rnd (v# 0)))

/-- What `rndBIR` computes in the mode `m`. -/
def rndBF (m : Mode) (y : Binary64) : Binary32 :=
  if m = .nearest then rndF y else F32.rndWF y

theorem rndBIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (rndBIR a).evalM m pool ρ = rndBF m (a.evalM m pool ρ) := by
  cases m <;> simp only [rndBIR, Exp.evalM, Env.get, rnTestIR_evalM, F32.rndWIR_evalM, rndBF] <;>
    rfl

/-- **`rndBF`**: on a finite binary64 up to the largest finite binary32, in any mode a finite
binary32 at least as close as `RN`. -/
theorem rndBF_spec (m : Mode) {y : Binary64} (hy : F64.Fin64 y)
    (hr : |F64.val y| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    F32.Fin32 (rndBF m y) ∧
      |F32.val (rndBF m y) - F64.val y| ≤ |Model.roundAt F32.fmt (F64.val y) - F64.val y| := by
  unfold rndBF
  split
  · obtain ⟨hf, hv⟩ := rnd_spec_max hy hr
    exact ⟨hf, by rw [hv]⟩
  · exact F32.rndWF_spec hy hr

end Mathri.F32
