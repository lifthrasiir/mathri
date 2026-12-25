/-
The statements of the axioms of binary32 functions computed by a faithful binary64 program and
rounded once: the binary64 value is within `2·2^-53·|F|` of `F`, so that it rounds to binary32 as `F`
does unless `F` lies that close to a rounding boundary.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- `RN`: on every enumerated `x` (`dom`), either `x` is listed with the word of `RN(g x)`, or `RN` is
the same at the two ends `g x ∓ 2·2^-53·|g x|`. -/
def WideTMD (g : ℝ → ℝ) (dom : ℕ → Prop) (hard : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (ExecFloat.Binary.toNatBits x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (g (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary32)
    | none => Model.roundAt fmt (g (val x) - 2 / 2 ^ 53 * |g (val x)|) =
        Model.roundAt fmt (g (val x) + 2 / 2 ^ 53 * |g (val x)|)

/-- The half-width of the interval free of binary32 values around `F`. -/
noncomputable def wideInB (F : ℝ) : ℝ := 2 / 2 ^ 53 * |F| + 1 / 2 ^ 150

/-- The enclosures: on every enumerated `x`, either `x` is listed with the words of the strict
enclosure of `g x`, or no binary32 lies within `wideInB` of it. -/
def WideInTMD (g : ℝ → ℝ) (dom : ℕ → Prop) (hard : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, Fin32 x → dom (ExecFloat.Binary.toNatBits x) →
    match hard.lookup (ExecFloat.Binary.toNatBits x) with
    | some (l, h) => Encl (ExecFloat.Binary.ofNatBits l) (ExecFloat.Binary.ofNatBits h) (g (val x)) ∧
        (l ≠ h → ∀ z : Binary32, Fin32 z → val z ≠ g (val x))
    | none => ∀ y : Binary32, Fin32 y → wideInB (g (val x)) < |val y - g (val x)|

end Mathri.TMD
