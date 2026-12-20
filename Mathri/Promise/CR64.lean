/-
Correctly rounded binary64 programs that round in every mode themselves (`Mathri.CRMode64`), the
binary64 counterpart of `Mathri.CRMode32`: listed in `Mathri.Registry.crModes64` (and
`crModes64NoFma` for an FMA-free variant), the C runs them without the rounding-mode guard.
-/
module

public import Mathri.Promise
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- A correctly rounded binary64 program of one argument that rounds in every mode itself: in
round-to-nearest it keeps the family's promise `.cr` (`impl.sound`), and in the directed modes its
result is `F` rounded in that mode (`isRound`, as `Dir64.isRound` states of an interval version's
end). The C runs it without the rounding-mode guard and without a cold path
(`Mathri.Registry.crModes64`). -/
structure CRMode64 where
  F : Family IR.Fn1D
  /-- The function (erased: it is not computed, only stated). -/
  f : Erased (ℝ → ℝ)
  dom : ℝ → Prop
  impl : Impl F
  cr : impl.acc = .cr
  isRound : ∀ {m : IR.Mode}, (m = .down ∨ m = .up ∨ m = .towardZero) →
    ∀ x : Binary64, F64.Fin64 x → dom (F64.val x) → f.out (F64.val x) ≠ 0 →
      F64.IsRound m (f.out (F64.val x)) (impl.fn.runM m x)
  /-- The theorem of `isRound`, for the C file. -/
  theorem_ : String

end Mathri
