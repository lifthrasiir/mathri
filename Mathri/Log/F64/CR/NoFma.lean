/-
The FMA-free variant of the correctly rounded binary64 `log`: the accurate path alone, in the
shell of `Mathri.Log2.F64.CR.NoFma` (`l64AccOnlyFn`). Correctly rounded under the axiom
`Mathri.TMD.log_tmd`, and slow: every input takes the accurate path.
-/
module

public import Mathri.Log2.F64.CR.NoFma
public import Mathri.Log.F64.CR.Spec

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- **Correctly rounded**, from the promise of the accurate path. -/
theorem lnAccOnlyFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (hA : LnAccSpec accF)
    (name : String) : LogSpec64CR (l64AccOnlyFn acc name).run := by
  rw [show (l64AccOnlyFn acc name).run = l64Shell (l64AccOnlyMainF accF) from
    funext (l64AccOnlyFn_run hacc name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos]
  exact hA x hx hpos

end Mathri.Log
