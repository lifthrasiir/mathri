/-
The FMA-free variant of the correctly rounded binary64 `exp`: the accurate path alone, in the
shell of `Mathri.Exp.F64.Fn` (`e64AccOnlyFn` with `exp`'s thresholds). The fast path needs FMA for
its reduction and `tl`; the accurate path works on integers only. Correctly rounded under the
axiom `Mathri.TMD.exp_tmd` (`efAccOnlyFn_spec`), and slow: every input takes the accurate path.
-/
import Mathri.Exp2.F64.CR.NoFma
import Mathri.Exp.F64.CR.Spec

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- **Correctly rounded**, from the promise of the accurate path. -/
theorem efAccOnlyFn_spec {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (hA : ExpAccSpec64 accF)
    (name : String) : ExpSpec64CR (e64AccOnlyFn wHiE64 wLoE64 acc name).run := by
  rw [show (e64AccOnlyFn wHiE64 wLoE64 acc name).run =
      e64ShellG wHiE64 wLoE64 (e64AccOnlyMainF accF) from
    funext (e64AccOnlyFn_run wHiE64 wLoE64 hacc name)]
  refine ⟨fun x hx hhi => ?_, efShell_ends _⟩
  have hL := Mathri.Real.log2_pos
  rcases efShell_fin (e64AccOnlyMainF accF) hx hhi with
    ⟨hl, he⟩ | ⟨ht, he⟩ | ⟨hl, hX, ht, he⟩
  · rw [he, Mathri.Real.exp_eq_two_rpow,
      roundAt_two_rpow_m1075 (by rw [div_le_iff₀ hL]; exact hl)]
    exact zero64_spec
  · rw [he, roundAt_exp_tiny64 ht]; exact one64_spec
  · rw [he]; exact hA x hx hl hX ht

end Mathri.Exp
