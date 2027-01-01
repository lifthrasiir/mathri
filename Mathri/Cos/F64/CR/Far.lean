/-
The correctly rounded binary64 `cos` outside the first stage's range: `Mathri.Sin.farFn` at the row `i + 64`.
-/
module

public import Mathri.Sin.F64.CR.Far
public import Mathri.Cos.Promise
import Mathri.Cos.F64.AnyMode.FullSpec
import Mathri.Cos.F64.CR.Acc
import Mathri.Cos.F64.Lower
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- **`cos`**: correctly rounded over a correctly rounded `slow`. -/
theorem farCos_spec (name sname : String) {slow : Fn1D} (hs : CosSpec64CR slow.run) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) :
    CosSpec64CR (farFn T.ws true 0x3e40000000000000#64 name sname slow).run := by
  have key := fun x => farF_cases (T := T) (cos := true) (lo := 0x3e40000000000000#64) (slow := slow.run) (x := x)
    (v := Real.cos (val x)) (fun hlo hx => (ahCos_near hok hcr .nearest hx hlo).1)
    (fun _ hx => d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)) (Real.abs_cos_le_one _)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> rw [farFn_run]
  · rcases key x with h | ⟨h1, h⟩ | ⟨-, -, h1, h2⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]
      obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      push_cast at v1
      refine ⟨f1, ?_⟩
      change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = _
      rw [v1]
      exact (roundAt_cos_tiny64 ((anLo_cond hx).1 h1)).symm
    · exact ⟨h1, h2⟩
  · rcases key x with h | ⟨h1, -⟩ | ⟨h, -⟩
    · rw [h]; exact hs.2 x hx
    · exact absurd (anInf_cond (lt_trans h1 (by decide))) hx
    · exact absurd h hx

end Mathri.Cos
