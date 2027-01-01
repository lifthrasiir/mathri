/-
The two-stage correctly rounded binary64 `cos`: `sin`'s first stage (`Mathri.Sin.F64.CR.QuickFn`) at
the row `K + 64`, since `cos x = sin(x + 64·π/128)`.
-/
module

public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`cos`**: over a correctly rounded second stage, correctly rounded. -/
theorem qkCos_spec (name sname fname : String) {slow far : Fn1D} (hs : CosSpec64CR slow.run)
    (hf : CosSpec64CR far.run) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) :
    CosSpec64CR (qkFn name 0x3e40000000000000#64 64#32 T.ws sname fname slow far).run := by
  have key := qkFn_cases name (lo := 0x3e40000000000000#64) (T0 := 996) rfl (by norm_num)
    (by norm_num) (off := 64#32) hok hcr sname fname slow far
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with (h | h) | ⟨-, -, h1, h2⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]; exact hf.1 x hx
    · refine ⟨h1, ?_⟩
      rw [h2, ← Real.sin_add_pi_div_two]
      congr 2
      rw [show ((64#32).toNat : ℝ) = 64 by norm_num [show (64#32).toNat = 64 from rfl]]; ring
  · rcases key x with (h | h) | ⟨h, -⟩
    · rw [h]; exact hs.2 x hx
    · rw [h]; exact hf.2 x hx
    · exact absurd h hx

end Mathri.Cos
