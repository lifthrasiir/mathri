/-
The binary64 `cos_in` with a fast path: `sin_in`'s (`Mathri.Sin.F64.IN.Quick`) at the row `K + 64`, since
`cos x = sin(x + 64·π/128)`.
-/
module

public import Mathri.Sin.F64.IN.Quick
public import Mathri.Cos.Spec

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats

/-- **`cos`**: strict over a strict slow path. -/
theorem qkInCos_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {slow : Fn1DI}
    (hs : CosSpec64In slow.run) (name sname : String) :
    CosSpec64In (qkInFn name 0x3e40000000000000#64 64#32 T.ws sname slow).run := by
  rw [show (qkInFn name _ _ T.ws sname slow).run = _ from funext (qkInFn_run name _ _ T.ws sname slow)]
  have key := qkInF_cases (lo := 0x3e40000000000000#64) (T0 := 996) rfl (by norm_num) (by norm_num)
    (off := 64#32) hok hcr slow.run
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact hs.1 x hx
    · have e : Real.sin (val x + ((64#32).toNat : ℝ) * Real.pi / 128) = Real.cos (val x) := by
        rw [← Real.sin_add_pi_div_two]; congr 2
        rw [show ((64#32).toNat : ℝ) = 64 by norm_num [show (64#32).toNat = 64 from rfl]]; ring
      rwa [e] at h
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2 x hx
    · exact absurd h hx

end Mathri.Cos
