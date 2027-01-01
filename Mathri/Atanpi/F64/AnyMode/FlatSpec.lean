/-
The programs of `Mathri.Atanpi.F64.AnyMode.FlatFn` in the directed modes: `atqF` is faithful, and from
`2^-1019` on `atqCR` is NaN or `atanpi` rounded in the mode. Each range is one of `atpF`, `atpCR`
(`Mathri.Atanpi.F64.AnyMode.Spec`) or of the FMA-free `anpF`, `anpCR`.
-/
module

public import Mathri.Atanpi.F64.AnyMode.FlatFn
public import Mathri.Atanpi.Spec
public import Mathri.F64.Mode
import Mathri.Atanpi.F64.AnyMode.Spec
public import Mathri.Atanpi.F64.AnyMode.NoFma.Spec

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

private theorem atq_lo {n : ℕ} (k : wIvTiny ≤ n) : ¬ n < wIvTiny := not_lt.2 k

/-- `atqF` is `anpF` at the ends and `atpF` between them. -/
theorem atqF_cases (m : Mode) (x : Binary64) : atqF m x = anpF m x ∨ atqF m x = atpF m x := by
  unfold atqF anpF atpF
  by_cases a : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat
  · exact .inl (by rw [ite_eq_left a, ite_eq_left a])
  · have l : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny :=
      atq_lo (le_trans (by decide) (not_lt.1 a))
    exact .inr (by rw [ite_eq_right a, ite_eq_right l])

/-- `atqCR` is `anpCR` at the ends and `atpCR` between them. -/
theorem atqCR_cases (m : Mode) (x : Binary64) :
    atqCR m x = anpCR m x ∨ atqCR m x = atpCR m x := by
  unfold atqCR anpCR atpCR
  by_cases a : (bits64 x &&& 0x7fffffffffffffff#64).toNat < 0x3df0000000000000
  · exact .inl (by rw [ite_eq_left (show _ < (0x3df0000000000000#64).toNat from a), ite_eq_left a])
  · have l : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvTiny :=
      atq_lo (le_trans (by decide) (not_lt.1 a))
    exact .inr (by
      rw [ite_eq_right (show ¬ _ < (0x3df0000000000000#64).toNat from a), ite_eq_right l])

/-- **`atqF` is faithful** on the finite inputs, and keeps a zero. -/
theorem atqF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) :
    Fin64 (atqF m x) ∧ |val (atqF m x) - atanpiR (val x)| ≤ F64.ulp (atanpiR (val x)) ∧
      (val x = 0 → atqF m x = x) := by
  rcases atqF_cases m x with h | h <;> rw [h]
  · exact anpF_spec hm hx
  · exact atpF_spec hm hx

/-- **`atqCR` is NaN or `atanpi x` rounded in the mode**, from `2^-1019` on. -/
theorem atqCR_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (lo : 0x0040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    atqCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (atanpiR (val x)) (atqCR m x) := by
  rcases atqCR_cases m x with h | h <;> rw [h]
  · exact anpCR_spec hm hx lo
  · exact atpCR_spec hm hx lo

end Mathri.Atanpi.F64.AnyMode
