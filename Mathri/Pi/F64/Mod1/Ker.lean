/-
What the table-free kernels of the binary64 `sinpi` and `cospi` share: the sign word of the shifted
sum and `flipD` in a program, `t·t` for `|t| ≤ 1/2` within `2^-56` (`sq_near`), and the magnitude of
one step of a polynomial (`bnd`).
-/
module

public import Mathri.Pi.F64.Mod1.Shell
public import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pi.Mod1D

open Mathri.IR Mathri.F64 Mathri.Pi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The sign word of `kf`'s low bit. -/
def sgW (kf : Binary64) : BitVec 64 := bits64 kf <<< 63

/-- `flipD`, in a program. -/
def flipIR {Γ : List Ty} (y : Exp Γ .f64) (kf : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 y) (.shl (.bits64 kf) 63))

/-- The magnitude of `ab + c`. -/
theorem bnd {A B C a b c M : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (hC : |C| ≤ c)
    (h : a * b + c ≤ M) : |A * B + C| ≤ M :=
  (abs_add_le _ _).trans ((add_le_add (pm hA hB) hC).trans h)

/-- `t·t` for `|t| ≤ 1/2`. -/
theorem sq_near {t : Binary64} (ft : Fin64 t) (h : |val t| ≤ 1 / 2) :
    Near (t * t) (val t * val t) (2 ^ (-56 : ℤ)) := by
  have h4 : |val t * val t| ≤ 1 / 4 := (pm h h).trans (by norm_num)
  have ff : Fin64 (t * t) := mul_fin ft ft (h4.trans (by norm_num))
  refine ⟨ff, ?_⟩
  rw [mul_val ff]
  rcases lt_or_eq_of_le h4 with hlt | heq
  · have := rnd_half (z := val t * val t) (-2) (by norm_num) (by
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; exact hlt)
    simpa using this
  · have hv : val t * val t = 1 / 4 := by rw [← heq, abs_of_nonneg (mul_self_nonneg _)]
    have g : OnGrid (1 / 4 : ℝ) := by
      have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num); convert this using 1; norm_num
    rw [hv, roundAt_of_onGrid g, sub_self, abs_zero]; positivity

theorem zero_val : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

end Mathri.Pi.Mod1D
