/-
Binary32 operations of the half-angle kernel (`Mathri.Asinh.F32.Half`), finite and rounded once:

* `rn_err`, `rn_le`, `rn_ge`: one rounding, and a bound on the grid;
* `add_ok`, `sub_ok`, `mul_ok`, `div_ok`: an operation on values below `2^64`; `sub_ex`, `add_ex`: exact when
  the result is on the grid;
* `one_spec`: the word `1`; `word_split`: a positive number of the kernel and its word.
-/
module

public import Mathri.Asinh.F32.P2.Ops
public import Mathri.Asinh.F32.P2.Fn
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem rn_err (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 24 + 1 / 2 ^ 150 := by
  have h := round_err z
  rw [Mathri.F32.u_eq, Mathri.F32.η_eq] at h
  have e : (1 : ℝ) / 2 ^ 150 = 1 / 1427247692705959881058285969449495136382746624 := by norm_num
  rw [e]; linarith only [h]

theorem rn_le {z c : ℝ} (hc : OnGrid c) (h : z ≤ c) : Model.roundAt fmt z ≤ c := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hc] at this

theorem rn_ge {z c : ℝ} (hc : OnGrid c) (h : c ≤ z) : c ≤ Model.roundAt fmt z := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hc] at this

theorem onGrid_int (n : ℤ) (h : |n| < 2 ^ 24) : OnGrid n := by
  have := onGrid_of_int n 0 h (by norm_num); rwa [zpow_zero, mul_one] at this

theorem onGrid_one : OnGrid 1 := by simpa using onGrid_int 1 (by norm_num)

/-- `2^-k` is a binary32 value. -/
theorem onGrid_pow (k : ℕ) (hk : k ≤ 149) : OnGrid (1 / 2 ^ k) := by
  have := onGrid_of_int 1 (-(k : ℤ)) (by norm_num) (by omega)
  rwa [zpow_neg, zpow_natCast, Int.cast_one, one_mul, ← one_div] at this

/-- The word `1`. -/
theorem one_spec : Fin32 (d32 wOne32) ∧ val (d32 wOne32) = 1 := by
  have := of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  exact_mod_cast this

theorem big32 {v : ℝ} (h : |v| ≤ 2 ^ 64) : |v| ≤ 2 ^ (127 : ℤ) := h.trans (by
  rw [show (127 : ℤ) = ((127 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num))

variable {x y : Binary32}

theorem add_ok (fx : Fin32 x) (fy : Fin32 y) (h : |val x + val y| ≤ 2 ^ 64) :
    Fin32 (x + y) ∧ val (x + y) = Model.roundAt fmt (val x + val y) :=
  have f := add_fin fx fy (big32 h); ⟨f, add_val f⟩

theorem sub_ok (fx : Fin32 x) (fy : Fin32 y) (h : |val x - val y| ≤ 2 ^ 64) :
    Fin32 (x - y) ∧ val (x - y) = Model.roundAt fmt (val x - val y) :=
  have f := sub_fin fx fy (big32 h); ⟨f, sub_val f⟩

theorem mul_ok (fx : Fin32 x) (fy : Fin32 y) (h : |val x * val y| ≤ 2 ^ 64) :
    Fin32 (x * y) ∧ val (x * y) = Model.roundAt fmt (val x * val y) :=
  have f := mul_fin fx fy (big32 h); ⟨f, mul_val f⟩

theorem div_ok (fx : Fin32 x) (fy : Fin32 y) (hy : val y ≠ 0) (h : |val x / val y| ≤ 2 ^ 64) :
    Fin32 (x / y) ∧ val (x / y) = Model.roundAt fmt (val x / val y) :=
  have f := div_fin32 fx fy hy (big32 h); ⟨f, div_val32 fy f⟩

theorem sub_ex (fx : Fin32 x) (fy : Fin32 y) (hg : OnGrid (val x - val y))
    (h : |val x - val y| ≤ 2 ^ 64) : Fin32 (x - y) ∧ val (x - y) = val x - val y :=
  have f := sub_fin fx fy (big32 h); ⟨f, sub_exact f hg⟩

theorem add_ex (fx : Fin32 x) (fy : Fin32 y) (hg : OnGrid (val x + val y))
    (h : |val x + val y| ≤ 2 ^ 64) : Fin32 (x + y) ∧ val (x + y) = val x + val y :=
  have f := add_fin fx fy (big32 h); ⟨f, by rw [add_val f]; exact roundAt_of_onGrid hg⟩

/-- A binary32 value from `2^-100` up as `2^e·(1 + f)`, and its word. -/
theorem word_split {x : Binary32} (hx : Fin32 x) (h0 : (2 : ℝ) ^ (-100 : ℤ) ≤ val x) :
    ∃ (e : ℕ) (m : ℕ), ExecFloat.Binary.toNatBits x = e * 2 ^ 23 + m ∧ m < 2 ^ 23 ∧ 1 ≤ e ∧ e < 255 ∧
      val x = 2 ^ ((e : ℤ) - 127) * (1 + (m : ℝ) / 2 ^ 23) := by
  have hp : 0 < val x := (two_zpow_pos _).trans_le h0
  have w1 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (Mathri.F32.val_word_sign x hx).2.1 (by omega)
    linarith only [this, hp]
  have hf := (fin_iff_word x).1 hx
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt w1
  have hn : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have h1 := abs_val_lt_of_word32 (x := x) (by omega)
    rw [abs_of_pos hp] at h1
    have h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h0]
  have hv := abs_val_word hx (by omega)
  rw [abs_of_pos hp, hm] at hv
  refine ⟨ExecFloat.Binary.toNatBits x / 2 ^ 23, ExecFloat.Binary.toNatBits x % 2 ^ 23, by omega,
    by omega, by omega, by omega, ?_⟩
  rw [hv]
  unfold wordAbs32
  rw [show (((ExecFloat.Binary.toNatBits x / 2 ^ 23 : ℕ) : ℤ) - 150) =
    ((ExecFloat.Binary.toNatBits x / 2 ^ 23 : ℕ) : ℤ) - 127 + -23 by ring, zpow_add₀ (by norm_num)]
  push_cast
  rw [show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]
  ring

end Mathri.Asinh.F32
