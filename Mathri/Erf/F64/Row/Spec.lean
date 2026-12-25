/-
The rows of the binary64 `erf` with FMA (docs/erf.md): what the checks of a table give
(`ErfRowOK`), and the range of the inputs.
-/
module

public import Mathri.Erf.F64.Row.Fn
public import Mathri.Erf.F64.Row.Zero
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erf_neg)

set_option exponentiation.threshold 2000

/-- The checks of the rows. -/
structure ErfRowOK (T : List (BitVec 64)) : Prop where
  cells : ∀ j : ℕ, 1 ≤ j → j < 96 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    rowOK 0 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP F = true
  zero : ∃ F N n m e₁, zeroOK (rowW T (BitVec.ofNat 32 0 <<< 4) (BitVec.ofNat 32 0 <<< 4))
      (rwAt T (BitVec.ofNat 32 0 <<< 4) 12) F N n m e₁ = true

/-- `|x|` from its word, in a range of words between normal numbers. -/
theorem row_range {x : Binary64} {lo hi : ℕ} (h0 : 2 ^ 52 ≤ lo) (h1 : lo < hi) (h2 : hi < 0x7ff0000000000000)
    (h : (absW x - BitVec.ofNat 64 lo).toNat < hi - lo) :
    Fin64 x ∧ Fin64 (f64w (absW x).toNat) ∧ val (f64w (absW x).toNat) = |val x| ∧
      wordAbs lo ≤ |val x| ∧ |val x| < wordAbs hi := by
  have hw := sp64_absW x
  have h3 := ExecFloat.Binary.toNatBits x |>.mod_lt (show 0 < 2 ^ 63 by norm_num)
  have hr : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi := by
    rw [BitVec.toNat_sub, hw, BitVec.toNat_ofNat] at h; omega
  have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := sp64_abs hx (by omega)
  exact ⟨hx, a1, a3.trans a4.symm, word_ge hx h0 (not_lt.2 hr.1), (word_cmp hx (by omega)).1 hr.2⟩

/-- A binary64 of magnitude at least `2^-60` is a multiple of `2^-112`; so is the reduced argument. -/
theorem row_grid {a : ℝ} (ha : OnGrid a) (h0 : 1 / 2 ^ 60 ≤ |a|) (j : ℕ) :
    ∃ k : ℤ, (a - j / 16) * 2 ^ 112 = k := by
  obtain ⟨n, hn⟩ := exists_int_of_le ha (-60) (by
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact h0)
  refine ⟨n - j * 2 ^ 108, ?_⟩
  rw [hn, show (2 : ℝ) ^ (-60 - 52 : ℤ) = 1 / 2 ^ 112 by norm_num]
  push_cast; ring

/-- **The kernel's value** of `erf |x|` on the range of the rows. -/
theorem erfRow_val (f : Bool) {T : List (BitVec 64)} (h : ErfRowOK T) {x : Binary64}
    (hr : (absW x - BitVec.ofNat 64 erLo).toNat < erN) :
    Fin64 x ∧ val x ≠ 0 ∧ RowVal (erfRowK f T (f64w (absW x).toNat))
      (rwAt T (rwJ (f64w (absW x).toNat) <<< 4) 12) (erf |val x|) := by
  obtain ⟨hx, fa, va, a0, a1⟩ := row_range (lo := erLo) (hi := 0x4017e00000000000)
    (by unfold erLo; norm_num) (by unfold erLo; norm_num) (by norm_num) hr
  have e0 : wordAbs erLo = 1 / 2 ^ 30 := by unfold wordAbs erLo; norm_num
  have e1 : wordAbs 0x4017e00000000000 = 191 / 32 := by unfold wordAbs; norm_num
  rw [e0] at a0
  rw [e1] at a1
  generalize f64w (absW x).toNat = a at *
  have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at a0; norm_num at a0
  refine ⟨hx, hx0, ?_⟩
  rw [← va] at a0 a1 ⊢
  have a0' : 0 ≤ val a := le_trans (by positivity) a0
  obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa a0' (by linarith only [a1])
  have hg : ∃ k : ℤ, val (rwZ a) * 2 ^ 112 = k := by
    rw [vz]
    refine row_grid (onGrid_val fa) ?_ j
    rw [abs_of_nonneg a0']
    exact le_trans (by norm_num) a0
  unfold erfRowK
  rw [hJ]
  have hj96 : j < 96 := by
    have h1 := (abs_le.1 hd).1
    have : (j : ℝ) < 96 := by linarith only [h1, a1]
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · obtain ⟨F, N, n, m, e₁, h0⟩ := h.zero
    have ez : val (rwZ a) = val a := by rw [vz]; simp
    have := zeroOK_val f h0 fz (by rw [ez, abs_of_nonneg a0']; exact a0) (by rw [vz]; exact hd) hg
    rwa [ez] at this
  · obtain ⟨C, F, hp, hk⟩ := h.cells j hj1 hj96
    refine rowOK_val f hp hk (Or.inl rfl) fz (by rw [vz]; exact hd) hg fz (by push_cast; ring)
      (f := erf (val a)) (by rw [vz]; push_cast; rw [zero_add, one_mul]; congr 1; ring) ?_
    have h1 := FloatLib.Numerics.erf_lt_one (val a)
    have h2 := FloatLib.Numerics.erf_lt_one (-val a)
    rw [erf_neg] at h2
    rw [abs_le]; constructor <;> linarith only [h1, h2]

end Mathri.Erf
