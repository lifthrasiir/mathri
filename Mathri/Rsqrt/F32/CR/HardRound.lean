/-
**The cold path of `rsqrtf_cr` rounds `1/√x`** in every mode (`hard_round`): `int_rel` gives the
side of `b` on which `1/√x` lies, `rsHard_eq` the word the program rounds, and the cell around it
(or `b` itself, when `x = b⁻²`) decides the rounding.
-/
module

public import Mathri.Rsqrt.F32.CR.Hard
public import Mathri.Rsqrt.Spec
public import Mathri.Cbrt.F32.CR.Hard
public import Mathri.Cbrt.F32.CellOf
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Cbrt.F32
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- A positive word up to the exponent field 1126: finite, its value, within the binary32 range. -/
private theorem zval {zN : ℕ} (hz : zN < 2 ^ 63) (hz1 : 1 ≤ zN / 2 ^ 52) (hz2 : zN / 2 ^ 52 ≤ 1126) :
    Fin64 (ExecFloat.Binary.ofNatBits zN : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits zN : Binary64) = wordAbs zN ∧
      wordAbs zN ≤ Mathri.F32.maxR := by
  obtain ⟨f, v⟩ := Mathri.Cbrt.ofWord_val (s := 0) hz hz1 (by omega) (.inl rfl)
  rw [add_zero] at f v
  refine ⟨f, by rw [v, ite_eq_left rfl, one_mul], ?_⟩
  refine (wordAbs_bounds zN).2.le.trans ?_
  rw [Mathri.F32.maxR, Mathri.F32.posMax_eq]
  calc (2 : ℝ) ^ (((zN / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (104 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num

/-- `2^64 ∣ X·B·B` with `0 < X < 2^24`: `B` is even. -/
private theorem even_of_sq {X B P : ℕ} (hX0 : 0 < X) (hX : X < 2 ^ 24) (hP : P % 2 ^ 64 = 0)
    (e : X * B * B = P) : 2 ∣ B := by
  by_contra h
  have hc : Nat.Coprime (2 ^ 64) (B * B) :=
    Nat.Coprime.pow_left 64 ((Nat.coprime_mul_iff_right.2 ⟨Nat.prime_two.coprime_iff_not_dvd.2 h,
      Nat.prime_two.coprime_iff_not_dvd.2 h⟩))
  have hd : 2 ^ 64 ∣ X * (B * B) := by rw [← mul_assoc, e]; exact Nat.dvd_of_mod_eq_zero hP
  have := Nat.le_of_dvd hX0 (hc.dvd_of_dvd_mul_right hd)
  have h2 : (2 : ℕ) ^ 24 < 2 ^ 64 := by norm_num
  omega

/-- **The cold path**: the binary64 `z` that `rsHard` rounds is strictly inside the cell of
`1/√x`, or is `1/√x`, a binary32 value. -/
theorem hard_cell (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (hpos : 0 < Mathri.F32.val x)
    {y : Binary64} (fy : Fin64 y) (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |rsqrtR (Mathri.F32.val x)|)
    (hT2 : |rsqrtR (Mathri.F32.val x)| ≤ 2 ^ 100)
    (h : |val y - rsqrtR (Mathri.F32.val x)| ≤ 1 / 2 ^ 49 * |rsqrtR (Mathri.F32.val x)|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨
      2 ^ 28 - 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28) :
    CellOf (rsqrtR (Mathri.F32.val x)) (rsHardZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) ∨
    ExactAt (rsqrtR (Mathri.F32.val x)) (rsHardZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) := by
  have hT0 : 0 < rsqrtR (Mathri.F32.val x) := inv_pos.2 (Real.sqrt_pos.2 hpos)
  set T := rsqrtR (Mathri.F32.val x)
  obtain ⟨hw, -, -, h29, hv⟩ := dec m hx hpos.ne'
  set wdn := ExecFloat.Binary.toNatBits (extM m x)
  have hW0 := wordAbs_pos (wdn % 2 ^ 63)
  have hw63 : wdn < 2 ^ 63 := by
    by_contra hc
    rw [ite_eq_right hc] at hv
    linarith only [hv, hpos, hW0]
  rw [ite_eq_left hw63, one_mul, Nat.mod_eq_of_lt hw63] at hv
  obtain ⟨-, -, hEy, -, -, -, hyp, -, -⟩ := yword fy hT1 hT2 h
  have hy63 : ExecFloat.Binary.toNatBits y < 2 ^ 63 := hyp.2 hT0
  obtain ⟨hcb1, hcb2, hn⟩ := near_b fy hT1 hT2 h hL
  rw [Nat.mod_eq_of_lt hy63] at hcb1 hcb2 hn hEy
  set wyn := ExecFloat.Binary.toNatBits y
  set cb := (wyn + 2 ^ 27) / 2 ^ 28
  rw [abs_of_pos hT0] at hn
  have hx2 : T ^ 2 * wordAbs wdn = 1 := by
    rw [← hv]
    show (Real.sqrt _)⁻¹ ^ 2 * _ = 1
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨P, hP, hδ1, hδ2, heq, hlt⟩ := int_rel h29 hx2 hT0 hn
  rw [rsHardZ_eq hy63 hw rfl rfl rfl (by omega) hP hδ1 hδ2]
  have hcbE : cb / 2 ^ 24 ≤ 1125 := by omega
  have hV0 : 0 < ulpW (cb * 2 ^ 28) := ulpW_pos _
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  have hTa : |T| = T := abs_of_pos hT0
  by_cases e0 : (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) = P
  · -- `x = b⁻²`: `z = b` is `1/√x`
    rw [ite_eq_left e0]
    have hTb := heq.1 e0
    obtain ⟨fz, hz, hmax⟩ := zval (zN := cb * 2 ^ 28) (by omega) (by omega) (by omega)
    have hzT : val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28) : Binary64) = T := by rw [hz, hTb]
    have hX24 : (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 < 2 ^ 24 := by omega
    refine Or.inr ⟨fz, hzT, hT0.ne', by rw [hTa, ← hzT, hz]; exact hmax, ?_⟩
    exact Mathri.Cbrt.F32.onGrid_of_even hcb1
      (even_of_sq (by omega) hX24 hP e0) (by rw [hTa]; exact hTb)
  · rw [ite_eq_right e0]
    by_cases e1 : P < (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24)
    · -- `T < b`: the cell below `b`
      rw [ite_eq_left e1]
      have hTb := hlt.1 e1
      obtain ⟨fz, hz, hmax⟩ := zval (zN := cb * 2 ^ 28 - 1) (by omega) (by omega) (by omega)
      have hz0 : 0 < val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 - 1) : Binary64) := by
        rw [hz]; exact wordAbs_pos _
      have hza : |val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 - 1) : Binary64)| = wordAbs (cb * 2 ^ 28 - 1) := by
        rw [abs_of_pos hz0, hz]
      have hzs : val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 - 1) : Binary64) < 0 ↔ T < 0 :=
        ⟨fun h => absurd h (not_lt.2 hz0.le), fun h => absurd h (not_lt.2 hT0.le)⟩
      have hlow : Mathri.F32.g25 (cb - 1 - 896 * 2 ^ 24) = wordAbs ((cb - 1) * 2 ^ 28) :=
        g25_word (by omega)
      have hup : Mathri.F32.g25 (cb - 1 - 896 * 2 ^ 24 + 1) = wordAbs (cb * 2 ^ 28) := by
        rw [show cb - 1 - 896 * 2 ^ 24 + 1 = cb - 896 * 2 ^ 24 by omega]; exact g25_word (by omega)
      have hprev : wordAbs ((cb - 1) * 2 ^ 28) + 2 ^ 28 * ulpW ((cb - 1) * 2 ^ 28) =
          wordAbs (cb * 2 ^ 28) := by
        have := wordAbs_next (cb - 1)
        rw [show cb - 1 + 1 = cb by omega] at this
        rw [← this]
      have hhalf : ulpW (cb * 2 ^ 28) ≤ 2 * ulpW ((cb - 1) * 2 ^ 28) := ulpW_half (by omega)
      refine Or.inl ⟨fz, hz0.ne', hzs, by rw [hza]; exact hmax, cb - 1 - 896 * 2 ^ 24,
        ?_, ?_, ?_, ?_⟩
      · rw [hlow, hza]; exact wordAbs_lt (by omega) (by omega)
      · rw [hup, hza]; exact wordAbs_lt (by omega) (by omega)
      · rw [hlow, hTa]; nlinarith only [n1, hV0, hprev, hhalf]
      · rw [hup, hTa]; exact hTb
    · -- `b < T`: the cell above `b`
      rw [ite_eq_right e1]
      have hbT : wordAbs (cb * 2 ^ 28) < T := by
        rcases lt_or_gt_of_ne (fun h => e0 (heq.2 h)) with h | h
        · exact absurd (hlt.2 h) e1
        · exact h
      obtain ⟨fz, hz, hmax⟩ := zval (zN := cb * 2 ^ 28 + 1) (by omega) (by omega) (by omega)
      have hz0 : 0 < val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 + 1) : Binary64) := by
        rw [hz]; exact wordAbs_pos _
      have hza : |val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 + 1) : Binary64)| = wordAbs (cb * 2 ^ 28 + 1) := by
        rw [abs_of_pos hz0, hz]
      have hzs : val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 + 1) : Binary64) < 0 ↔ T < 0 :=
        ⟨fun h => absurd h (not_lt.2 hz0.le), fun h => absurd h (not_lt.2 hT0.le)⟩
      have hlow : Mathri.F32.g25 (cb - 896 * 2 ^ 24) = wordAbs (cb * 2 ^ 28) := g25_word (by omega)
      have hup : Mathri.F32.g25 (cb - 896 * 2 ^ 24 + 1) =
          wordAbs (cb * 2 ^ 28) + 2 ^ 28 * ulpW (cb * 2 ^ 28) := by
        rw [show cb - 896 * 2 ^ 24 + 1 = (cb + 1) - 896 * 2 ^ 24 by omega, g25_word (by omega),
          wordAbs_next]
      refine Or.inl ⟨fz, hz0.ne', hzs, by rw [hza]; exact hmax, cb - 896 * 2 ^ 24,
        ?_, ?_, ?_, ?_⟩
      · rw [hlow, hza]; exact wordAbs_lt (by omega) (by omega)
      · rw [hup, hza, ← wordAbs_next]; exact wordAbs_lt (by omega) (by omega)
      · rw [hlow, hTa]; exact hbT
      · rw [hup, hTa]; nlinarith only [n2, hV0]

/-- **The cold path.** -/
theorem hard_round (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (hpos : 0 < Mathri.F32.val x)
    {y : Binary64} (fy : Fin64 y) (hT1 : (2 : ℝ) ^ (-100 : ℤ) ≤ |rsqrtR (Mathri.F32.val x)|)
    (hT2 : |rsqrtR (Mathri.F32.val x)| ≤ 2 ^ 100)
    (h : |val y - rsqrtR (Mathri.F32.val x)| ≤ 1 / 2 ^ 49 * |rsqrtR (Mathri.F32.val x)|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨
      2 ^ 28 - 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28) :
    Mathri.F32.IsRound m (rsqrtR (Mathri.F32.val x))
      (rsHard m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) := by
  unfold rsHard
  rcases hard_cell m hx hpos fy hT1 hT2 h hL with c | e
  · exact c.isRound m
  · exact e.isRound m

end Mathri.Rsqrt.F32
