/-
**The cold path of `cbrtf_cr` rounds `∛x`** in every mode (`hard_round`): `int_rel` gives the side
of `b` on which `∛x` lies, `cbHard_eq` the word the program rounds, and the cell around it (or `b`
itself, when `x = ±b³`) decides the rounding.
-/
module

public import Mathri.Cbrt.F32.CR.Hard

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- A magnitude word up to the exponent field 1100 is below the largest binary32. -/
private theorem wordAbs_le_maxR {v : ℕ} (hv : v / 2 ^ 52 ≤ 1100) : wordAbs v ≤ Mathri.F32.maxR := by
  refine (wordAbs_bounds v).2.le.trans ?_
  rw [Mathri.F32.maxR, Mathri.F32.posMax_eq]
  calc (2 : ℝ) ^ (((v / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (78 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num

/-- The signed word `z + sgn`: its value and sign. -/
private theorem zval {zN sgn : ℕ} (hz : zN < 2 ^ 63) (hz1 : 1 ≤ zN / 2 ^ 52) (hz2 : zN / 2 ^ 52 ≤ 1100)
    (hs : sgn = 0 ∨ sgn = 2 ^ 63) {T : ℝ} (hT : 0 < T ↔ sgn = 0) (hT0 : T ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64)| = wordAbs zN ∧
      (val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64) < 0 ↔ T < 0) ∧
      val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64) ≠ 0 ∧
      |val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64)| ≤ Mathri.F32.maxR ∧
      val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64) =
        (if 0 < T then 1 else -1) * wordAbs zN := by
  obtain ⟨f, v⟩ := ofWord_val hz hz1 (by omega) hs
  have hW := wordAbs_pos zN
  have hv' : val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64) =
      (if 0 < T then 1 else -1) * wordAbs zN := by
    rw [v]; by_cases h : sgn = 0
    · rw [ite_eq_left h, ite_eq_left (hT.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hT.1 h'))]
  have habs : |val (ExecFloat.Binary.ofNatBits (zN + sgn) : Binary64)| = wordAbs zN := by
    rw [hv', abs_mul, abs_of_pos hW]; split_ifs <;> simp
  refine ⟨f, habs, ?_, ?_, habs ▸ wordAbs_le_maxR hz2, hv'⟩
  · rw [hv']
    by_cases h : 0 < T
    · rw [ite_eq_left h, one_mul]; constructor <;> intro hc <;> linarith
    · rw [ite_eq_right h, neg_one_mul, neg_lt_zero]
      exact ⟨fun _ => lt_of_le_of_ne (not_lt.1 h) hT0, fun _ => hW⟩
  · intro h; rw [h, abs_zero] at habs; exact absurd habs hW.ne

/-- `2^24 ≤ B` and `X·2^s = B³` with `X < 2^24`: `B` is even (`B³ ≥ 2^72 > X` needs `s ≥ 1`). -/
private theorem even_of_cube {X s B : ℕ} (hX : X < 2 ^ 24) (hB : 2 ^ 24 ≤ B)
    (e : X * 2 ^ s = B * B * B) : 2 ∣ B := by
  by_contra h
  have hb3 : ¬ 2 ∣ B * B * B := fun h2 => by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h3 | h3
    · rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h3 with h4 | h4 <;> exact h h4
    · exact h h3
  rcases Nat.eq_zero_or_pos s with hs | hs
  · have : 2 ^ 24 * 2 ^ 24 * 2 ^ 24 ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul hB hB) hB
    rw [hs, pow_zero, mul_one] at e
    norm_num at this
    omega
  · exact hb3 (by rw [← e]; exact Dvd.dvd.mul_left (dvd_pow_self 2 hs.ne') _)

/-- **The cold path**: the binary64 `z` that `cbHard` rounds is strictly inside the cell of `∛x`,
or is `∛x`, a binary32 value. -/
theorem hard_cellE (m : Mode) {δ : ℝ} {W : ℕ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 38)
    (hW : δ * (2 ^ 53 + 2 ^ 40) ≤ W) (hW2 : W ≤ 2 ^ 15) {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0)
    {y : Binary64} (fy : Fin64 y) (hT1 : (2 : ℝ) ^ (-50 : ℤ) ≤ |cbrt (Mathri.F32.val x)|)
    (hT2 : |cbrt (Mathri.F32.val x)| ≤ 2 ^ 43)
    (h : |val y - cbrt (Mathri.F32.val x)| ≤ δ * |cbrt (Mathri.F32.val x)|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 < W ∨
      2 ^ 28 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 + W) :
    CellOf (cbrt (Mathri.F32.val x)) (cbHardZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) ∨
    ExactAt (cbrt (Mathri.F32.val x)) (cbHardZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) := by
  set T := cbrt (Mathri.F32.val x)
  obtain ⟨hw, hE1, hE2, h29, hv⟩ := dec m hx h0
  set wdn := ExecFloat.Binary.toNatBits (extM m x)
  obtain ⟨hcb1, hcb2, hn⟩ := near_bE fy hδ0 hδ hW2 (wide_bounds hT1 hT2).1 (wide_bounds hT1 hT2).2 h hL
  set cb := (ExecFloat.Binary.toNatBits y % 2 ^ 63 + 2 ^ 27) / 2 ^ 28
  have hK : W + δ * (2 ^ 53 + 2 ^ 40) ≤ 2 ^ 16 := by
    have : (W : ℝ) ≤ ((2 ^ 15 : ℕ) : ℝ) := by exact_mod_cast hW2
    push_cast at this; linarith only [this, hW]
  have hW0 := wordAbs_pos (wdn % 2 ^ 63)
  have hTm3 : |T| ^ 3 = wordAbs (wdn % 2 ^ 63) := by
    rw [← abs_pow, cbrt_pow3, hv, abs_mul, abs_of_pos hW0]; split_ifs <;> simp
  obtain ⟨s, hs, hs64, hδ1, hδ2, heq, hlt⟩ := int_rel hK h29 hTm3 (abs_nonneg T) hn
  rw [cbHardZ_eq (toNatBits_lt64 y) hw rfl rfl rfl hs hs64 (by omega) hcb2 hδ1 hδ2]
  -- the sign
  have hT : 0 < T ↔ (if wdn < 2 ^ 63 then 0 else 2 ^ 63) = 0 := by
    by_cases hc : wdn < 2 ^ 63
    · rw [ite_eq_left hc]
      exact ⟨fun _ => rfl, fun _ => cbrt_pos (by rw [hv, ite_eq_left hc, one_mul]; exact hW0)⟩
    · rw [ite_eq_right hc]
      have : T < 0 :=
        cbrt_neg_of_neg (by rw [hv, ite_eq_right hc, neg_one_mul]; linarith only [hW0])
      exact ⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (by norm_num)⟩
  have hsg : (if wdn < 2 ^ 63 then 0 else 2 ^ 63) = 0 ∨ (if wdn < 2 ^ 63 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  have hT0 : T ≠ 0 := fun h0' => by
    rw [h0', abs_zero] at hT1; exact absurd hT1 (not_le.2 (two_zpow_pos _))
  set sg := if wdn < 2 ^ 63 then 0 else 2 ^ 63
  have hV0 : 0 < ulpW (cb * 2 ^ 28) := ulpW_pos _
  obtain ⟨n1, n2⟩ := abs_le.1 (hn.trans (mul_le_mul_of_nonneg_right hK hV0.le))
  by_cases e0 : (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * 2 ^ s =
      (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24)
  · -- `|x| = b³`: `z = ±b` is `∛x`
    rw [ite_eq_left e0]
    have hTb := heq.1 e0
    obtain ⟨fz, -, -, -, hmax, hz⟩ := zval (zN := cb * 2 ^ 28) (by omega) (by omega) (by omega) hsg hT hT0
    have hzT : val (ExecFloat.Binary.ofNatBits (cb * 2 ^ 28 + sg) : Binary64) = T := by
      rw [hz]
      by_cases hp : 0 < T
      · rw [ite_eq_left hp, one_mul, ← hTb, abs_of_pos hp]
      · rw [ite_eq_right hp, ← hTb, abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) hT0)]; ring
    refine Or.inr ⟨fz, hzT, hT0, by rw [← hzT]; exact hmax, ?_⟩
    have hX24 : (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 < 2 ^ 24 := by omega
    exact onGrid_of_even hcb1 (even_of_cube hX24 (by omega) e0) hTb
  · rw [ite_eq_right e0]
    by_cases e1 : (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) <
        (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * 2 ^ s
    · -- `b < |T|`: the cell above `b`
      rw [ite_eq_left e1]
      have hbT := hlt.1 e1
      obtain ⟨fz, hza, hzs, hz0, hmax, -⟩ :=
        zval (zN := cb * 2 ^ 28 + 1) (by omega) (by omega) (by omega) hsg hT hT0
      have hlow : Mathri.F32.g25 (cb - 896 * 2 ^ 24) = wordAbs (cb * 2 ^ 28) := g25_word (by omega)
      have hup : Mathri.F32.g25 (cb - 896 * 2 ^ 24 + 1) =
          wordAbs (cb * 2 ^ 28) + 2 ^ 28 * ulpW (cb * 2 ^ 28) := by
        rw [show cb - 896 * 2 ^ 24 + 1 = (cb + 1) - 896 * 2 ^ 24 by omega, g25_word (by omega),
          wordAbs_next]
      refine Or.inl ⟨fz, hz0, hzs, hmax, cb - 896 * 2 ^ 24, ?_, ?_, ?_, ?_⟩
      · rw [hlow, hza]; exact wordAbs_lt (by omega) (by omega)
      · rw [hup, hza, ← wordAbs_next]; exact wordAbs_lt (by omega) (by omega)
      · rw [hlow]; exact hbT
      · rw [hup]; nlinarith only [n2, hV0]
    · -- `|T| < b`: the cell below `b`
      rw [ite_eq_right e1]
      have hTb : |T| < wordAbs (cb * 2 ^ 28) := by
        rcases lt_or_gt_of_ne (fun h => e0 (heq.2 h)) with h | h
        · exact h
        · exact absurd (hlt.2 h) e1
      obtain ⟨fz, hza, hzs, hz0, hmax, -⟩ :=
        zval (zN := cb * 2 ^ 28 - 1) (by omega) (by omega) (by omega) hsg hT hT0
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
      refine Or.inl ⟨fz, hz0, hzs, hmax, cb - 1 - 896 * 2 ^ 24, ?_, ?_, ?_, ?_⟩
      · rw [hlow, hza]; exact wordAbs_lt (by omega) (by omega)
      · rw [hup, hza]; exact wordAbs_lt (by omega) (by omega)
      · rw [hlow]; nlinarith only [n1, hV0, hprev, hhalf]
      · rw [hup]; exact hTb

/-- The same within `2^-49·|∛x|` and 32 words. -/
theorem hard_cell (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0)
    {y : Binary64} (fy : Fin64 y) (hT1 : (2 : ℝ) ^ (-50 : ℤ) ≤ |cbrt (Mathri.F32.val x)|)
    (hT2 : |cbrt (Mathri.F32.val x)| ≤ 2 ^ 43)
    (h : |val y - cbrt (Mathri.F32.val x)| ≤ 1 / 2 ^ 49 * |cbrt (Mathri.F32.val x)|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨
      2 ^ 28 - 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28) :
    CellOf (cbrt (Mathri.F32.val x)) (cbHardZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) ∨
    ExactAt (cbrt (Mathri.F32.val x)) (cbHardZ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) :=
  hard_cellE m (W := 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx h0 fy hT1 hT2 h
    (hL.imp (by omega) (by omega))

/-- **The cold path.** -/
theorem hard_round (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0)
    {y : Binary64} (fy : Fin64 y) (hT1 : (2 : ℝ) ^ (-50 : ℤ) ≤ |cbrt (Mathri.F32.val x)|)
    (hT2 : |cbrt (Mathri.F32.val x)| ≤ 2 ^ 43)
    (h : |val y - cbrt (Mathri.F32.val x)| ≤ 1 / 2 ^ 49 * |cbrt (Mathri.F32.val x)|)
    (hL : ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨
      2 ^ 28 - 32 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28) :
    Mathri.F32.IsRound m (cbrt (Mathri.F32.val x))
      (cbHard m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))) := by
  unfold cbHard
  rcases hard_cell m hx h0 fy hT1 hT2 h hL with c | e
  · exact c.isRound m
  · exact e.isRound m

end Mathri.Cbrt.F32
