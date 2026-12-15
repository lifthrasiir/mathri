/-
The shell of `powrf` (`Mathri.Pow.powrfG`) keeps its promises around any core: the special values
of Annex F (`powrfG_ends`), and on finite `x > 0` and finite `y`, `1` at `y = ±0` and `x = 1`, else
the core's word (`powrfG_dom`).
-/
module

public import Mathri.Pow.F32.Shell
public import Mathri.F32.Class

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat wordOf word_not_nan word_inf word_fin word_zero word_nonzero
  fin_of_magword inf_of_magword zero_of_magword nan_not_fin)

set_option exponentiation.threshold 2000

section
variable (mag : BitVec 32 → Binary64 → BitVec 32)

/-- `powrfG` with every test on numbers. -/
def powrfN (x y : Binary32) : Binary32 :=
  let B := ExecFloat.Binary.toNatBits x
  let C := ExecFloat.Binary.toNatBits y
  if decide (0x7f800000 < B % 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if decide (0x7f800000 < C % 2 ^ 31) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if decide (0x80000000 < B) then ExecFloat.Binary.ofNatBits 0x7fc00000
  else
    let yneg := decide (2147483647 < C)
    let yz := decide (C % 2 ^ 31 < 1)
    if decide (B % 2 ^ 31 < 1) then
      (if yz then ExecFloat.Binary.ofNatBits 0x7fc00000
        else if yneg then ExecFloat.Binary.ofNatBits 0x7f800000 else ExecFloat.Binary.ofNatBits 0)
    else if decide (B % 2 ^ 31 = 0x7f800000) then
      (if yz then ExecFloat.Binary.ofNatBits 0x7fc00000
        else if yneg then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits 0x7f800000)
    else if yz then ExecFloat.Binary.ofNatBits 0x3f800000
    else if decide (C % 2 ^ 31 < 0x7f800000) then
      (if decide (B % 2 ^ 31 = 0x3f800000) then ExecFloat.Binary.ofNatBits 0x3f800000
        else ofW32 (mag (wordOf x &&& 0x7fffffff#32) (extF y)))
    else if decide (B % 2 ^ 31 = 0x3f800000) then ExecFloat.Binary.ofNatBits 0x7fc00000
    else if decide (decide (B % 2 ^ 31 < 0x3f800000) = yneg) then ExecFloat.Binary.ofNatBits 0x7f800000
    else ExecFloat.Binary.ofNatBits 0

private theorem powrfG_eq (x y : Binary32) : powrfG mag x y = powrfN mag x y := by
  have hB : ExecFloat.Binary.toNatBits x % 4294967296 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (F32.bits32_lt x)
  have hC : ExecFloat.Binary.toNatBits y % 4294967296 = ExecFloat.Binary.toNatBits y :=
    Nat.mod_eq_of_lt (F32.bits32_lt y)
  unfold powrfG powrfN
  simp only [ax_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv32_eq_dec _ _ (by norm_num : 0x3f800000 < 2 ^ 32), bv32_eq_dec _ _ (by norm_num : 0x7f800000 < 2 ^ 32),
    bit_eq_dec, hB, hC]
  simp only [ofW32_ofNat _ (by norm_num : 0x3f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0x7fc00000 < 2 ^ 32),
    ofW32_ofNat _ (by norm_num : 0x7f800000 < 2 ^ 32), ofW32_ofNat _ (by norm_num : 0 < 2 ^ 32)]

/-! ## The special values -/

private theorem nan_word {x : Binary32} (hn : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  by_contra hc
  rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
  · exact nan_not_fin hn (fin_of_magword h)
  · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn

private theorem nan_c : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7fc00000 : Binary32) = true := by
  decide

/-- Every result of `powrfN` past the NaN tests on a word without NaN is that of the rest. -/
private theorem powrfN_num {x y : Binary32} (hx : ExecFloat.Binary.isNaN x = false)
    (hy : ExecFloat.Binary.isNaN y = false) (hs : ¬ 0x80000000 < ExecFloat.Binary.toNatBits x) :
    powrfN mag x y =
      if decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1) then
        (if decide (ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1) then ExecFloat.Binary.ofNatBits 0x7fc00000
          else if decide (2147483647 < ExecFloat.Binary.toNatBits y) then ExecFloat.Binary.ofNatBits 0x7f800000
          else ExecFloat.Binary.ofNatBits 0)
      else if decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000) then
        (if decide (ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1) then ExecFloat.Binary.ofNatBits 0x7fc00000
          else if decide (2147483647 < ExecFloat.Binary.toNatBits y) then ExecFloat.Binary.ofNatBits 0
          else ExecFloat.Binary.ofNatBits 0x7f800000)
      else if decide (ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1) then ExecFloat.Binary.ofNatBits 0x3f800000
      else if decide (ExecFloat.Binary.toNatBits y % 2 ^ 31 < 0x7f800000) then
        (if decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) then ExecFloat.Binary.ofNatBits 0x3f800000
          else ofW32 (mag (wordOf x &&& 0x7fffffff#32) (extF y)))
      else if decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) then
        ExecFloat.Binary.ofNatBits 0x7fc00000
      else if decide (decide (ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) =
          decide (2147483647 < ExecFloat.Binary.toNatBits y)) then ExecFloat.Binary.ofNatBits 0x7f800000
      else ExecFloat.Binary.ofNatBits 0 := by
  have h1 := word_not_nan hx
  have h2 := word_not_nan hy
  simp only [powrfN, show ¬ 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega,
    show ¬ 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 by omega, hs, decide_false,
    Bool.false_eq_true, ite_false]

open Classical in
/-- **The special values of `powrf`**, around any core. -/
theorem powrfG_ends : PowrEnds32 (powrfG mag) := by
  unfold PowrEnds32 PowrEnds
  simp only [powrfG_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases h with h | h
    · simp only [powrfN, nan_word h, decide_true, ite_true]; exact nan_c
    · simp only [powrfN, nan_word h, decide_true, ite_true]; split_ifs <;> exact nan_c
  · intro x y hyn h
    have hY := word_not_nan hyn
    have hs : 0x80000000 < ExecFloat.Binary.toNatBits x := by
      rcases h with ⟨hf, hv⟩ | ⟨⟨hf, hn⟩, hneg⟩
      · have := neg_word hf hv
        have := word_nonzero hf hv.ne
        omega
      · have := word_inf hf hn
        unfold PNeg pw32 at hneg
        simp only [] at hneg
        omega
    simp only [powrfN, hs, show ¬ 0x7f800000 < ExecFloat.Binary.toNatBits y % 2 ^ 31 by omega,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    split_ifs <;> exact nan_c
  · rintro x y hx ⟨hyf, hy0⟩
    have hY := word_zero hyf hy0
    have hyn := Mathri.F32.not_nan_of_fin hyf
    rcases hx with ⟨hxf, hx0⟩ | ⟨⟨hxf, hxn⟩, hneg⟩
    · have hX := word_zero hxf hx0
      have hB := F32.bits32_lt x
      have hs : ¬ 0x80000000 < ExecFloat.Binary.toNatBits x := by omega
      rw [powrfN_num mag (Mathri.F32.not_nan_of_fin hxf) hyn hs]
      simp only [hX, hY, show (0 : ℕ) < 1 by norm_num, decide_true, ite_true]
      exact nan_c
    · have hX := word_inf hxf hxn
      unfold PNeg pw32 at hneg
      simp only [] at hneg
      have hs : ¬ 0x80000000 < ExecFloat.Binary.toNatBits x := by omega
      rw [powrfN_num mag hxn hyn hs]
      simp only [hX, hY, show (0 : ℕ) < 1 by norm_num, decide_true, ite_true,
        show ¬ (0x7f800000 : ℕ) < 1 by norm_num, decide_false, Bool.false_eq_true, ite_false]
      exact nan_c
  · rintro x y hxf hx0 ⟨hyf, hy0⟩
    have hY := word_zero hyf hy0
    have hX1 := word_fin hxf
    have hX2 := word_nonzero hxf hx0.ne'
    have hs := pos_word hxf hx0
    rw [powrfN_num mag (Mathri.F32.not_nan_of_fin hxf) (Mathri.F32.not_nan_of_fin hyf) (by omega)]
    simp only [hY, show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 by omega, show (0 : ℕ) < 1 by norm_num,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    rfl
  · rintro x y ⟨hxf, hx0⟩ hyn hz
    have hX := word_zero hxf hx0
    have hz' := notZero_word hz
    have hB := F32.bits32_lt x
    rw [powrfN_num mag (Mathri.F32.not_nan_of_fin hxf) hyn (by omega)]
    simp only [hX, hz', show (0 : ℕ) < 1 by norm_num, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false]
    unfold PNeg pw32
    by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
    · simp [hy, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
    · simp [hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
  · rintro x y ⟨hxf, hxn⟩ hneg hyn hz
    have hX := word_inf hxf hxn
    have hz' := notZero_word hz
    unfold PNeg pw32 at hneg
    simp only [] at hneg
    rw [powrfN_num mag hxn hyn (by omega)]
    simp only [hX, hz', show ¬ (0x7f800000 : ℕ) < 1 by norm_num, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false]
    unfold PNeg pw32
    by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
    · simp [hy, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
    · simp [hy, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega]
  · rintro y ⟨hyf, hyn⟩
    have hY := word_inf hyf hyn
    have h1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 0x3f800000 := by
      decide
    rw [powrfN_num mag (by decide) hyn (by rw [h1]; norm_num)]
    simp only [h1, hY, show 1065353216 % 2 ^ 31 = 1065353216 by norm_num, show ¬ (1065353216 : ℕ) < 1 by norm_num, show ¬ (1065353216 : ℕ) = 2139095040 by norm_num, show ¬ (0x7f800000 : ℕ) < 1 by norm_num,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    exact nan_c
  · intro y hyf
    have h1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw32.one : Binary32) = 0x3f800000 := by
      decide
    have hY := word_fin hyf
    rw [powrfN_num mag (by decide) (Mathri.F32.not_nan_of_fin hyf) (by rw [h1]; norm_num)]
    simp only [h1, hY, show 1065353216 % 2 ^ 31 = 1065353216 by norm_num, show ¬ (1065353216 : ℕ) < 1 by norm_num, show ¬ (1065353216 : ℕ) = 2139095040 by norm_num, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false]
    split_ifs <;> rfl
  · rintro x y ⟨hyf, hyn⟩ hxf hx0 hx1
    have hY := word_inf hyf hyn
    have hX1 := word_fin hxf
    have hX2 := word_nonzero hxf hx0.ne'
    have hs := pos_word hxf hx0
    obtain ⟨hlo, heq, hhi⟩ := abs_one_word hxf
    rw [abs_of_pos hx0] at hlo heq hhi
    have hne : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x3f800000 := fun h => hx1 (heq h)
    rw [powrfN_num mag (Mathri.F32.not_nan_of_fin hxf) hyn (by omega)]
    simp only [hY, hne, show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 by omega,
      show ¬ (0x7f800000 : ℕ) < 1 by norm_num, Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ite_false]
    unfold PNeg pw32
    by_cases hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · have := hlo hl
      by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
      · simp [hy, this, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ExecFloat.Binary.toNatBits x % 2147483648 < 1065353216 by omega]
      · simp [hy, this, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ExecFloat.Binary.toNatBits x % 2147483648 < 1065353216 by omega]
    · have := hhi (by omega)
      have : ¬ F32.val x < 1 := by linarith
      by_cases hy : 2147483647 < ExecFloat.Binary.toNatBits y
      · simp [hy, this, show 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ¬ ExecFloat.Binary.toNatBits x % 2147483648 < 1065353216 by omega]
      · simp [hy, this, show ¬ 2147483648 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ¬ ExecFloat.Binary.toNatBits x % 2147483648 < 1065353216 by omega]

/-! ## The domain -/

/-- **The shell on finite `x > 0` and finite `y`, around two cores** (`powfG_dom2`). -/
theorem powrfG_dom2 (mag₁ mag₂ : BitVec 32 → Binary64 → BitVec 32) (Q : Binary32 → Binary32 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3f800000) (ExecFloat.Binary.ofNatBits 0x3f800000) 1)
    (hmag : ∀ ax (y : Binary32), F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) → F32.Fin32 y →
      F32.val y ≠ 0 → Q (ofW32 (mag₁ ax (extF y))) (ofW32 (mag₂ ax (extF y))) (F32.val (ofW32 ax) ^ F32.val y))
    {x y : Binary32} (hd : PowrDom32 x y) :
    Q (powrfG mag₁ x y) (powrfG mag₂ x y) (powR (F32.val x) (F32.val y)) := by
  obtain ⟨hxf, hyf, hx0⟩ := hd
  rw [powrfG_eq mag₁, powrfG_eq mag₂]
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0.ne'
  have hs := pos_word hxf hx0
  have hYf := word_fin hyf
  rw [powrfN_num mag₁ (Mathri.F32.not_nan_of_fin hxf) (Mathri.F32.not_nan_of_fin hyf) (by omega),
    powrfN_num mag₂ (Mathri.F32.not_nan_of_fin hxf) (Mathri.F32.not_nan_of_fin hyf) (by omega)]
  simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 1 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 by omega, hYf, decide_true, decide_false,
    Bool.false_eq_true, ite_true, ite_false]
  by_cases hy0 : F32.val y = 0
  · have := word_zero hyf hy0
    simp only [this, show (0 : ℕ) < 1 by norm_num, decide_true, ite_true]
    rw [hy0, powR, Real.rpow_zero]; exact hQ1
  have hY2 := word_nonzero hyf hy0
  simp only [show ¬ ExecFloat.Binary.toNatBits y % 2 ^ 31 < 1 by omega, decide_false,
    Bool.false_eq_true, ite_false]
  obtain ⟨-, heq, -⟩ := abs_one_word hxf
  rw [abs_of_pos hx0] at heq
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000
  · simp only [h1, decide_true, ite_true]
    rw [heq h1, powR, Real.one_rpow]; exact hQ1
  simp only [h1, decide_false, Bool.false_eq_true, ite_false]
  have hax := ofW32_ax x
  have haf : F32.Fin32 (ofW32 (wordOf x &&& 0x7fffffff#32)) := by rw [hax]; exact F32.abs_fin hxf
  have hav : F32.val (ofW32 (wordOf x &&& 0x7fffffff#32)) = F32.val x := by
    rw [hax, F32.val_abs hxf, abs_of_pos hx0]
  have := hmag _ y haf (by rw [hav]; exact hx0) hyf hy0
  rwa [hav] at this


/-- **The shell on finite `x > 0` and finite `y`**, for a property `Q` that holds of `1` and the
core's words. -/
theorem powrfG_dom (Q : Binary32 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3f800000) 1)
    (hmag : ∀ ax (y : Binary32), F32.Fin32 (ofW32 ax) → 0 < F32.val (ofW32 ax) → F32.Fin32 y →
      F32.val y ≠ 0 → Q (ofW32 (mag ax (extF y))) (F32.val (ofW32 ax) ^ F32.val y))
    {x y : Binary32} (hd : PowrDom32 x y) : Q (powrfG mag x y) (powR (F32.val x) (F32.val y)) :=
  powrfG_dom2 mag mag (fun z _ r => Q z r) hQ1 hmag hd
end

end Mathri.Pow
