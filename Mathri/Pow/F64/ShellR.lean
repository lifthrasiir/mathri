/-
The shell of `powr` (`Mathri.Pow.powrG`) keeps its promises around any core: the special values
of Annex F (`powrG_endsD`), and on finite `x > 0` and finite `y`, `1` at `y = ±0` and `x = 1`, else
the core's word (`powrG_domD`).
-/
module

public import Mathri.Pow.F64.Shell
public import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

section
variable (mag : BitVec 64 → Binary64 → BitVec 64)

/-- `powrG` with every test on numbers. -/
def powrND (x y : Binary64) : Binary64 :=
  let B := ExecFloat.Binary.toNatBits x
  let C := ExecFloat.Binary.toNatBits y
  if decide (0x7ff0000000000000 < B % 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if decide (0x7ff0000000000000 < C % 2 ^ 63) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if decide (0x8000000000000000 < B) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else
    let yneg := decide (9223372036854775807 < C)
    let yz := decide (C % 2 ^ 63 < 1)
    if decide (B % 2 ^ 63 < 1) then
      (if yz then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
        else if yneg then ExecFloat.Binary.ofNatBits 0x7ff0000000000000 else ExecFloat.Binary.ofNatBits 0)
    else if decide (B % 2 ^ 63 = 0x7ff0000000000000) then
      (if yz then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
        else if yneg then ExecFloat.Binary.ofNatBits 0 else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
    else if yz then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
    else if decide (C % 2 ^ 63 < 0x7ff0000000000000) then
      (if decide (B % 2 ^ 63 = 0x3ff0000000000000) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
        else ofW64 (mag (word64 x &&& 0x7fffffffffffffff#64) y))
    else if decide (B % 2 ^ 63 = 0x3ff0000000000000) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
    else if decide (decide (B % 2 ^ 63 < 0x3ff0000000000000) = yneg) then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0

private theorem powrG_eqD (x y : Binary64) : powrG mag x y = powrND mag x y := by
  have hB : ExecFloat.Binary.toNatBits x % 18446744073709551616 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have hC : ExecFloat.Binary.toNatBits y % 18446744073709551616 = ExecFloat.Binary.toNatBits y :=
    Nat.mod_eq_of_lt (toNatBits_lt64 y)
  unfold powrG powrND
  simp only [ax_toNatD, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    bv64_eq_dec _ _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64), bv64_eq_dec _ _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64),
    bit_eq_decD, hB, hC]
  simp only [ofW64_ofNat _ (by norm_num : 0x3ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0x7ff8000000000000 < 2 ^ 64),
    ofW64_ofNat _ (by norm_num : 0x7ff0000000000000 < 2 ^ 64), ofW64_ofNat _ (by norm_num : 0 < 2 ^ 64)]

/-! ## The special values -/

private theorem nan_wordD {x : Binary64} (hn : ExecFloat.Binary.isNaN x = true) :
    0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  by_contra hc
  rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
  · exact nan_not_fin hn (fin_of_magword h)
  · rw [(inf_of_magword h).2] at hn; exact Bool.noConfusion hn

private theorem nan_cD : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) = true := by
  decide

/-- Every result of `powrND` past the NaN tests on a word without NaN is that of the rest. -/
private theorem powrN_numD {x y : Binary64} (hx : ExecFloat.Binary.isNaN x = false)
    (hy : ExecFloat.Binary.isNaN y = false) (hs : ¬ 0x8000000000000000 < ExecFloat.Binary.toNatBits x) :
    powrND mag x y =
      if decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1) then
        (if decide (ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
          else if decide (9223372036854775807 < ExecFloat.Binary.toNatBits y) then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
          else ExecFloat.Binary.ofNatBits 0)
      else if decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000) then
        (if decide (ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1) then ExecFloat.Binary.ofNatBits 0x7ff8000000000000
          else if decide (9223372036854775807 < ExecFloat.Binary.toNatBits y) then ExecFloat.Binary.ofNatBits 0
          else ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
      else if decide (ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else if decide (ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000) then
        (if decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000) then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
          else ofW64 (mag (word64 x &&& 0x7fffffffffffffff#64) y))
      else if decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000) then
        ExecFloat.Binary.ofNatBits 0x7ff8000000000000
      else if decide (decide (ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) =
          decide (9223372036854775807 < ExecFloat.Binary.toNatBits y)) then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
      else ExecFloat.Binary.ofNatBits 0 := by
  have h1 := word_not_nan hx
  have h2 := word_not_nan hy
  simp only [powrND, show ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega,
    show ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 by omega, hs, decide_false,
    Bool.false_eq_true, ite_false]

open Classical in
/-- **The special values of `powr`**, around any core. -/
theorem powrG_endsD : PowrEnds64 (powrG mag) := by
  unfold PowrEnds64 PowrEnds
  simp only [powrG_eqD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases h with h | h
    · simp only [powrND, nan_wordD h, decide_true, ite_true]; exact nan_cD
    · simp only [powrND, nan_wordD h, decide_true, ite_true]; split_ifs <;> exact nan_cD
  · intro x y hyn h
    have hY := word_not_nan hyn
    have hs : 0x8000000000000000 < ExecFloat.Binary.toNatBits x := by
      rcases h with ⟨hf, hv⟩ | ⟨⟨hf, hn⟩, hneg⟩
      · have := neg_wordD hf hv
        have := word_nonzero hf hv.ne
        omega
      · have := word_inf hf hn
        unfold PNeg pw64 at hneg
        simp only [] at hneg
        omega
    simp only [powrND, hs, show ¬ 0x7ff0000000000000 < ExecFloat.Binary.toNatBits y % 2 ^ 63 by omega,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    split_ifs <;> exact nan_cD
  · rintro x y hx ⟨hyf, hy0⟩
    have hY := word_zero hyf hy0
    have hyn := not_nan_of_fin hyf
    rcases hx with ⟨hxf, hx0⟩ | ⟨⟨hxf, hxn⟩, hneg⟩
    · have hX := word_zero hxf hx0
      have hB := toNatBits_lt64 x
      have hs : ¬ 0x8000000000000000 < ExecFloat.Binary.toNatBits x := by omega
      rw [powrN_numD mag (not_nan_of_fin hxf) hyn hs]
      simp only [hX, hY, show (0 : ℕ) < 1 by norm_num, decide_true, ite_true]
      exact nan_cD
    · have hX := word_inf hxf hxn
      unfold PNeg pw64 at hneg
      simp only [] at hneg
      have hs : ¬ 0x8000000000000000 < ExecFloat.Binary.toNatBits x := by omega
      rw [powrN_numD mag hxn hyn hs]
      simp only [hX, hY, show (0 : ℕ) < 1 by norm_num, decide_true, ite_true,
        show ¬ (0x7ff0000000000000 : ℕ) < 1 by norm_num, decide_false, Bool.false_eq_true, ite_false]
      exact nan_cD
  · rintro x y hxf hx0 ⟨hyf, hy0⟩
    have hY := word_zero hyf hy0
    have hX1 := word_fin hxf
    have hX2 := word_nonzero hxf hx0.ne'
    have hs := pos_wordD hxf hx0
    rw [powrN_numD mag (not_nan_of_fin hxf) (not_nan_of_fin hyf) (by omega)]
    simp only [hY, show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 by omega, show (0 : ℕ) < 1 by norm_num,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    rfl
  · rintro x y ⟨hxf, hx0⟩ hyn hz
    have hX := word_zero hxf hx0
    have hz' := notZero_wordD hz
    have hB := toNatBits_lt64 x
    rw [powrN_numD mag (not_nan_of_fin hxf) hyn (by omega)]
    simp only [hX, hz', show (0 : ℕ) < 1 by norm_num, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false]
    unfold PNeg pw64
    by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
    · simp [hy, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
    · simp [hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
  · rintro x y ⟨hxf, hxn⟩ hneg hyn hz
    have hX := word_inf hxf hxn
    have hz' := notZero_wordD hz
    unfold PNeg pw64 at hneg
    simp only [] at hneg
    rw [powrN_numD mag hxn hyn (by omega)]
    simp only [hX, hz', show ¬ (0x7ff0000000000000 : ℕ) < 1 by norm_num, decide_true, decide_false,
      Bool.false_eq_true, ite_true, ite_false]
    unfold PNeg pw64
    by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
    · simp [hy, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
    · simp [hy, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega]
  · rintro y ⟨hyf, hyn⟩
    have hY := word_inf hyf hyn
    have h1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw64.one : Binary64) = 0x3ff0000000000000 := by
      decide
    rw [powrN_numD mag (by decide) hyn (by rw [h1]; norm_num)]
    simp only [h1, hY, show 4607182418800017408 % 2 ^ 63 = 4607182418800017408 by norm_num, show ¬ (4607182418800017408 : ℕ) < 1 by norm_num, show ¬ (4607182418800017408 : ℕ) = 9218868437227405312 by norm_num, show ¬ (0x7ff0000000000000 : ℕ) < 1 by norm_num,
      decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    exact nan_cD
  · intro y hyf
    have h1 : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits pw64.one : Binary64) = 0x3ff0000000000000 := by
      decide
    have hY := word_fin hyf
    rw [powrN_numD mag (by decide) (not_nan_of_fin hyf) (by rw [h1]; norm_num)]
    simp only [h1, hY, show 4607182418800017408 % 2 ^ 63 = 4607182418800017408 by norm_num, show ¬ (4607182418800017408 : ℕ) < 1 by norm_num, show ¬ (4607182418800017408 : ℕ) = 9218868437227405312 by norm_num, decide_true, decide_false, Bool.false_eq_true,
      ite_true, ite_false]
    split_ifs <;> rfl
  · rintro x y ⟨hyf, hyn⟩ hxf hx0 hx1
    have hY := word_inf hyf hyn
    have hX1 := word_fin hxf
    have hX2 := word_nonzero hxf hx0.ne'
    have hs := pos_wordD hxf hx0
    obtain ⟨hlo, heq, hhi⟩ := abs_one_wordD hxf
    rw [abs_of_pos hx0] at hlo heq hhi
    have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x3ff0000000000000 := fun h => hx1 (heq h)
    rw [powrN_numD mag (not_nan_of_fin hxf) hyn (by omega)]
    simp only [hY, hne, show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 by omega,
      show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 by omega,
      show ¬ (0x7ff0000000000000 : ℕ) < 1 by norm_num, Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ite_false]
    unfold PNeg pw64
    by_cases hl : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000
    · have := hlo hl
      by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
      · simp [hy, this, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ExecFloat.Binary.toNatBits x % 9223372036854775808 < 4607182418800017408 by omega]
      · simp [hy, this, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ExecFloat.Binary.toNatBits x % 9223372036854775808 < 4607182418800017408 by omega]
    · have := hhi (by omega)
      have : ¬ val x < 1 := by linarith
      by_cases hy : 9223372036854775807 < ExecFloat.Binary.toNatBits y
      · simp [hy, this, show 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ¬ ExecFloat.Binary.toNatBits x % 9223372036854775808 < 4607182418800017408 by omega]
      · simp [hy, this, show ¬ 9223372036854775808 ≤ ExecFloat.Binary.toNatBits y by omega,
          show ¬ ExecFloat.Binary.toNatBits x % 9223372036854775808 < 4607182418800017408 by omega]

/-! ## The domain -/

/-- **The shell on finite `x > 0` and finite `y`, around two cores**, from their words on `x`, `y`
alone (`x ≠ 1`): for a property `Q` of two results that holds of `1` and the cores' words. -/
theorem powrG_dom2_at (mag₁ mag₂ : BitVec 64 → Binary64 → BitVec 64) (Q : Binary64 → Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    {x y : Binary64}
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) → Fin64 y → val y ≠ 0 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x3ff0000000000000 →
        Q (ofW64 (mag₁ (word64 x &&& 0x7fffffffffffffff#64) y))
          (ofW64 (mag₂ (word64 x &&& 0x7fffffffffffffff#64) y))
          (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ val y))
    (hd : PowrDom64 x y) : Q (powrG mag₁ x y) (powrG mag₂ x y) (powR (val x) (val y)) := by
  obtain ⟨hxf, hyf, hx0⟩ := hd
  rw [powrG_eqD mag₁, powrG_eqD mag₂]
  have hX1 := word_fin hxf
  have hX2 := word_nonzero hxf hx0.ne'
  have hs := pos_wordD hxf hx0
  have hYf := word_fin hyf
  rw [powrN_numD mag₁ (not_nan_of_fin hxf) (not_nan_of_fin hyf) (by omega),
    powrN_numD mag₂ (not_nan_of_fin hxf) (not_nan_of_fin hyf) (by omega)]
  simp only [show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1 by omega,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000 by omega, hYf, decide_true, decide_false,
    Bool.false_eq_true, ite_true, ite_false]
  by_cases hy0 : val y = 0
  · have := word_zero hyf hy0
    simp only [this, show (0 : ℕ) < 1 by norm_num, decide_true, ite_true]
    rw [hy0, powR, Real.rpow_zero]; exact hQ1
  have hY2 := word_nonzero hyf hy0
  simp only [show ¬ ExecFloat.Binary.toNatBits y % 2 ^ 63 < 1 by omega, decide_false,
    Bool.false_eq_true, ite_false]
  obtain ⟨-, heq, -⟩ := abs_one_wordD hxf
  rw [abs_of_pos hx0] at heq
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000
  · simp only [h1, decide_true, ite_true]
    rw [heq h1, powR, Real.one_rpow]; exact hQ1
  simp only [h1, decide_false, Bool.false_eq_true, ite_false]
  have hax := ofW64_ax x
  have haf : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) := by rw [hax]; exact abs_fin hxf
  have hav : val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) = val x := by
    rw [hax, val_abs hxf, abs_of_pos hx0]
  have := hmag haf (by rw [hav]; exact hx0) hyf hy0 h1
  rwa [hav] at this

/-- **The shell on finite `x > 0` and finite `y`**, from the core's word on `x`, `y` alone
(`x ≠ 1`): for a property `Q` that holds of `1` and the core's word. -/
theorem powrG_domD_at (Q : Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1) {x y : Binary64}
    (hmag : Fin64 (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) →
      0 < val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) → Fin64 y → val y ≠ 0 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0x3ff0000000000000 →
        Q (ofW64 (mag (word64 x &&& 0x7fffffffffffffff#64) y))
          (val (ofW64 (word64 x &&& 0x7fffffffffffffff#64)) ^ val y))
    (hd : PowrDom64 x y) : Q (powrG mag x y) (powR (val x) (val y)) :=
  powrG_dom2_at mag mag (fun z _ r => Q z r) hQ1 hmag hd

/-- **The shell on finite `x > 0` and finite `y`, around two cores.** -/
theorem powrG_dom2 (mag₁ mag₂ : BitVec 64 → Binary64 → BitVec 64) (Q : Binary64 → Binary64 → ℝ → Prop)
    (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hmag : ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      val y ≠ 0 → Q (ofW64 (mag₁ ax y)) (ofW64 (mag₂ ax y)) (val (ofW64 ax) ^ val y))
    {x y : Binary64} (hd : PowrDom64 x y) : Q (powrG mag₁ x y) (powrG mag₂ x y) (powR (val x) (val y)) :=
  powrG_dom2_at mag₁ mag₂ Q hQ1 (fun h1 h2 h3 h4 _ => hmag _ y h1 h2 h3 h4) hd

/-- **The shell on finite `x > 0` and finite `y`**, for a property `Q` that holds of `1` and the
core's words. -/
theorem powrG_domD (Q : Binary64 → ℝ → Prop) (hQ1 : Q (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1)
    (hmag : ∀ ax (y : Binary64), Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      val y ≠ 0 → Q (ofW64 (mag ax y)) (val (ofW64 ax) ^ val y))
    {x y : Binary64} (hd : PowrDom64 x y) : Q (powrG mag x y) (powR (val x) (val y)) :=
  powrG_domD_at mag Q hQ1 (fun h1 h2 h3 h4 _ => hmag _ y h1 h2 h3 h4) hd

end

end Mathri.Pow
