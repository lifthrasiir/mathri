/-
The constants of the accurate path of the binary64 `lgamma`: `hl2piW` is `log(2π)/2·2^192` within
`2^12` units (`hl2piW_err`, from FloatLib's Machin enclosure of `π/4` and its interval logarithm),
`ln2W = ⌊log 2·2^256⌋` (`ln2W_mem`), and the coefficients `stir` are
`B_{2k+2}/((2k+2)(2k+1))·2^192` within one unit (`accStir_err`).
-/
module

public import Mathri.Lgamma.F64.CR.Acc
public import Mathri.Real.StirlingK
import Mathri.Log2.F64.CR.AccKernel
import FloatLib.Numerics.Enclosure.Elementary.Image
import FloatLib.Numerics.Enclosure.Trigonometric.AtanProof
import FloatLib.Numerics.Enclosure.Trigonometric.Runtime
import FloatLib.Numerics.Enclosure.Elementary.Runtime

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## `log 2` -/

private theorem ln2W_low :
    (ln2W : ℚ) / 2 ^ 256 ≤ Mathri.Log2.ln2L3 ∧ Mathri.Log2.ln2H3 ≤ (ln2W + 1 : ℚ) / 2 ^ 256 := by
  unfold Mathri.Log2.ln2L3 Mathri.Log2.ln2H3
  have h : ln2W =
      80260960185991308862233904206310070533990667611589946606122867505419956976171 := by
    decide +kernel
  rw [h]
  norm_num

/-- `ln2W = ⌊log 2·2^256⌋`. -/
theorem ln2W_mem : (ln2W : ℝ) / 2 ^ 256 ≤ Real.log 2 ∧ Real.log 2 ≤ (ln2W + 1) / 2 ^ 256 := by
  obtain ⟨h1, h2⟩ := ln2W_low
  obtain ⟨l1, l2⟩ := Mathri.Log2.ln2_mem3
  have c1 := (Rat.cast_le (K := ℝ)).2 h1
  have c2 := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at c1 c2
  exact ⟨c1.trans l1, l2.trans c2⟩

/-! ## `log 2π` -/

/-- `hl2piW` is `log(2π)/2·2^192` within `2^10` units. -/
theorem hl2piW_err : |(hl2piW : ℝ) - 2 ^ 192 * (Real.log (2 * Real.pi) / 2)| ≤ 2 ^ 10 := by
  have h : (decide (0 < (Enclosure.piQuarter 46).lo.num) &&
      decide ((hl2piW - 2 ^ 10) * (Enclosure.logInterval
          ⟨8 * (Enclosure.piQuarter 46).lo, 8 * (Enclosure.piQuarter 46).hi⟩ 200).lo.den ≤
        (Enclosure.logInterval
          ⟨8 * (Enclosure.piQuarter 46).lo, 8 * (Enclosure.piQuarter 46).hi⟩ 200).lo.num *
            2 ^ 191) &&
      decide ((Enclosure.logInterval
          ⟨8 * (Enclosure.piQuarter 46).lo, 8 * (Enclosure.piQuarter 46).hi⟩ 200).hi.num * 2 ^ 191 ≤
        (hl2piW + 2 ^ 10) * (Enclosure.logInterval
          ⟨8 * (Enclosure.piQuarter 46).lo, 8 * (Enclosure.piQuarter 46).hi⟩ 200).hi.den)) =
            true := by
    set_option maxRecDepth 100000 in decide +kernel
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have h0' : 0 < (Enclosure.piQuarter 46).lo := Rat.num_pos.1 h0
  have hx : (⟨8 * (Enclosure.piQuarter 46).lo, 8 * (Enclosure.piQuarter 46).hi⟩ :
      RationalInterval).Contains (2 * Real.pi) := by
    have h := Enclosure.contains_piQuarter 46
    unfold RationalInterval.Contains at h ⊢
    push_cast
    constructor <;> linarith only [h.1, h.2]
  have h0'' : (0 : ℚ) < 8 * (Enclosure.piQuarter 46).lo := by linarith only [h0']
  have hm := Enclosure.contains_logInterval h0'' hx 200
  set L := Enclosure.logInterval
    ⟨8 * (Enclosure.piQuarter 46).lo, 8 * (Enclosure.piQuarter 46).hi⟩ 200 with hL
  have q1 : ((hl2piW - 2 ^ 10 : ℤ) : ℚ) / 2 ^ 191 ≤ L.lo := by
    rw [div_le_iff₀ (by positivity)]
    have hd : (0 : ℚ) < L.lo.den := by exact_mod_cast L.lo.den_pos
    have e : L.lo * L.lo.den = L.lo.num := Rat.mul_den_eq_num L.lo
    have c : ((hl2piW - 2 ^ 10 : ℤ) : ℚ) * L.lo.den ≤ (L.lo.num : ℚ) * 2 ^ 191 := by
      exact_mod_cast h1
    refine le_of_mul_le_mul_right (c.trans_eq ?_) hd
    rw [← e]; ring
  have q2 : L.hi ≤ ((hl2piW + 2 ^ 10 : ℤ) : ℚ) / 2 ^ 191 := by
    rw [le_div_iff₀ (by positivity)]
    have hd : (0 : ℚ) < L.hi.den := by exact_mod_cast L.hi.den_pos
    have e : L.hi * L.hi.den = L.hi.num := Rat.mul_den_eq_num L.hi
    have c : (L.hi.num : ℚ) * 2 ^ 191 ≤ ((hl2piW + 2 ^ 10 : ℤ) : ℚ) * L.hi.den := by
      exact_mod_cast h2
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ c) hd
    rw [← e]; ring
  have c1 := (Rat.cast_le (K := ℝ)).2 q1
  have c2 := (Rat.cast_le (K := ℝ)).2 q2
  push_cast at c1 c2
  have m1 := c1.trans hm.1
  have m2 := hm.2.trans c2
  rw [abs_le]
  constructor <;> linarith only [m1, m2]

/-! ## Stirling's coefficients -/

/-- `n choose k`, from factorials. -/
private def chs (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

private theorem chs_eq {n k : ℕ} (h : k ≤ n) : chs n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

/-- `B₀ … B₃₈`. -/
private def bernT : List ℚ :=
  [1, -1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730, 0, 7 / 6, 0,
    -3617 / 510, 0, 43867 / 798, 0, -174611 / 330, 0, 854513 / 138, 0, -236364091 / 2730, 0,
    8553103 / 6, 0, -23749461029 / 870, 0, 8615841276005 / 14322, 0, -7709321041217 / 510, 0,
    2577687858367 / 6, 0, -26315271553053477373 / 1919190, 0, 2929993913841559 / 6]

private theorem bernT_sum :
    ((List.range 38).all fun m =>
      decide (((List.range (m + 2)).map fun k => (chs (m + 2) k : ℚ) * bernT.getD k 0).sum = 0)) =
      true := by
  decide +kernel

private theorem bern_eq : ∀ k < 39, bernoulli k = bernT.getD k 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [bernoulli_zero]
      rfl
    · have h := bernT_sum
      rw [List.all_eq_true] at h
      have h1 := h (k - 1) (List.mem_range.2 (by omega))
      rw [decide_eq_true_eq, show k - 1 + 2 = k + 1 by omega] at h1
      have h2 := sum_bernoulli (k + 1)
      have hk1 : k + 1 ≠ 1 := by omega
      rw [ite_eq_right hk1] at h2
      have h3 : ((List.range (k + 1)).map fun i => (chs (k + 1) i : ℚ) * bernT.getD i 0).sum =
          ∑ i ∈ Finset.range (k + 1), (chs (k + 1) i : ℚ) * bernT.getD i 0 := by
        rw [Finset.sum_eq_multiset_sum]
        rfl
      rw [h3, Finset.sum_range_succ] at h1
      rw [Finset.sum_range_succ] at h2
      have h4 : ∑ i ∈ Finset.range k, ((k + 1).choose i : ℚ) * bernoulli i =
          ∑ i ∈ Finset.range k, (chs (k + 1) i : ℚ) * bernT.getD i 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih i hi (by omega), chs_eq (by omega)]
      rw [h4] at h2
      rw [chs_eq (Nat.le_succ k)] at h1
      have hc : ((k + 1).choose k : ℚ) ≠ 0 := by
        have := Nat.choose_pos (Nat.le_succ k)
        positivity
      exact mul_left_cancel₀ hc (add_left_cancel (h2.trans h1.symm))

/-- The exact coefficients. -/
private def stirT : List ℚ :=
  (List.range 19).map fun i => bernT.getD (2 * i + 2) 0 / ((2 * i + 2) * (2 * i + 1))

private theorem stir_check :
    ((List.range 19).all fun i =>
      decide (|(F64.CR.AccData.stir.getD i 0 : ℚ) - stirT.getD i 0 * 2 ^ 192| ≤ 1)) = true := by
  decide +kernel

theorem stir_length : F64.CR.AccData.stir.length = 19 := by decide +kernel

/-- The `i`-th coefficient is `stirA i·2^192` within one unit. -/
theorem accStir_err {i : ℕ} (hi : i < 19) :
    |(F64.CR.AccData.stir.getD i 0 : ℝ) - stirA i * 2 ^ 192| ≤ 1 := by
  have h := stir_check
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.2 hi)
  rw [decide_eq_true_eq] at h1
  have e : stirT.getD i 0 = bernT.getD (2 * i + 2) 0 / ((2 * i + 2) * (2 * i + 1)) := by
    unfold stirT
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have eb : (bernoulli (2 * i + 2) : ℚ) = bernT.getD (2 * i + 2) 0 := bern_eq _ (by omega)
  have es : stirA i = ((stirT.getD i 0 : ℚ) : ℝ) := by
    rw [e, ← eb]
    unfold stirA
    push_cast
    ring
  rw [es]
  have := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at this ⊢
  exact this

end Mathri.Lgamma
