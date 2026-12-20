/-
The sign of `Γ(x)` from the word of a finite binary32 `x` without a pole (`gamma_neg_word`):
negative exactly when `x < 0` and `⌊|x|⌋` is even (`Mathri.Real.gamma_neg_iff`). With `a` the
magnitude word, `⌊|x|⌋` is `0` below `1` (`a < 127·2^23`), else `M / 2^(150 - be)` with
`M = 2^23 + a mod 2^23` and `be = a / 2^23 ≤ 149` (from `2^23` on, every binary32 is an integer).

`negTiny_bit`: the bit that the path below `-42.5` tests is the parity of `⌊|x|⌋`.
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.F32.Ops
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.Real.GammaBounds
import Mathri.F32.Sign
import Mathri.Pow.F32.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F32 FloatLib.Floats
open Mathri.Pow (yShift)

/-- `⌊|x|⌋` is odd, from the magnitude word `a` of a finite non-integer `x`. -/
def floorOddW (a : ℕ) : Bool :=
  decide (127 * 2 ^ 23 ≤ a) && decide ((2 ^ 23 + a % 2 ^ 23) / 2 ^ (150 - a / 2 ^ 23) % 2 = 1)

/-- `Γ(x) < 0`, from the word of a finite `x` without a pole. -/
def gnegW (w : ℕ) : Bool := decide (2 ^ 31 ≤ w) && !floorOddW (w % 2 ^ 31)

set_option maxRecDepth 8000 in
/-- `⌊|x|⌋` and its parity from the word, for a finite nonzero `x` with `|x|` not an integer. -/
theorem floor_word {x : Binary32} (hx : Fin32 x) (h0 : val x ≠ 0)
    (hni : ∀ n : ℕ, |val x| ≠ n) :
    ∃ n : ℕ, (n : ℝ) < |val x| ∧ |val x| < n + 1 ∧
      (n % 2 = 1 ↔ floorOddW (ExecFloat.Binary.toNatBits x % 2 ^ 31) = true) := by
  obtain ⟨hlo, hhi⟩ := Mathri.Pow.abs_val_word hx
  set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with ha
  have ha31 : a < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge a (127 * 2 ^ 23) with h1 | h1
  · refine ⟨0, by push_cast; exact abs_pos.2 h0, by push_cast; rw [zero_add]; exact hlo h1, ?_⟩
    unfold floorOddW
    simp only [Nat.zero_mod, zero_ne_one, false_iff, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h; omega
  · have hv := hhi h1
    set M := 2 ^ 23 + a % 2 ^ 23 with hM
    set be := a / 2 ^ 23 with hbe
    have hbe31 : be < 256 := by omega
    rcases Nat.lt_or_ge be 150 with h2 | h2
    · set s := 150 - be with hs
      have hz : ((be : ℕ) : ℤ) - 150 = -(s : ℤ) := by omega
      rw [hz, zpow_neg, zpow_natCast] at hv
      have hp : (0 : ℝ) < 2 ^ s := by positivity
      refine ⟨M / 2 ^ s, ?_, ?_, ?_⟩
      · have hle : ((M / 2 ^ s : ℕ) : ℝ) ≤ |val x| := by
          rw [hv, ← div_eq_mul_inv, le_div_iff₀ hp]
          exact_mod_cast Nat.div_mul_le_self M (2 ^ s)
        exact lt_of_le_of_ne hle (fun h => hni _ h.symm)
      · rw [hv, ← div_eq_mul_inv, div_lt_iff₀ hp]
        have : M < (M / 2 ^ s + 1) * 2 ^ s := by
          rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
        exact_mod_cast this
      · unfold floorOddW
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
    · -- an integer
      exfalso
      have hz : ((be : ℕ) : ℤ) - 150 = ((be - 150 : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast] at hv
      exact hni (M * 2 ^ (be - 150)) (by rw [hv]; push_cast; ring)

set_option maxRecDepth 8000 in
/-- From `2^23` on, every binary32 is an integer: a non-integer's magnitude word is below
`150·2^23`. -/
theorem word_lt_150 {x : Binary32} (hx : Fin32 x) (hni : ∀ n : ℕ, |val x| ≠ n) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 150 * 2 ^ 23 := by
  by_contra h; push Not at h
  obtain ⟨-, hhi⟩ := Mathri.Pow.abs_val_word hx
  have hv := hhi (by omega)
  have hz : (((ExecFloat.Binary.toNatBits x % 2 ^ 31) / 2 ^ 23 : ℕ) : ℤ) - 150 =
      (((ExecFloat.Binary.toNatBits x % 2 ^ 31) / 2 ^ 23 - 150 : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast] at hv
  exact hni ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 31 % 2 ^ 23) *
    2 ^ ((ExecFloat.Binary.toNatBits x % 2 ^ 31) / 2 ^ 23 - 150)) (by rw [hv]; push_cast; ring)

/-- **The sign of `Γ(x)`** from the word, for a finite `x` without a pole. -/
theorem gamma_neg_word {x : Binary32} (hx : Fin32 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ)) :
    Real.Gamma (val x) < 0 ↔ gnegW (ExecFloat.Binary.toNatBits x) = true := by
  have h0 : val x ≠ 0 := fun h => hreg 0 (by rw [h]; simp)
  obtain ⟨hs1, hs2, -, -⟩ := val_word_sign x hx
  have hw := bits32_lt x
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have hw1 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; have := hs1 h; linarith only [this, hn]
    have hni : ∀ n : ℕ, |val x| ≠ n := fun n h => hreg n (by rw [abs_of_neg hn] at h; linarith only [h])
    obtain ⟨n, a, b, c⟩ := floor_word hx h0 hni
    rw [abs_of_neg hn] at a b
    rw [Mathri.Real.gamma_neg_iff (n := n) (by linarith only [b]) (by linarith only [a])]
    unfold gnegW
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · intro h; refine ⟨by omega, ?_⟩
      cases hf : floorOddW (ExecFloat.Binary.toNatBits x % 2 ^ 31)
      · rfl
      · have := c.2 hf; omega
    · intro ⟨_, h⟩
      by_contra h'
      have := c.1 (by omega)
      rw [h] at this; exact Bool.false_ne_true this
  · have hw1 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra h; push Not at h; have := hs2 h; linarith only [this, hp]
    have hg := _root_.Real.Gamma_pos_of_pos hp
    constructor
    · intro h; linarith only [h, hg]
    · intro h; unfold gnegW at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

private theorem be_nat (ay : BitVec 32) : (ay >>> 23).toNat = ay.toNat / 2 ^ 23 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem yShift_nat (ay : BitVec 32) (h1 : ay.toNat / 2 ^ 23 ≤ 150)
    (h2 : 119 ≤ ay.toNat / 2 ^ 23) : (yShift ay).toNat % 32 = 150 - ay.toNat / 2 ^ 23 := by
  have hlt := ay.isLt
  unfold yShift
  rw [BitVec.toNat_and, BitVec.toNat_sub, be_nat]
  rw [show (31#32).toNat = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (150#32).toNat = 150 by rfl]
  have : ay.toNat / 2 ^ 23 < 2 ^ 32 := by omega
  rw [show 2 ^ 32 - ay.toNat / 2 ^ 23 + 150 = (150 - ay.toNat / 2 ^ 23) + 2 ^ 32 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bit_par (a : ℕ) (h1 : 132 * 2 ^ 23 ≤ a) (h2 : a < 150 * 2 ^ 23) :
    (a / 2 ^ (150 - a / 2 ^ 23) % 2 = 1) ↔
      ((2 ^ 23 + a % 2 ^ 23) / 2 ^ (150 - a / 2 ^ 23) % 2 = 1) := by
  have hb1 : 132 ≤ a / 2 ^ 23 := by omega
  have hb2 : a / 2 ^ 23 < 150 := by omega
  generalize hb : a / 2 ^ 23 = be at hb1 hb2
  interval_cases be <;> norm_num <;> omega

/-- **The bit of the path below `-42.5`**: for `be ∈ [132, 149]`, bit `150 - be` of `ax` is the
parity of `⌊|x|⌋`. -/
theorem negTiny_bit (ax : BitVec 32) (h1 : 132 * 2 ^ 23 ≤ ax.toNat) (h2 : ax.toNat < 150 * 2 ^ 23) :
    ((ax >>> ((yShift ax).toNat % 32)) &&& 1#32) = 1#32 ↔ floorOddW ax.toNat = true := by
  rw [yShift_nat ax (by omega) (by omega)]
  have e : ((ax >>> (150 - ax.toNat / 2 ^ 23)) &&& 1#32) = 1#32 ↔
      ax.toNat / 2 ^ (150 - ax.toNat / 2 ^ 23) % 2 = 1 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#32).toNat = 1 by rfl, Nat.and_one_is_mod] at this
      exact this
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#32).toNat = 1 by rfl, Nat.and_one_is_mod]
      exact h
  rw [e, bit_par _ h1 h2]
  unfold floorOddW
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

end Mathri.Tgamma
