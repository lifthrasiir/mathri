/-
The balanced products of the binary32 `tgamma` kernel (`Mathri.Tgamma.treeP`) in any rounding
mode: of `n` finite leaves, each exact and at most `64` in magnitude, the product computed with
binary64 multiplications in the mode `m` is finite and within `((1 + 2u)^(n-1) - 1)·|Π| +
η·2^(11n)` of the exact product `Π` (`treeP_err`): one relative `2u` for each multiplication, and an
absolute term from the underflow bound of each rounding, far below every product the kernel forms.
-/
module

public import Mathri.Tgamma.F32.Fn
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tgamma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The error of a product: the relative part of `n` leaves, and the absolute part. -/
noncomputable def relE (n : ℕ) : ℝ := (1 + 2 * u) ^ (n - 1) - 1
noncomputable def absE (n : ℕ) : ℝ := η * 2 ^ (11 * n)

theorem relE_nonneg (n : ℕ) : 0 ≤ relE n := by
  unfold relE
  have : (1 : ℝ) ≤ (1 + 2 * u) ^ (n - 1) := one_le_pow₀ (by unfold u; norm_num)
  linarith only [this]

/-- The invariant of a node with `n` leaves: finite, within `relE n·|r| + absE n` of the exact
product `r`, and `|r| ≤ 64^n`. -/
def Node (n : ℕ) (c : Binary64) (r : ℝ) : Prop :=
  Fin64 c ∧ |val c - r| ≤ relE n * |r| + absE n ∧ |r| ≤ 64 ^ n

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem relE_le_one {n : ℕ} (hn : n ≤ 64) : relE n ≤ 1 := by
  unfold relE
  rw [two_u]
  have h1 : (1 + 1 / 2 ^ 52 : ℝ) ^ (n - 1) ≤ (1 + 1 / 2 ^ 52) ^ 64 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : ((1 : ℝ) + 1 / 2 ^ 52) ^ 64 ≤ 2 := by norm_num
  linarith only [h1]

/-- The product of two nodes' bounds is far below the overflow threshold. -/
private theorem node_bound {n1 n2 : ℕ} (hn : n1 + n2 ≤ 64) {r1 r2 R1 R2 A1 A2 : ℝ}
    (b1 : |r1| ≤ 64 ^ n1) (b2 : |r2| ≤ 64 ^ n2) (hR1 : R1 ≤ 1) (hR2 : R2 ≤ 1) (hA1' : A1 ≤ 1)
    (hA2' : A2 ≤ 1) (hR20 : 0 ≤ R2) (ha2 : 0 ≤ A2) :
    ((1 + R1) * |r1| + A1) * ((1 + R2) * |r2| + A2) ≤ 2 ^ 1023 := by
  have hr1 : 0 ≤ |r1| := abs_nonneg _
  have hr2 : 0 ≤ |r2| := abs_nonneg _
  have hB1 : (64 : ℝ) ^ n1 ≤ 2 ^ (6 * n1) := by rw [pow_mul]; norm_num
  have hB2 : (64 : ℝ) ^ n2 ≤ 2 ^ (6 * n2) := by rw [pow_mul]; norm_num
  have t1 : (1 + R1) * |r1| + A1 ≤ 2 * 2 ^ (6 * n1) + 1 := by
    have : (1 + R1) * |r1| ≤ 2 * 2 ^ (6 * n1) :=
      mul_le_mul (by linarith only [hR1]) (b1.trans hB1) hr1 (by norm_num)
    linarith only [hA1', this]
  have t2 : (1 + R2) * |r2| + A2 ≤ 2 * 2 ^ (6 * n2) + 1 := by
    have : (1 + R2) * |r2| ≤ 2 * 2 ^ (6 * n2) :=
      mul_le_mul (by linarith only [hR2]) (b2.trans hB2) hr2 (by norm_num)
    linarith only [hA2', this]
  have t3 : (2 : ℝ) * 2 ^ (6 * n1) + 1 ≤ 2 ^ 386 := by
    have : (2 : ℝ) ^ (6 * n1) ≤ 2 ^ 384 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 384 * 4 = 2 ^ 386 := by norm_num
    have : (1 : ℝ) ≤ 2 ^ 384 := one_le_pow₀ (by norm_num)
    linarith
  have t4 : (2 : ℝ) * 2 ^ (6 * n2) + 1 ≤ 2 ^ 386 := by
    have : (2 : ℝ) ^ (6 * n2) ≤ 2 ^ 384 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 384 * 4 = 2 ^ 386 := by norm_num
    have : (1 : ℝ) ≤ 2 ^ 384 := one_le_pow₀ (by norm_num)
    linarith
  calc ((1 + R1) * |r1| + A1) * ((1 + R2) * |r2| + A2) ≤ 2 ^ 386 * 2 ^ 386 :=
        mul_le_mul (t1.trans t3) (t2.trans t4) (by positivity) (by positivity)
    _ ≤ 2 ^ 1023 := by norm_num

/-- The absolute part of a node's error. -/
private theorem node_abs {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) {r1 r2 : ℝ}
    (b1 : |r1| ≤ 64 ^ n1) (hR1 : relE n1 ≤ 1) (hR2 : relE n2 ≤ 1) (hR10 : 0 ≤ relE n1)
    (hR20 : 0 ≤ relE n2) (hA2' : absE n2 ≤ 1) (hu1 : 2 * u ≤ 1) (hr2 : 0 ≤ |r2|)
    (b2 : |r2| ≤ 64 ^ n2) :
    (1 + 2 * u) * (absE n1 * ((1 + relE n2) * |r2| + absE n2) + |r1| * absE n2 * (1 + relE n1)) +
      2 * η ≤ absE (n1 + n2) := by
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hr1 : 0 ≤ |r1| := abs_nonneg _
  have hB1 : (64 : ℝ) ^ n1 ≤ 2 ^ (6 * n1) := by rw [pow_mul]; norm_num
  have hB2 : (64 : ℝ) ^ n2 ≤ 2 ^ (6 * n2) := by rw [pow_mul]; norm_num
  have ha1 : 0 ≤ absE n1 := by unfold absE; positivity
  have ha2 : 0 ≤ absE n2 := by unfold absE; positivity
  set R1 := relE n1
  set R2 := relE n2
  set A1 := absE n1
  set A2 := absE n2
  have hA1 : A1 ≤ η * 2 ^ (11 * n1) := le_refl _
  have hA2 : A2 ≤ η * 2 ^ (11 * n2) := le_refl _
  have s1 : A1 * ((1 + R2) * |r2| + A2) ≤ η * 2 ^ (11 * n1) * (2 * 2 ^ (6 * n2) + 1) := by
    have : (1 + R2) * |r2| + A2 ≤ 2 * 2 ^ (6 * n2) + 1 := by
      have : (1 + R2) * |r2| ≤ 2 * 2 ^ (6 * n2) :=
        mul_le_mul (by linarith only [hR2]) (b2.trans hB2) hr2 (by norm_num)
      linarith only [hA2', this]
    exact mul_le_mul hA1 this (by positivity) (by positivity)
  have s2 : |r1| * A2 * (1 + R1) ≤ 2 ^ (6 * n1) * (η * 2 ^ (11 * n2)) * 2 := by
    have := mul_le_mul (b1.trans hB1) hA2 (by positivity) (by positivity)
    exact mul_le_mul this (by linarith only [hR1]) (by positivity) (by positivity)
  have s3 : η * 2 ^ (11 * n1) * (2 * 2 ^ (6 * n2) + 1) ≤ η * 2 ^ (11 * (n1 + n2)) / 8 := by
    have e : (2 : ℝ) ^ (11 * (n1 + n2)) = 2 ^ (11 * n1) * 2 ^ (6 * n2) * 2 ^ (5 * n2) := by
      rw [← pow_add, ← pow_add]; ring_nf
    have hY : (2 : ℝ) ^ 5 ≤ 2 ^ (5 * n2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (1 : ℝ) ≤ 2 ^ (6 * n2) := one_le_pow₀ (by norm_num)
    rw [e]
    have hp : 0 ≤ η * 2 ^ (11 * n1) := by positivity
    have hXY : 2 ^ (6 * n2) * 2 ^ 5 ≤ (2 : ℝ) ^ (6 * n2) * 2 ^ (5 * n2) :=
      mul_le_mul_of_nonneg_left hY (by positivity)
    have h32 : (2 : ℝ) ^ (6 * n2) * 2 ^ 5 = 32 * 2 ^ (6 * n2) := by ring
    have : 2 * 2 ^ (6 * n2) + 1 ≤ (2 : ℝ) ^ (6 * n2) * 2 ^ (5 * n2) / 8 := by
      linarith only [hXY, h32, h1]
    calc η * 2 ^ (11 * n1) * (2 * 2 ^ (6 * n2) + 1) ≤
        η * 2 ^ (11 * n1) * (2 ^ (6 * n2) * 2 ^ (5 * n2) / 8) := mul_le_mul_of_nonneg_left this hp
      _ = _ := by ring
  have s4 : (2 : ℝ) ^ (6 * n1) * (η * 2 ^ (11 * n2)) * 2 ≤ η * 2 ^ (11 * (n1 + n2)) / 8 := by
    have e : (2 : ℝ) ^ (11 * (n1 + n2)) = 2 ^ (6 * n1) * 2 ^ (11 * n2) * 2 ^ (5 * n1) := by
      rw [← pow_add, ← pow_add]; ring_nf
    have : (2 : ℝ) ^ 5 ≤ 2 ^ (5 * n1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e]
    have hp : 0 ≤ (2 : ℝ) ^ (6 * n1) * (η * 2 ^ (11 * n2)) := by positivity
    calc (2 : ℝ) ^ (6 * n1) * (η * 2 ^ (11 * n2)) * 2 ≤
        (2 : ℝ) ^ (6 * n1) * (η * 2 ^ (11 * n2)) * (2 ^ (5 * n1) / 8) :=
          mul_le_mul_of_nonneg_left (by norm_num at this ⊢; linarith only [this]) hp
      _ = _ := by ring
  have s5 : 2 * η ≤ η * 2 ^ (11 * (n1 + n2)) / 8 := by
    have : (2 : ℝ) ^ 22 ≤ 2 ^ (11 * (n1 + n2)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_left this hη0
    norm_num at this ⊢; linarith only [this]
  have hX : 0 ≤ A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1) := by positivity
  have : (1 + 2 * u) * (A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)) ≤
      2 * (A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hu1]) hX
  have hT : 0 ≤ η * 2 ^ (11 * (n1 + n2)) := by positivity
  set T := η * 2 ^ (11 * (n1 + n2))
  set X := A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)
  have t1 : X ≤ T / 8 + T / 8 := add_le_add (s1.trans s3) (s2.trans s4)
  show (1 + 2 * u) * X + 2 * η ≤ T
  calc (1 + 2 * u) * X + 2 * η ≤ 2 * X + T / 8 := add_le_add this s5
    _ ≤ 2 * (T / 8 + T / 8) + T / 8 := by
      have := mul_le_mul_of_nonneg_left t1 (show (0 : ℝ) ≤ 2 by norm_num)
      exact add_le_add this le_rfl
    _ ≤ T := by linarith only [hT]

/-- One multiplication of two nodes. -/
theorem node_mul (m : Mode) {n1 n2 : ℕ} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (hn : n1 + n2 ≤ 64)
    {c1 c2 : Binary64} {r1 r2 : ℝ} (hc1 : Node n1 c1 r1) (hc2 : Node n2 c2 r2) :
    Node (n1 + n2) (mul64M m c1 c2) (r1 * r2) := by
  obtain ⟨f1, e1, b1⟩ := hc1
  obtain ⟨f2, e2, b2⟩ := hc2
  have hR1 := relE_le_one (n := n1) (by omega)
  have hR2 := relE_le_one (n := n2) (by omega)
  have hR10 := relE_nonneg n1
  have hR20 := relE_nonneg n2
  have hη0 : 0 ≤ η := by unfold η; positivity
  have ha1 : 0 ≤ absE n1 := by unfold absE; positivity
  have ha2 : 0 ≤ absE n2 := by unfold absE; positivity
  have hB1 : (64 : ℝ) ^ n1 ≤ 2 ^ (6 * n1) := by rw [pow_mul]; norm_num
  have hB2 : (64 : ℝ) ^ n2 ≤ 2 ^ (6 * n2) := by rw [pow_mul]; norm_num
  set R1 := relE n1
  set R2 := relE n2
  set A1 := absE n1
  set A2 := absE n2
  have hA1 : A1 ≤ η * 2 ^ (11 * n1) := le_refl _
  have hA2 : A2 ≤ η * 2 ^ (11 * n2) := le_refl _
  set a := val c1
  set b := val c2
  -- |a b| is far below the overflow threshold
  have hA1' : A1 ≤ 1 := by
    have : (2 : ℝ) ^ (11 * n1) ≤ 2 ^ 704 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : η * 2 ^ (11 * n1) ≤ η * 2 ^ 704 := mul_le_mul_of_nonneg_left this hη0
    have : η * (2 : ℝ) ^ 704 ≤ 1 := by unfold η; norm_num
    linarith
  have hA2' : A2 ≤ 1 := by
    have : (2 : ℝ) ^ (11 * n2) ≤ 2 ^ 704 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : η * 2 ^ (11 * n2) ≤ η * 2 ^ 704 := mul_le_mul_of_nonneg_left this hη0
    have : η * (2 : ℝ) ^ 704 ≤ 1 := by unfold η; norm_num
    linarith
  have hr1 : 0 ≤ |r1| := abs_nonneg _
  have hr2 : 0 ≤ |r2| := abs_nonneg _
  have ea : |a - r1| ≤ R1 * |r1| + A1 := e1
  have eb : |b - r2| ≤ R2 * |r2| + A2 := e2
  have hb : |b| ≤ (1 + R2) * |r2| + A2 := by
    have := abs_sub_abs_le_abs_sub b r2; linarith only [eb, this]
  have ha : |a| ≤ (1 + R1) * |r1| + A1 := by
    have := abs_sub_abs_le_abs_sub a r1; linarith only [ea, this]
  have hP : |r1| * |r2| ≤ 64 ^ (n1 + n2) := by
    rw [pow_add]; exact mul_le_mul b1 b2 hr2 (by positivity)
  have h64 : (64 : ℝ) ^ (n1 + n2) ≤ 2 ^ 384 := by
    calc (64 : ℝ) ^ (n1 + n2) ≤ 64 ^ 64 := pow_le_pow_right₀ (by norm_num) hn
      _ = 2 ^ 384 := by norm_num
  have hab : |a * b| ≤ ((1 + R1) * |r1| + A1) * ((1 + R2) * |r2| + A2) := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have hab2 := node_bound hn b1 b2 hR1 hR2 hA1' hA2' hR20 ha2
  have hab3 : |a * b| ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast] at hab2; exact hab.trans (by exact_mod_cast hab2)
  obtain ⟨hf, he⟩ := mulM_err m f1 f2 hab3
  refine ⟨hf, ?_, ?_⟩
  · -- the error
    have hsplit : |a * b - r1 * r2| ≤ |a - r1| * |b| + |r1| * |b - r2| := by
      have : a * b - r1 * r2 = (a - r1) * b + r1 * (b - r2) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul]
    have q1 : |a - r1| * |b| ≤ (R1 * |r1| + A1) * ((1 + R2) * |r2| + A2) :=
      mul_le_mul ea hb (abs_nonneg _) (by positivity)
    have q2 : |r1| * |b - r2| ≤ |r1| * (R2 * |r2| + A2) := mul_le_mul_of_nonneg_left eb hr1
    -- the relative part
    have hrel : relE (n1 + n2) = (1 + 2 * u) * (1 + R1) * (1 + R2) - 1 := by
      simp only [R1, R2, relE]
      have : n1 + n2 - 1 = (n1 - 1) + (n2 - 1) + 1 := by omega
      rw [this, pow_succ, pow_add]
      ring
    have hu0 : 0 ≤ 2 * u := by unfold u; positivity
    have hu1 : 2 * u ≤ 1 := by unfold u; norm_num
    -- the absolute part
    have habs := node_abs h1 h2 b1 hR1 hR2 hR10 hR20 hA2' hu1 hr2 b2
    -- assemble
    have key : |val (mul64M m c1 c2) - r1 * r2| ≤ 2 * u * |a * b| + 2 * η + |a * b - r1 * r2| := by
      have : val (mul64M m c1 c2) - r1 * r2 = (val (mul64M m c1 c2) - a * b) + (a * b - r1 * r2) := by
        ring
      rw [this]; refine (abs_add_le _ _).trans ?_; linarith only [he]
    have hab' : |a * b| ≤ (1 + R1) * (1 + R2) * (|r1| * |r2|) +
        (A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)) := by
      have : ((1 + R1) * |r1| + A1) * ((1 + R2) * |r2| + A2) =
          (1 + R1) * (1 + R2) * (|r1| * |r2|) + (A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)) := by
        ring
      linarith only [hab]
    have herr : |a * b - r1 * r2| ≤ (R1 + R2 + R1 * R2) * (|r1| * |r2|) +
        (A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)) - 2 * u * 0 := by
      have : (R1 * |r1| + A1) * ((1 + R2) * |r2| + A2) + |r1| * (R2 * |r2| + A2) =
          (R1 + R2 + R1 * R2) * (|r1| * |r2|) + (A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)) := by
        ring
      linarith only [hsplit, q1, q2]
    rw [hrel, abs_mul]
    set Q := A1 * ((1 + R2) * |r2| + A2) + |r1| * A2 * (1 + R1)
    set P := |r1| * |r2|
    have hP0 : 0 ≤ P := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    have m1 : 2 * u * |a * b| ≤ 2 * u * ((1 + R1) * (1 + R2) * P + Q) :=
      mul_le_mul_of_nonneg_left hab' hu0
    have e3 : ((1 + 2 * u) * (1 + R1) * (1 + R2) - 1) * P =
        2 * u * ((1 + R1) * (1 + R2) * P) + (R1 + R2 + R1 * R2) * P := by ring
    have m2 : 2 * u * Q ≤ Q := by
      have := mul_le_mul_of_nonneg_right hu1 hQ0; linarith only [this]
    have m3 : (1 + 2 * u) * Q + 2 * η ≤ absE (n1 + n2) := habs
    have hsp : |a * b - r1 * r2| ≤ (R1 + R2 + R1 * R2) * P + Q := by linarith
    have m4 : 2 * u * ((1 + R1) * (1 + R2) * P + Q) = 2 * u * ((1 + R1) * (1 + R2) * P) + 2 * u * Q := by
      ring
    linarith
  · rw [abs_mul]; exact hP

/-- A node or a product of ones: `n = 0` for the ones, exactly `1`. -/
def ONode (n : ℕ) (c : Binary64) (r : ℝ) : Prop :=
  (n = 0 ∧ Fin64 c ∧ val c = 1 ∧ r = 1) ∨ (1 ≤ n ∧ Node n c r)

theorem wOne_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact_mod_cast this

/-- An exact leaf. -/
theorem node_leaf {c : Binary64} (hc : Fin64 c) (h : |val c| ≤ 64) : Node 1 c (val c) := by
  refine ⟨hc, ?_, by simpa using h⟩
  rw [sub_self, abs_zero]
  have := relE_nonneg 1
  have : 0 ≤ absE 1 := by unfold absE; positivity
  positivity

theorem node_val_le {n : ℕ} {c : Binary64} {r : ℝ} (hn : n ≤ 64) (h : Node n c r) :
    |val c| ≤ 2 ^ (1023 : ℤ) := by
  obtain ⟨-, e, b⟩ := h
  have hR := relE_le_one hn
  have hA : absE n ≤ 1 := by
    unfold absE
    have : (2 : ℝ) ^ (11 * n) ≤ 2 ^ 704 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hη0 : 0 ≤ η := by unfold η; positivity
    have : η * 2 ^ (11 * n) ≤ η * 2 ^ 704 := mul_le_mul_of_nonneg_left this hη0
    have : η * (2 : ℝ) ^ 704 ≤ 1 := by unfold η; norm_num
    linarith
  have hb : |r| ≤ 2 ^ 384 := by
    have : (64 : ℝ) ^ n ≤ 64 ^ 64 := pow_le_pow_right₀ (by norm_num) hn
    have : (64 : ℝ) ^ 64 = 2 ^ 384 := by norm_num
    linarith
  have h1 : relE n * |r| ≤ |r| := by
    have := mul_le_mul_of_nonneg_right hR (abs_nonneg r); linarith only [this]
  have h2 : |val c| ≤ |r| + |val c - r| := by
    have := abs_sub_abs_le_abs_sub (val c) r; linarith only [this]
  have h3 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast
  have h4 : (2 : ℝ) ^ 384 + 2 ^ 384 + 1 ≤ 2 ^ (1023 : ℕ) := by norm_num
  linarith only [e, hA, hb, h1, h2]

private theorem mul_one_exact (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hbB : |val b| ≤ 2 ^ (1023 : ℤ)) (h1 : val a = 1) :
    Fin64 (mul64M m a b) ∧ val (mul64M m a b) = val b := by
  have := mulM_exact m ha hb (by rw [h1, one_mul]; exact hbB) (by rw [h1, one_mul]; exact onGrid_val hb)
  rwa [h1, one_mul] at this

private theorem mul_one_exact' (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (haB : |val a| ≤ 2 ^ (1023 : ℤ)) (h1 : val b = 1) :
    Fin64 (mul64M m a b) ∧ val (mul64M m a b) = val a := by
  have := mulM_exact m ha hb (by rw [h1, mul_one]; exact haB) (by rw [h1, mul_one]; exact onGrid_val ha)
  rwa [h1, mul_one] at this

private theorem onode_val_le {n : ℕ} {c : Binary64} {r : ℝ} (hn : n ≤ 64) (h : ONode n c r) :
    Fin64 c ∧ |val c| ≤ 2 ^ (1023 : ℤ) := by
  rcases h with ⟨-, f, v, -⟩ | ⟨-, N⟩
  · exact ⟨f, by rw [v]; norm_num⟩
  · exact ⟨N.1, node_val_le hn N⟩

theorem onode_mul (m : Mode) {n1 n2 : ℕ} (hn : n1 + n2 ≤ 64) {c1 c2 : Binary64} {r1 r2 : ℝ}
    (hc1 : ONode n1 c1 r1) (hc2 : ONode n2 c2 r2) :
    ONode (n1 + n2) (mul64M m c1 c2) (r1 * r2) := by
  obtain ⟨g2, g2B⟩ := onode_val_le (by omega) hc2
  rcases hc1 with ⟨rfl, f1, v1, rfl⟩ | ⟨h1, N1⟩
  · obtain ⟨f, v⟩ := mul_one_exact m f1 g2 g2B v1
    rw [zero_add, one_mul]
    rcases hc2 with ⟨rfl, f2, v2, rfl⟩ | ⟨h2, f2, e2, b2⟩
    · exact .inl ⟨rfl, f, v.trans v2, rfl⟩
    · exact .inr ⟨h2, f, by rwa [v], b2⟩
  · rcases hc2 with ⟨rfl, f2, v2, rfl⟩ | ⟨h2, N2⟩
    · obtain ⟨f, v⟩ := mul_one_exact' m N1.1 f2 (node_val_le (by omega) N1) v2
      rw [add_zero, mul_one]
      exact .inr ⟨h1, f, by rw [v]; exact N1.2.1, N1.2.2⟩
    · exact .inr ⟨by omega, node_mul m h1 h2 hn N1 N2⟩

/-- **The balanced product** of leaves that are ones or exact nodes (`f` the float, `g` the real,
`w` `0` for a one and `1` for a node), at most `64` nodes: an `ONode` of the number of nodes. -/
theorem treeP_err (m : Mode) {α : Type} (f : α → Binary64) (g : α → ℝ) (w : α → ℕ) :
    ∀ (d : ℕ) (l : List α), l.length ≤ 2 ^ d → (l.map w).sum ≤ 64 → (∀ p ∈ l, ONode (w p) (f p) (g p)) →
    ONode (l.map w).sum (treeP (mul64M m) (f64w wOne) d (l.map f)) (l.map g).prod
  | 0, [], _, _, _ => .inl ⟨rfl, wOne_spec.1, wOne_spec.2, rfl⟩
  | 0, [p], _, _, hl => by simpa [treeP] using hl p (by simp)
  | 0, _ :: _ :: _, hlen, _, _ => by simp at hlen
  | d + 1, l, hlen, h64, hl => by
    have ih := treeP_err m f g w d
    simp only [treeP, ← List.map_drop, ← List.map_take]
    have hsplit : l = l.take (2 ^ d) ++ l.drop (2 ^ d) := (List.take_append_drop _ _).symm
    have hprod : (l.map g).prod =
        ((l.take (2 ^ d)).map g).prod * ((l.drop (2 ^ d)).map g).prod := by
      conv_lhs => rw [hsplit]
      rw [List.map_append, List.prod_append]
    have hsum : (l.map w).sum = ((l.take (2 ^ d)).map w).sum + ((l.drop (2 ^ d)).map w).sum := by
      conv_lhs => rw [hsplit]
      rw [List.map_append, List.sum_append]
    have hLlen : (l.take (2 ^ d)).length ≤ 2 ^ d := List.length_take_le _ _
    have hlL : ∀ p ∈ l.take (2 ^ d), ONode (w p) (f p) (g p) := fun p hp => hl p (List.mem_of_mem_take hp)
    have hlR : ∀ p ∈ l.drop (2 ^ d), ONode (w p) (f p) (g p) := fun p hp => hl p (List.mem_of_mem_drop hp)
    have hRlen : (l.drop (2 ^ d)).length ≤ 2 ^ d := by
      rw [List.length_drop]; rw [pow_succ] at hlen; omega
    have nL := ih (l.take (2 ^ d)) hLlen (by omega) hlL
    have nR := ih (l.drop (2 ^ d)) hRlen (by omega) hlR
    have hle : ((l.take (2 ^ d)).map w).sum + ((l.drop (2 ^ d)).map w).sum ≤ 64 := by omega
    rw [hprod, hsum]
    cases hR : l.drop (2 ^ d) with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.prod_nil, add_zero, mul_one]
      exact nL
    | cons q r =>
      simp only [List.map_cons]
      rw [hR] at nR hle
      simpa only [List.map_cons] using onode_mul m hle nL nR

end Mathri.Tgamma
