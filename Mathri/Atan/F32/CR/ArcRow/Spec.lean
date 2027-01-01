/-
The rounding of `Mathri.Atan.ArcRow.model` on `2^-6 ≤ |x| < 1` (`asin_isRound`, `acos_isRound`), from
the checks of the rows and an axiom on the 25-bit grid, in every rounding mode: an input that the axiom lists is checked by
evaluation (`nearAsin`, `nearAcos`), and any other has room for the error in its cell.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Red
public import Mathri.F32.CellPoly
public import Mathri.F32.CellSign
public import Mathri.F32.CellNeg
public import Mathri.F32.Dual
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Interval
import Mathri.F32.Sign
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)
open Mathri.Atan.Row (abs32 mag64 word_ext)

/-- The word of the binary64 of the binary32 of the word `u`. -/
def word64Of (u : ℕ) : BitVec 64 :=
  BitVec.ofNat 64 (mag64 (u % 2 ^ 31) + if u < 2 ^ 31 then 0 else 2 ^ 63)

def nearAsin (m : Mode) (T : List (BitVec 64)) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 < 0x3c800000) || decide (0x3f800000 ≤ p.1) ||
    [p.1, p.1 + 2 ^ 31].all fun u =>
      cpInCellS (decide (2 ^ 31 ≤ u)) p.2 (kerM m T none (BitVec.ofNat 32 p.1) (word64Of u))

def nearAcos (m : Mode) (T : List (BitVec 64)) (H : ℕ) (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (p.1 % 2 ^ 31 < 0x3c800000) || decide (0x3f800000 ≤ p.1 % 2 ^ 31) ||
    cpInCell p.2 (kerM m T (some H) (BitVec.ofNat 32 (p.1 % 2 ^ 31)) (word64Of p.1))

/-- The magnitude `w` as a binary32. -/
theorem abs32_word {w : ℕ} (hw0 : 0x3c800000 ≤ w) (hw1 : w < 0x3f800000) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = abs32 w ∧
      ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w := by
  have e : w = (if (false : Bool) then 2 ^ 31 else 0) + w / 2 ^ 23 * 2 ^ 23 + w % 2 ^ 23 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
  obtain ⟨hf, hv⟩ := F32.val32_ofNatBits_normal false (w / 2 ^ 23) (w % 2 ^ 23) (by omega)
    (by omega) (Nat.mod_lt _ (by norm_num))
  rw [← e] at hf hv
  refine ⟨hf, ?_, F32.bits_lt32 w (by omega)⟩
  rw [hv, abs32]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]

theorem range_iff (aw : BitVec 32) : (aw - 0x3c800000#32).toNat < (0x03000000#32).toNat ↔
    0x3c800000 ≤ aw.toNat ∧ aw.toNat < 0x3f800000 := by bv_omega

/-- Off the range of the rows the result is that of the rest. -/
theorem model_rest (m : Mode) (T : List (BitVec 64)) (H : Option ℕ) (slow : Binary32 → Binary32) {x : Binary32}
    (h : ¬ (0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)) : model m T H slow x = slow x := by
  unfold model
  dsimp only
  rw [ite_eq_right (fun hc => h (by have := (range_iff _).1 hc; rwa [F32.ax_toNat] at this))]

/-- The word of the binary64 of an input of the fast path. -/
theorem fast_word {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    word64 (extF x) = word64Of (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨-, hm, hs⟩ := word_ext hx rfl (by omega)
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  rw [hu] at hw0 hw1 hm hs ⊢
  have h64 := toNatBits_lt64 (extF x)
  have hml : mag64 (u % 2 ^ 31) < 2 ^ 63 := by unfold mag64; omega
  have e : (word64Of u).toNat = mag64 (u % 2 ^ 31) + if u < 2 ^ 31 then 0 else 2 ^ 63 := by
    unfold word64Of
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; split_ifs <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [e, word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  split_ifs with h
  · have := hs.2 h; omega
  · have := mt hs.1 h; omega

/-- An input of the fast path: its result, and the values it stands for. -/
theorem fast_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) (T : List (BitVec 64)) (H : Option ℕ)
    (slow : Binary32 → Binary32) :
    model m T H slow x = rndM m (kerM m T H (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31))
        (word64Of (ExecFloat.Binary.toNatBits x))) ∧
      (word64Of (ExecFloat.Binary.toNatBits x)).toNat % 2 ^ 63 =
        mag64 (ExecFloat.Binary.toNatBits x % 2 ^ 31) ∧
      F32.val x = (if (word64Of (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 then 1 else -1) *
        abs32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
  obtain ⟨hv, hm, hs⟩ := word_ext hx rfl (by omega)
  have hsx := F32.val_word_sign x hx
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  rw [hu] at hw0 hw1 hv hm hs hsx ⊢
  have hml : mag64 (u % 2 ^ 31) < 2 ^ 63 := by unfold mag64; omega
  have h64 := toNatBits_lt64 (extF x)
  have e : (word64Of u).toNat = mag64 (u % 2 ^ 31) + if u < 2 ^ 31 then 0 else 2 ^ 63 := by
    unfold word64Of
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; split_ifs <;> omega
  have eW : word64 (extF x) = word64Of u := by
    have := fast_word hx (by rw [hu]; exact hw0) (by rw [hu]; exact hw1)
    rwa [hu] at this
  have haw : (wordOf x &&& 0x7fffffff#32) = BitVec.ofNat 32 (u % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.ax_toNat, hu, BitVec.toNat_ofNat]; omega
  refine ⟨?_, by rw [e]; split_ifs <;> omega, ?_⟩
  · unfold model
    dsimp only
    rw [ite_eq_left ((range_iff _).2 (by rw [F32.ax_toNat, hu]; exact ⟨hw0, hw1⟩)), haw, extM_eq m hx, eW]
  · by_cases h : u < 2 ^ 31
    · have c : (word64Of u).toNat < 2 ^ 63 := by rw [e, ite_eq_left h, Nat.add_zero]; exact hml
      have h0 := hsx.1 h
      rw [ite_eq_left c, one_mul, ← hv]; exact (abs_of_nonneg h0).symm
    · have c : ¬ (word64Of u).toNat < 2 ^ 63 := by
        rw [e, ite_eq_right h]; exact not_lt.2 (Nat.le_add_left _ _)
      have h0 := hsx.2.1 (not_lt.1 h)
      rw [ite_eq_right c, ← hv, neg_one_mul]; exact (neg_eq_iff_eq_neg.2 (abs_of_nonpos h0)).symm

/-- A result near a value of an ordinary size rounds as it does, when both are in one cell. -/
theorem isRound_of_near (m : Mode) {M : ℕ} (hM : 1 ≤ M) {y : Binary64} (fy : Fin64 y) {F : ℝ}
    (hF : F ≠ 0) (hF4 : |F| ≤ 4) (hy : |val y - F| ≤ 1 / 2 ^ M * |F|)
    (hc : (∃ n : ℕ, F32.g25 n < |val y| ∧ |val y| < F32.g25 (n + 1) ∧ F32.g25 n < |F| ∧ |F| < F32.g25 (n + 1)) ∨
      ∃ n : ℕ, F32.g25 n < |F| - 1 / 2 ^ M * |F| ∧ |F| + 1 / 2 ^ M * |F| < F32.g25 (n + 1)) :
    F32.IsRound m F (rndM m y) := by
  have h0 := abs_pos.2 hF
  have g : (1 : ℝ) / 2 ^ M ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
      _ ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  have g' := mul_le_mul_of_nonneg_right g h0.le
  have gp : 0 < 1 / 2 ^ M * |F| := by positivity
  obtain ⟨a, b⟩ := abs_le.1 hy
  have t1 := abs_sub_abs_le_abs_sub (val y) F
  have t2 := abs_sub_abs_le_abs_sub F (val y)
  rw [abs_sub_comm F] at t2
  have hy0 : val y ≠ 0 := by
    intro h; have := hy; rw [h, zero_sub, abs_neg] at this; linarith only [this, g', h0]
  have hs : val y < 0 ↔ F < 0 := by
    rcases lt_or_gt_of_ne hF with h | h
    · rw [abs_of_neg h] at b g'
      exact iff_of_true (by linarith only [b, g', h]) h
    · rw [abs_of_pos h] at a g'
      exact iff_of_false (by linarith only [a, g', h]) (by linarith only [h])
  have hmax : |val y| ≤ F32.maxR := by
    have : (8 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [t1, hy, g', hF4, this]
  rcases hc with ⟨n, y1, y2, a1, a2⟩ | ⟨n, a1, a2⟩
  · exact F32.isRound_of_cell_signed m n fy hy0 hs hmax y1 y2 a1 a2
  · exact F32.isRound_of_cell_signed m n fy hy0 hs hmax (by linarith only [t2, hy, a1])
      (by linarith only [t1, hy, a2]) (by linarith only [a1, gp]) (by linarith only [a2, gp])

/-- What a cell axiom says of `F` at a word. -/
def AxCell (M : ℕ) (near : List (ℕ × ℕ)) (w : ℕ) (F : ℝ) : Prop :=
  match near.lookup w with
  | some n => F32.g25 n < F ∧ F < F32.g25 (n + 1)
  | none => ∃ n : ℕ, F32.g25 n < F - 1 / 2 ^ M * F ∧ F + 1 / 2 ^ M * F < F32.g25 (n + 1)

section

variable {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) (hκ : 0 < κ) (hM : 1 ≤ φ.M) {T : List (BitVec 64)}
  {Xs : List Cert} (h : ∀ i < 96, rowOK φ T Xs i = true) {near : List (ℕ × ℕ)}
  (slow : Binary32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
  (hw0 : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
  (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
include hφ hκ hM h hx hw0 hw1

/-- **The arcsine.** -/
theorem asin_isRound (m : Mode) (hN : nearAsin m T near = true)
    (hax : AxCell φ.M near (ExecFloat.Binary.toNatBits x % 2 ^ 31)
      (κ * arcsin (abs32 (ExecFloat.Binary.toNatBits x % 2 ^ 31)))) :
    F32.IsRound m (κ * arcsin (F32.val x)) (model m T none slow x) := by
  obtain ⟨hr, hm, hv⟩ := fast_spec m hx hw0 hw1 T none slow
  rw [hr]
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  have hu32 : u < 2 ^ 32 := hu ▸ F32.bits32_lt x
  rw [hu] at hw0 hw1 hm hv hax ⊢
  have ew : (BitVec.ofNat 32 (u % 2 ^ 31)).toNat = u % 2 ^ 31 := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨fy, hy⟩, -⟩ := ker_accM m hφ h (aw := BitVec.ofNat 32 (u % 2 ^ 31)) (by rw [ew]; exact hw0)
    (by rw [ew]; exact hw1) (W := word64Of u) (by rw [ew]; exact hm) (X := F32.val x) (by rw [ew]; exact hv)
  obtain ⟨-, -, -, -, -, hl, -⟩ := arg_spec hw0 hw1
  have hA : 0 < arcsin (abs32 (u % 2 ^ 31)) := Real.arcsin_pos.2 (lt_of_lt_of_le (by norm_num) hl)
  have hF : |κ * arcsin (F32.val x)| = κ * arcsin (abs32 (u % 2 ^ 31)) := by
    rw [hv]
    split_ifs
    · rw [one_mul, abs_of_pos (mul_pos hκ hA)]
    · rw [neg_one_mul, Real.arcsin_neg, mul_neg, abs_neg, abs_of_pos (mul_pos hκ hA)]
  have hF4 : κ * arcsin (abs32 (u % 2 ^ 31)) ≤ 4 := by
    have h2 : π / 2 ≤ 2 := by have := Real.pi_le_four; linarith only [this]
    calc _ ≤ 1 * 2 := mul_le_mul hφ.le_one ((Real.arcsin_le_pi_div_two _).trans h2) hA.le zero_le_one
      _ ≤ 4 := by norm_num
  refine isRound_of_near m hM fy (abs_pos.1 (by rw [hF]; exact mul_pos hκ hA)) (by rw [hF]; exact hF4) hy ?_
  rw [hF]
  unfold AxCell at hax
  cases hl : near.lookup (u % 2 ^ 31) with
  | none => rw [hl] at hax; exact .inr hax
  | some n =>
    rw [hl] at hax
    left
    have h1 := List.all_eq_true.1 hN _ (mem_of_lookup hl)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    have h2 := List.all_eq_true.1 (h1.resolve_left (by omega)) u (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have h3 := cpInCellS_spec h2
    exact ⟨n, h3.2.2.1, h3.2.2.2.1, hax.1, hax.2⟩

/-- **The arccosine.** -/
theorem acos_isRound (m : Mode) (hN : nearAcos m T φ.H near = true)
    (hax : AxCell φ.M near (ExecFloat.Binary.toNatBits x) (κ * arccos (F32.val x))) :
    F32.IsRound m (κ * arccos (F32.val x)) (model m T (some φ.H) slow x) := by
  obtain ⟨hr, hm, hv⟩ := fast_spec m hx hw0 hw1 T (some φ.H) slow
  rw [hr]
  obtain ⟨u, hu⟩ : ∃ u, ExecFloat.Binary.toNatBits x = u := ⟨_, rfl⟩
  rw [hu] at hw0 hw1 hm hv hax ⊢
  have ew : (BitVec.ofNat 32 (u % 2 ^ 31)).toNat = u % 2 ^ 31 := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨-, fy, hy⟩ := ker_accM m hφ h (aw := BitVec.ofNat 32 (u % 2 ^ 31)) (by rw [ew]; exact hw0)
    (by rw [ew]; exact hw1) (W := word64Of u) (by rw [ew]; exact hm) (X := F32.val x) (by rw [ew]; exact hv)
  obtain ⟨-, -, -, -, -, hl, hl1⟩ := arg_spec hw0 hw1
  have hx1 : F32.val x < 1 := by
    have l1 : abs32 (u % 2 ^ 31) < 1 := lt_of_le_of_lt hl1 (by norm_num)
    have l0 : 0 < abs32 (u % 2 ^ 31) := lt_of_lt_of_le (by norm_num) hl
    rw [hv]
    generalize abs32 (u % 2 ^ 31) = a at l0 l1
    split_ifs <;> linarith only [l0, l1]
  have hA : 0 < κ * arccos (F32.val x) := mul_pos hκ (Real.arccos_pos.2 hx1)
  have hF4 : κ * arccos (F32.val x) ≤ 4 := by
    calc _ ≤ 1 * 4 := mul_le_mul hφ.le_one ((Real.arccos_le_pi _).trans Real.pi_le_four)
          (Real.arccos_nonneg _) zero_le_one
      _ = 4 := one_mul _
  refine isRound_of_near m hM fy hA.ne' (by rw [abs_of_pos hA]; exact hF4) hy ?_
  rw [abs_of_pos hA]
  unfold AxCell at hax
  cases hl : near.lookup u with
  | none => rw [hl] at hax; exact .inr hax
  | some n =>
    rw [hl] at hax
    left
    have h1 := List.all_eq_true.1 hN _ (mem_of_lookup hl)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    have h3 := cpInCell_spec (h1.resolve_left (by omega))
    have h0 : 0 < val (kerM m T (some φ.H) (BitVec.ofNat 32 (u % 2 ^ 31)) (word64Of u)) :=
      (g25_nonneg n).trans_lt h3.2.1
    exact ⟨n, by rw [abs_of_pos h0]; exact h3.2.1, by rw [abs_of_pos h0]; exact h3.2.2.1, hax.1, hax.2⟩

end

/-- A finite input off `(-1, 1)` or tiny, `±∞` and NaN are not on the fast path; an input of the fast
path is a nonzero number of `(-1, 1)`. -/
theorem fast_range {x : Binary32} (h : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ 1 / 2 ^ 6 ≤ |F32.val x| ∧ |F32.val x| < 1 := by
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨hv, -, -⟩ := word_ext hx rfl (by omega)
  obtain ⟨-, -, -, -, -, hl, hu⟩ := arg_spec h.1 h.2
  rw [← hv] at hl hu
  exact ⟨hx, (abs_pos.1 (lt_of_lt_of_le (by norm_num) hl)), hl, lt_of_le_of_lt hu (by norm_num)⟩

end Mathri.Atan.ArcRow
