/-
What the row kernels of `sinf`, `cosf`, `tanf` and their `π` variants share: the check of one table
entry `RN64(±P·sin(kπ/128))` in integers (`entOK`), and the error of one operation of the kernels.
-/
module

public import Mathri.Sin.F32.CR.RowData
public import Mathri.Sin.F32.CR.RowKernel
public import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.Sin.TableEncl
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## One entry -/

/-- One entry `w`, with `s` its sign (`true` for `-`): a normal word, or `0`, within `εc` of
`P·sin(kπ/128)` in magnitude, for a factor `P` between `fl` and `fh` in units of `2^-100`. -/
def entOK (w : ℕ) (s : Bool) (fl fh k : ℕ) : Bool :=
  if w = 0 then sinHi.getD k 0 == 0 && sinLo.getD k 0 == 0 else
    let v := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 895) * (1000 * 2 ^ 53)
    decide (w / 2 ^ 63 = if s then 1 else 0) && decide (895 ≤ w / 2 ^ 52 % 2048) &&
      decide (w / 2 ^ 52 % 2048 < 2047) &&
      decide ((1000 * 2 ^ 53 - 1001) * (fh * sinHi.getD k 0) ≤ v) &&
      decide (v ≤ (1000 * 2 ^ 53 + 1001) * (fl * sinLo.getD k 0))

theorem sin_bounds {k : ℕ} (hk : k < 65) :
    ((sinLo.getD k 0 : ℕ) : ℝ) / 2 ^ 80 ≤ Real.sin (k * Real.pi / 128) ∧
      Real.sin (k * Real.pi / 128) ≤ ((sinHi.getD k 0 : ℕ) : ℝ) / 2 ^ 80 := by
  have h : ∀ k < 65, ((sinLo.getD k 0 : ℕ) : ℚ) / 2 ^ 80 ≤ TableEncl.sLo.getD k 0 ∧
      TableEncl.sHi.getD k 0 ≤ ((sinHi.getD k 0 : ℕ) : ℚ) / 2 ^ 80 := by decide +kernel
  obtain ⟨e1, e2⟩ := TableEncl.encl k hk
  have h1 := (Rat.cast_le (K := ℝ)).2 (h k hk).1
  have h2 := (Rat.cast_le (K := ℝ)).2 (h k hk).2
  push_cast at h1 h2
  exact ⟨h1.trans e1, e2.trans h2⟩

theorem entOK_spec {w : ℕ} {s : Bool} {fl fh k : ℕ} {P : ℝ} (hw : w < 2 ^ 64) (hk : k < 65)
    (p1 : (fl : ℝ) / 2 ^ 100 ≤ P) (p2 : P ≤ (fh : ℝ) / 2 ^ 100) (h : entOK w s fl fh k = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits w : Binary64) -
        (if s then -1 else 1) * (P * Real.sin (k * Real.pi / 128))| ≤
          εc * |(if s then -1 else 1) * (P * Real.sin (k * Real.pi / 128))| := by
  obtain ⟨s1, s2⟩ := sin_bounds hk
  unfold entOK at h
  by_cases h0 : w = 0
  · rw [ite_eq_left h0] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Nat.cast_zero, zero_div] at s2
    rw [h.2, Nat.cast_zero, zero_div] at s1
    have e : Real.sin (k * Real.pi / 128) = 0 := by
      exact le_antisymm s2 s1
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [h0, e, v]
    exact ⟨f, by simp⟩
  · rw [ite_eq_right h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hs, hE⟩, hE'⟩, h1⟩, h2⟩ := h
    have hwe : w = (if s then 2 ^ 63 else 0) + w / 2 ^ 52 % 2048 * 2 ^ 52 + w % 2 ^ 52 := by
      clear h1 h2 s1 s2 p1 p2
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hs ⊢ <;> omega
    obtain ⟨f, v⟩ := val_ofNatBits_normal s (w / 2 ^ 52 % 2048) (w % 2 ^ 52) (by omega) hE'
      (Nat.mod_lt _ (by positivity))
    rw [← hwe] at f v
    refine ⟨f, ?_⟩
    rw [v]
    generalize w / 2 ^ 52 % 2048 = E at *
    generalize 2 ^ 52 + w % 2 ^ 52 = M at *
    obtain ⟨n, rfl⟩ : ∃ n, E = 895 + n := ⟨E - 895, by omega⟩
    rw [Nat.add_sub_cancel_left] at h1 h2
    have hz : (2 : ℝ) ^ (((895 + n : ℕ) : ℤ) - 1075) = 2 ^ n / 2 ^ 180 := by
      rw [show ((895 + n : ℕ) : ℤ) - 1075 = (n : ℤ) - (180 : ℕ) by push_cast; ring,
        zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [hz]
    have h1' := (Nat.cast_le (α := ℝ)).2 h1
    have h2' := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h1' h2'
    have s0 : (0 : ℝ) ≤ ((sinLo.getD k 0 : ℕ) : ℝ) / 2 ^ 80 := by positivity
    have p0 : (0 : ℝ) ≤ P := le_trans (by positivity) p1
    have l1 := mul_le_mul p1 s1 s0 p0
    have l2 := mul_le_mul p2 s2 (s0.trans s1) (p0.trans p2)
    have hX0 := mul_nonneg p0 (s0.trans s1)
    set X := P * Real.sin (k * Real.pi / 128)
    have hεc : ((εc : ℚ) : ℝ) = 1001 / 1000 / 2 ^ 53 := by norm_num [εc]
    have hsa : |(if s then -1 else 1 : ℝ)| = 1 := by cases s <;> simp
    rw [mul_assoc, ← mul_sub, abs_mul, abs_mul, hsa, one_mul, one_mul, abs_of_nonneg hX0, hεc, abs_le]
    generalize ((sinLo.getD k 0 : ℕ) : ℝ) = a at *
    generalize ((sinHi.getD k 0 : ℕ) : ℝ) = b at *
    generalize (fl : ℝ) = c at *
    generalize (fh : ℝ) = d at *
    rw [show (M : ℝ) * (2 ^ n / 2 ^ 180) = M * 2 ^ n / 2 ^ 180 by ring]
    rw [show c / 2 ^ 100 * (a / 2 ^ 80) = c * a / 2 ^ 180 by ring] at l1
    rw [show d / 2 ^ 100 * (b / 2 ^ 80) = d * b / 2 ^ 180 by ring] at l2
    generalize (M : ℝ) * 2 ^ n = V at *
    generalize c * a = A at *
    generalize d * b = B at *
    constructor <;> linarith only [h1', h2', l1, l2]

/-- A check of every entry of a table, with its index counted from `n`. -/
def allOK (chk : ℕ → ℕ → Bool) : List (BitVec 64) → ℕ → Bool
  | [], _ => true
  | w :: l, n => chk w.toNat n && allOK chk l (n + 1)

theorem allOK_spec {chk : ℕ → ℕ → Bool} {l : List (BitVec 64)} {n : ℕ}
    (h : allOK chk l n = true) {i : ℕ} (hi : i < l.length) :
    chk (l.getD i 0).toNat (n + i) = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons w l ih =>
    simp only [allOK, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getD_cons_succ, show n + (i + 1) = n + 1 + i by omega]
      exact ih h.2 (by simpa using hi)

theorem pi_bounds {i : ℕ} (hi : i < 8) :
    ((piLo.getD i 0 : ℕ) : ℝ) / 2 ^ 100 ≤ Real.pi ^ i / i.factorial ∧
      Real.pi ^ i / i.factorial ≤ ((piHi.getD i 0 : ℕ) : ℝ) / 2 ^ 100 := by
  have h : ∀ i < 8, ((piLo.getD i 0 : ℕ) : ℚ) / 2 ^ 100 ≤ Mathri.Real.piLo96 ^ i / i.factorial ∧
      Mathri.Real.piHi96 ^ i / i.factorial ≤ ((piHi.getD i 0 : ℕ) : ℚ) / 2 ^ 100 := by
    decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).2 (h i hi).1
  have h2 := (Rat.cast_le (K := ℝ)).2 (h i hi).2
  push_cast at h1 h2
  have p0 : (0 : ℝ) ≤ Mathri.Real.piLo96 := by norm_num [Mathri.Real.piLo96]
  have hfac : (0 : ℝ) ≤ (i.factorial : ℝ) := by positivity
  exact ⟨h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ p0 Mathri.Real.piLo96_le i) hfac),
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ Real.pi_pos.le Mathri.Real.le_piHi96 i) hfac).trans
      h2⟩

/-! ## One operation -/

theorem fma_step {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    {k : ℕ} (hk : k ≤ 100)
    (ma : |val a| ≤ 2 ^ k) (mb : |val b| ≤ 1) (mc : |val c| ≤ 2 ^ k) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ |val (ExecFloat.Binary.fma a b c)| ≤ 2 ^ (k + 2) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 53 * |val a * val b + val c| + η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hs : |val a * val b + val c| ≤ 2 ^ (k + 1) := by
    have h1 := abs_add_le (val a * val b) (val c)
    have h2 : |val a * val b| ≤ 2 ^ k := by
      rw [abs_mul]; exact (mul_le_mul ma mb (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
    rw [pow_succ]
    linarith only [h1, h2, mc]
  have hf := fma_fin ha hb hc (hs.trans (by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)))
  have he : |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 53 * |val a * val b + val c| + η := by
    rw [fma_val hf, ← hu]; exact roundAt_err _
  refine ⟨hf, ?_, he⟩
  have h3 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c)
  have hη : η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h4 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  rw [pow_succ] at hs
  rw [pow_add]
  linarith only [h3, he, hs, hη, h4]

theorem mul_step {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (ma : |val a| ≤ 1 / 100)
    (mb : |val b| ≤ 1 / 100) :
    Fin64 (a * b) ∧ |val (a * b)| ≤ 1 / 100 ∧
      |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + η := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hs : |val a * val b| ≤ 1 / 10000 := by
    rw [abs_mul]; exact (mul_le_mul ma mb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hf := mul_fin ha hb (hs.trans (by
    exact le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))))
  have he : |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + η := by
    rw [mul_val hf, ← hu]; exact roundAt_err _
  refine ⟨hf, ?_, he⟩
  have h3 := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
  have hη : η ≤ 1 / 1024 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -10)).trans (by norm_num)
  linarith only [h3, he, hs, hη]

end Mathri.Sin.Row
