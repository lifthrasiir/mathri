/-
`Mathri.Atan2.Row.model` is `RN(κ·atan2(y, x))` wherever it does not run the slow path
(`model_cases`), with no axiom: the rounding test covers the error of the kernel. The special
values are those of the slow path (`ends_of_slow`).
-/
module

public import Mathri.Atan2.F32.CR.Row.Red
public import Mathri.Atan2.Spec
import Mathri.Atan2.F32.CR.Row.Gate
import Mathri.F64.Word
import Mathri.Atan2.F32.Spec
public import Mathri.Atan2.F32.Kernel
import Mathri.Atan.F32.AsinKer
import Mathri.F32.Class
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ofW wordOf wordAbs32)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-! ## The rows of the signs -/

/-- The words `C, g` for `y < 0`, `x < 0`, `|y| > |x|` (the last varies fastest), with `h` the
rounding of `κ·π/2`. -/
def octsOK (O : List (BitVec 64)) (h : ℚ) : Bool :=
  (List.range 8).all fun j =>
    let s : ℚ := if j / 4 = 1 then -1 else 1
    let b : ℚ := if j % 2 = 1 then h else if j / 2 % 2 = 1 then 2 * h else 0
    let g : ℚ := if j % 4 = 1 ∨ j % 4 = 2 then -1 else 1
    decodes (O.getD (2 * j) 0).toNat (s * b) && decodes (O.getD (2 * j + 1) 0).toNat (s * g)

/-- What the checks of the tables give. -/
structure TabOK (K : Tab) (κ : ℝ) : Prop where
  poly : PolyOK K κ
  rows : ∀ i < 401, RowOK κ i (f64w (K.T.getD (2 * i) 0).toNat) (f64w (K.T.getD (2 * i + 1) 0).toNat)
  oct : ∃ h : ℚ, octsOK K.O h = true ∧ |(h : ℝ) - κ * (Real.pi / 2)| ≤ 1 / 2 ^ 53 * (κ * (Real.pi / 2))

theorem at2_eq (T : List (BitVec 64)) {i : BitVec 32} (hi : i.toNat < 2 ^ 9) :
    at2 T i 0 = f64w (T.getD (2 * i.toNat) 0).toNat ∧
      at2 T i 1 = f64w (T.getD (2 * i.toNat + 1) 0).toNat := by
  have e : ∀ k < 2, ((i <<< 1) ||| BitVec.ofNat 32 k).toNat = 2 * i.toNat + k := fun k hk => by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), show i.toNat * 2 ^ 1 = 2 ^ 1 * i.toNat by ring,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  unfold at2
  rw [e 0 (by norm_num), e 1 (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- The numbers of a row of the signs: `C₀ = s·n·κ·π/2`, `g = s·g'`. -/
private theorem oct_real {κ h s g' : ℝ} {n : ℝ} (hκ : 0 < κ) (hs : s = 1 ∨ s = -1)
    (hn : (n = 0 ∧ g' = 1) ∨ (n = 1 ∧ (g' = 1 ∨ g' = -1)) ∨ (n = 2 ∧ g' = -1)) (h4 : |h| ≤ 2)
    (hh : |h - κ * (Real.pi / 2)| ≤ 1 / 2 ^ 53 * (κ * (Real.pi / 2))) :
    |s * g'| = 1 ∧ |s * (n * h)| ≤ 4 ∧
      |s * (n * h) - s * (n * (κ * (Real.pi / 2)))| ≤ 1 / 2 ^ 53 * |s * (n * (κ * (Real.pi / 2)))| ∧
      |s * (n * (κ * (Real.pi / 2)))| ≤ κ * Real.pi ∧
      ∀ A : ℝ, A ≤ Real.pi / 4 → 0 ≤ A →
        |s * (n * (κ * (Real.pi / 2)))| ≤ 2 * |s * (n * (κ * (Real.pi / 2))) + s * g' * (κ * A)| ∧
        κ * A ≤ |s * (n * (κ * (Real.pi / 2))) + s * g' * (κ * A)| ∧
        (s * (n * (κ * (Real.pi / 2))) = 0 ∨
          κ * (Real.pi / 2) / 2 ≤ |s * (n * (κ * (Real.pi / 2))) + s * g' * (κ * A)|) := by
  have hp := Real.pi_pos
  have hP : 0 < κ * (Real.pi / 2) := by positivity
  have s1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  have g1 : |g'| = 1 := by rcases hn with h | ⟨-, h | h⟩ | h <;> simp [h]
  have n0 : 0 ≤ n := by rcases hn with h | h | h <;> rw [h.1] <;> norm_num
  have n2 : n ≤ 2 := by rcases hn with h | h | h <;> rw [h.1] <;> norm_num
  have e0 : |s * (n * (κ * (Real.pi / 2)))| = n * (κ * (Real.pi / 2)) := by
    rw [abs_mul, s1, one_mul, abs_of_nonneg (mul_nonneg n0 hP.le)]
  refine ⟨by rw [abs_mul, s1, g1, one_mul], ?_, ?_, ?_, ?_⟩
  · rw [abs_mul, s1, one_mul, abs_mul, abs_of_nonneg n0]
    exact (mul_le_mul n2 h4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [e0, show s * (n * h) - s * (n * (κ * (Real.pi / 2))) = s * (n * (h - κ * (Real.pi / 2))) by ring,
      abs_mul, s1, one_mul, abs_mul, abs_of_nonneg n0]
    have := mul_le_mul_of_nonneg_left hh n0; linarith only [this]
  · rw [e0]; have := mul_le_mul_of_nonneg_right n2 hP.le; linarith only [this]
  · intro A hA hA0
    have hκA : κ * A ≤ κ * (Real.pi / 2) / 2 := by
      have := mul_le_mul_of_nonneg_left hA hκ.le; linarith only [this]
    have hκA0 := mul_nonneg hκ.le hA0
    have e1 : |s * (n * (κ * (Real.pi / 2))) + s * g' * (κ * A)| =
        n * (κ * (Real.pi / 2)) + g' * (κ * A) := by
      rw [show s * (n * (κ * (Real.pi / 2))) + s * g' * (κ * A) =
        s * (n * (κ * (Real.pi / 2)) + g' * (κ * A)) by ring, abs_mul, s1, one_mul, abs_of_nonneg]
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
        linarith only [hκA, hκA0, hP]
    rw [e0, e1]
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · refine ⟨?_, ?_, .inl (by ring)⟩ <;> linarith only [hκA, hκA0, hP]
    all_goals refine ⟨?_, ?_, .inr ?_⟩ <;> linarith only [hκA, hκA0, hP]

/-- The row `C, g` as numbers: `C ≈ C₀` and `C₀ + g·κ·arctan Q` is `±κ·G`. -/
theorem oct_spec {K : Tab} {κ : ℝ} (hK : TabOK K κ) (uy ux : BitVec 32) (inv : Bool) :
    ∃ C₀ : ℝ, Fin64 (at2 K.O (octW uy ux inv) 0) ∧ Fin64 (at2 K.O (octW uy ux inv) 1) ∧
      |val (at2 K.O (octW uy ux inv) 1)| = 1 ∧ |val (at2 K.O (octW uy ux inv) 0)| ≤ 4 ∧
      |val (at2 K.O (octW uy ux inv) 0) - C₀| ≤ 1 / 2 ^ 53 * |C₀| ∧ |C₀| ≤ κ * Real.pi ∧
      (∀ A : ℝ, A ≤ Real.pi / 4 → 0 ≤ A → |C₀| ≤ 2 * |C₀ + val (at2 K.O (octW uy ux inv) 1) * (κ * A)| ∧
        κ * A ≤ |C₀ + val (at2 K.O (octW uy ux inv) 1) * (κ * A)| ∧
        (C₀ = 0 ∨ κ * (Real.pi / 2) / 2 ≤ |C₀ + val (at2 K.O (octW uy ux inv) 1) * (κ * A)|)) ∧
      (∀ Q : ℝ, C₀ + val (at2 K.O (octW uy ux inv) 1) * (κ * Real.arctan Q) =
        (if uy.toNat < 2 ^ 31 then 1 else -1) * (κ * a2fG (decide (ux.toNat < 2 ^ 31)) inv Q)) ∧
      ∃ n : ℤ, C₀ = n * (κ * (Real.pi / 2)) := by
  obtain ⟨h, ho, hh⟩ := hK.oct
  have hκ : 0 < κ := by linarith only [hK.poly.pos]
  have hκ1 := hK.poly.le
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_four
  obtain ⟨e0, e1⟩ := at2_eq K.O (i := octW uy ux inv) ((octW_lt uy ux inv).trans (by norm_num))
  rw [e0, e1]
  have hj : (octW uy ux inv).toNat = (if uy.toNat < 2 ^ 31 then 0 else 4) +
      ((if ux.toNat < 2 ^ 31 then 0 else 2) + (if inv then 1 else 0)) := by
    unfold octW
    have a1 : (uy >>> 31) = if uy.toNat < 2 ^ 31 then 0#32 else 1#32 := by split_ifs <;> bv_omega
    have a2 : (ux >>> 31) = if ux.toNat < 2 ^ 31 then 0#32 else 1#32 := by split_ifs <;> bv_omega
    rw [a1, a2]
    split_ifs <;> decide
  simp only [octsOK, List.all_eq_true, Bool.and_eq_true] at ho
  obtain ⟨d0, d1⟩ := ho (octW uy ux inv).toNat (List.mem_range.2 (octW_lt uy ux inv))
  obtain ⟨f0, v0⟩ := of_decodes d0
  obtain ⟨f1, v1⟩ := of_decodes d1
  have hP : 0 < κ * (Real.pi / 2) := by positivity
  have h4 : |(h : ℝ)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (h : ℝ) (κ * (Real.pi / 2))
    rw [abs_of_pos hP] at this
    have h2 : κ * (Real.pi / 2) ≤ 1 * (Real.pi / 2) := mul_le_mul_of_nonneg_right hκ1 (by positivity)
    have h3 := Real.pi_lt_d2
    linarith only [this, h2, h3, hh]
  clear d0 d1 ho e0 e1
  have key : ∀ {C g n g' s : ℝ} {xp : Bool} (_ : s = 1 ∨ s = -1)
      (_ : (n = 0 ∧ g' = 1) ∨ (n = 1 ∧ (g' = 1 ∨ g' = -1)) ∨ (n = 2 ∧ g' = -1))
      (_ : C = s * (n * h)) (_ : g = s * g')
      (_ : ∀ Q, a2fG xp inv Q = n * (Real.pi / 2) + g' * Real.arctan Q),
      ∃ C₀ : ℝ, |g| = 1 ∧ |C| ≤ 4 ∧ |C - C₀| ≤ 1 / 2 ^ 53 * |C₀| ∧ |C₀| ≤ κ * Real.pi ∧
        (∀ A : ℝ, A ≤ Real.pi / 4 → 0 ≤ A → |C₀| ≤ 2 * |C₀ + g * (κ * A)| ∧
          κ * A ≤ |C₀ + g * (κ * A)| ∧ (C₀ = 0 ∨ κ * (Real.pi / 2) / 2 ≤ |C₀ + g * (κ * A)|)) ∧
        (∀ Q : ℝ, C₀ + g * (κ * Real.arctan Q) = s * (κ * a2fG xp inv Q)) ∧
        ∃ n : ℤ, C₀ = n * (κ * (Real.pi / 2)) :=
    fun {C g n g' s xp} hs hn hC hg hG => by
      obtain ⟨r1, r2, r3, r4, r5⟩ := oct_real hκ hs hn h4 hh
      refine ⟨s * (n * (κ * (Real.pi / 2))), by rw [hg]; exact r1, by rw [hC]; exact r2,
        by rw [hC]; exact r3, r4, by rw [hg]; exact r5, fun Q => ?_, ?_⟩
      · rw [hG, hg]; ring
      · rcases hs with h | h <;> rcases hn with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h, h1]
        · exact ⟨0, by push_cast; ring⟩
        · exact ⟨1, by push_cast; ring⟩
        · exact ⟨2, by push_cast; ring⟩
        · exact ⟨0, by push_cast; ring⟩
        · exact ⟨-1, by push_cast; ring⟩
        · exact ⟨-2, by push_cast; ring⟩
  suffices H : ∃ n g' s : ℝ, (s = 1 ∨ s = -1) ∧
      ((n = 0 ∧ g' = 1) ∨ (n = 1 ∧ (g' = 1 ∨ g' = -1)) ∨ (n = 2 ∧ g' = -1)) ∧
      val (f64w (K.O.getD (2 * (octW uy ux inv).toNat) 0).toNat) = s * (n * h) ∧
      val (f64w (K.O.getD (2 * (octW uy ux inv).toNat + 1) 0).toNat) = s * g' ∧
      (∀ Q, a2fG (decide (ux.toNat < 2 ^ 31)) inv Q = n * (Real.pi / 2) + g' * Real.arctan Q) ∧
      s = if uy.toNat < 2 ^ 31 then 1 else -1 by
    obtain ⟨n, g', s, hs, hn, hC, hg, hG, hy⟩ := H
    obtain ⟨C₀, r1, r2, r3, r4, r5, r6, r7⟩ := key hs hn hC hg hG
    rw [hy] at r6
    exact ⟨C₀, f0, f1, r1, r2, r3, r4, r5, r6, r7⟩
  clear key f0 f1
  change val (f64w (K.O.getD (2 * (octW uy ux inv).toNat) 0).toNat) = _ at v0
  change val (f64w (K.O.getD (2 * (octW uy ux inv).toNat + 1) 0).toNat) = _ at v1
  generalize val (f64w (K.O.getD (2 * (octW uy ux inv).toNat) 0).toNat) = X at v0 ⊢
  generalize val (f64w (K.O.getD (2 * (octW uy ux inv).toNat + 1) 0).toNat) = Y at v1 ⊢
  rw [hj] at v0 v1
  clear hj
  unfold a2fG
  by_cases hy : uy.toNat < 2 ^ 31 <;> by_cases hx : ux.toNat < 2 ^ 31 <;> cases inv <;>
    simp only [hy, hx, ite_true, ite_false, Bool.false_eq_true, decide_true, decide_false] at v0 v1 ⊢ <;>
    norm_num at v0 v1
  · exact ⟨0, 1, 1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨1, -1, 1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨2, -1, 1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨1, 1, 1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨0, 1, -1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨1, -1, -1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨2, -1, -1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩
  · exact ⟨1, 1, -1, by simp, by simp, by rw [v0]; ring, by rw [v1]; ring, fun Q => by ring, rfl⟩

/-! ## The fast path -/

/-- What the row of the quotient `Q` gives: that of its sixteenth of a binade, or the row `0`, of the centre
`0`, for a smaller one. -/
private theorem row_near {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) {lo hi : BitVec 32} (h1 : lo.toNat ≤ hi.toNat)
    (h3 : hi.toNat < 0x7f800000) {Q : ℝ}
    (eQ : Q = wordAbs32 lo.toNat / wordAbs32 hi.toNat) (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    (rowWw lo hi).toNat < 401 ∧
      |(Q - val (at2 K.T (rowWw lo hi) 0)) / (1 + val (at2 K.T (rowWw lo hi) 0) * Q)| ≤ 0.0387 ∧
      |(Q - val (at2 K.T (rowWw lo hi) 0)) / (1 + val (at2 K.T (rowWw lo hi) 0) * Q)| ≤
        1.001 * Real.arctan Q ∧
      Real.arctan (val (at2 K.T (rowWw lo hi) 0)) ≤ 9 / 4 * Real.arctan Q := by
  by_cases hc : hi.toNat ≤ lo.toNat + 0x0c800000
  · have hi' : (rowWw lo hi).toNat = (lo.toNat + 0x0c800000 - hi.toNat) / 2 ^ 19 := by
      unfold rowWw
      rw [ite_eq_right (show ¬ (lo + 0x0c800000#32).toNat < hi.toNat by bv_omega)]
      bv_omega
    have hilt := row_lt h1
    obtain ⟨r1, r2⟩ := quot_range h1 hc
    have hR := hK.rows _ hilt
    rw [← hi'] at hR hilt r1 r2
    rw [← eQ] at r1 r2
    rw [← (at2_eq K.T (hilt.trans (by norm_num))).1] at hR
    exact ⟨hilt, hR.near Q r1 r2 hQ1⟩
  · have hi' : rowWw lo hi = 0#32 := by
      unfold rowWw
      rw [ite_eq_left (show (lo + 0x0c800000#32).toNat < hi.toNat by bv_omega)]
      rfl
    have c0 : val (at2 K.T 0#32 0) = 0 := by
      rw [(at2_eq K.T (i := 0#32) (by decide)).1, show 2 * (0#32).toNat = 0 from rfl, hz.1]
      have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2
      exact this.trans (by norm_num)
    have r2 : Q ≤ 1 / 32 := by
      have u1 := (F32.wordAbs32_bounds hi.toNat).1
      rw [eQ, div_le_iff₀ ((F32.two_zpow_pos _).trans_le u1), show (1 : ℝ) / 32 = 2 ^ (-5 : ℤ) by norm_num]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left u1 (F32.two_zpow_pos _).le)
      rw [← zpow_add₀ (by norm_num)]
      exact (F32.wordAbs32_bounds lo.toNat).2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hA := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
    have hA2 : Q ≤ 1.001 * Real.arctan Q := by
      have h : Q ≤ 1.001 * (Q / (1 + Q ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith only [hQ0, r2, mul_le_mul r2 r2 hQ0.le (by norm_num : (0 : ℝ) ≤ 1 / 32)]
      linarith only [h, hA]
    rw [hi', c0, sub_zero, zero_mul, add_zero, div_one, abs_of_pos hQ0, Real.arctan_zero]
    exact ⟨by decide, by linarith only [r2], hA2, by linarith only [hA2, hQ0]⟩

/-- The quotient of the words' values, and what the row gives for it. -/
private theorem fast_val {fm : Bool} {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) {y x : Binary32} {lo hi : BitVec 32}
    {inv : Bool} (fy : F32.Fin32 y) (hy0 : F32.val y ≠ 0) (fx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (fa : Fin64 (ofW lo)) (fb : Fin64 (ofW hi))
    (va : val (ofW lo) = if inv then |F32.val x| else |F32.val y|)
    (vb : val (ofW hi) = if inv then |F32.val y| else |F32.val x|)
    (wa : val (ofW lo) = wordAbs32 lo.toNat) (wb : val (ofW hi) = wordAbs32 hi.toNat)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : 0x00800000 ≤ lo.toNat) (h3 : hi.toNat < 0x7f800000)
    {v : Binary64} (hv : v = kerF K (ofW lo) (ofW hi) (at2 K.T (rowWw lo hi) 0)
      (at2 K.T (rowWw lo hi) 1) (at2 K.O (octW (wordOf y) (wordOf x) inv) 0)
      (at2 K.O (octW (wordOf y) (wordOf x) inv) 1) fm) (hg : gateN v) :
    F32.Fin32 (rndF v) ∧
      F32.val (rndF v) = Model.roundAt F32.fmt (κ * atan2R (F32.val y) (F32.val x)) := by
  have hκ : 1 / 4 ≤ κ := hK.poly.pos
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hκ1 := hK.poly.le
  have b1 := (F32.wordAbs32_bounds lo.toNat).1
  have b2 := (F32.wordAbs32_bounds hi.toNat).2
  rw [← wa] at b1
  rw [← wb] at b2
  have ha0 : 1 / 2 ^ 126 ≤ val (ofW lo) := le_trans (by
    rw [show (1 : ℝ) / 2 ^ 126 = 2 ^ (-126 : ℤ) by rw [zpow_neg]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)) b1
  have hb1 : val (ofW hi) ≤ 2 ^ 128 := b2.le.trans (by
    rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hap : 0 < val (ofW lo) := lt_of_lt_of_le (by positivity) ha0
  have hab : val (ofW lo) ≤ val (ofW hi) := by
    rw [wa, wb]
    rcases h1.eq_or_lt with h | h
    · rw [h]
    · exact (F32.wordAbs32_lt h).le
  have hbp : 0 < val (ofW hi) := lt_of_lt_of_le hap hab
  set a := val (ofW lo)
  set b := val (ofW hi)
  set Q := a / b with hQ
  have hQ1 : Q ≤ 1 := (div_le_one hbp).2 hab
  have hQ0 : 0 < Q := div_pos hap hbp
  have hQl : 1 / 2 ^ 254 ≤ Q := by
    rw [hQ, le_div_iff₀ hbp]
    have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 254)
    exact this.trans (le_trans (by norm_num) ha0)
  -- the row
  obtain ⟨hilt, n1, n2, n3⟩ := row_near hK hz h1 h3 (wa ▸ wb ▸ rfl) hQ0 hQ1
  have hR := hK.rows _ hilt
  obtain ⟨t0, t1⟩ := at2_eq K.T (hilt.trans (by norm_num))
  rw [← t0, ← t1] at hR
  have hA := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
  have hA2 : Q / 2 ≤ Real.arctan Q := le_trans
    (div_le_div_of_nonneg_left hQ0.le (by positivity) (by nlinarith only [hQ0, hQ1])) hA
  have hA4 : Real.arctan Q ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone hQ1
  have hA0 : 0 ≤ Real.arctan Q := Real.arctan_nonneg.2 hQ0.le
  -- the signs
  obtain ⟨C₀, o0, o1, o2, o3, o4, -, o6, o7, -⟩ := oct_spec hK (wordOf y) (wordOf x) inv
  obtain ⟨g1, g2, -⟩ := o6 _ hA4 hA0
  have hc0 := hR.c0
  have eH : (Q - val (at2 K.T (rowWw lo hi) 0)) /
      ((1 : ℝ) + val (at2 K.T (rowWw lo hi) 0) * Q) =
      (a - val (at2 K.T (rowWw lo hi) 0) * b) /
      (val (at2 K.T (rowWw lo hi) 0) * a + b) := by
    rw [hQ]; field_simp; ring
  have eA : Real.arctan (val (at2 K.T (rowWw lo hi) 0)) +
      Real.arctan ((Q - val (at2 K.T (rowWw lo hi) 0)) /
      ((1 : ℝ) + val (at2 K.T (rowWw lo hi) 0) * Q)) = Real.arctan Q := by
    have := Mathri.Real.arctan_sub_eq (q := Q) (t := val (at2 K.T (rowWw lo hi) 0))
      (by have := mul_nonneg hQ0.le hc0; linarith only [this])
    rw [mul_comm Q] at this; linarith only [this]
  set F := C₀ + val (at2 K.O (octW (wordOf y) (wordOf x) inv) 1) * (κ * Real.arctan Q) with hF
  have hF0 : 1 / 2 ^ 300 ≤ |F| := by
    refine le_trans ?_ g2
    have : 1 / 4 * (1 / 2 ^ 254 / 2) ≤ κ * Real.arctan Q :=
      mul_le_mul hκ (by linarith only [hQl, hA2]) (by positivity) hκ0.le
    exact le_trans (by norm_num) this
  obtain ⟨fv, ev⟩ := ker_spec fm hK.poly fa fb hR.fc hR.ft o0 o1 hap.le hab
    (le_trans (by norm_num) (ha0.trans hab)) (hb1.trans (by norm_num)) hc0 hR.c1 o2
    eH n1 (A := Real.arctan Q) (F := F) (by rw [hF, eA]) g2
    (g1.trans (by linarith only [abs_nonneg F])) hF0 n2 n3 hR.t0 hR.t1 hR.close o3 o4 rfl
  rw [← hv] at fv ev
  -- the test
  have hF3 := abs_nonneg F
  have k1 := abs_sub_abs_le_abs_sub F (val v)
  rw [abs_sub_comm] at k1
  have hFv : |F| ≤ 1.001 * |val v| := by linarith only [k1, ev, hF3]
  have k2 := abs_sub_abs_le_abs_sub (val v) F
  obtain ⟨hg1, hg⟩ := gateN_spec hg
  have hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |val v| := by
    rw [word64_abs_toNat] at hg1
    rw [(word_cmp fv (by omega)).2.1 rfl]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs_bounds _).1
  have hr := gate_spec fv hn (R := F) (ev.trans (by linarith only [hFv, hF3])) hg
  have hs := atan2R_sgn fy hy0 hx0
  have hxp : decide ((wordOf x).toNat < 2 ^ 31) = true ↔ 0 < F32.val x := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x fx
    rw [decide_eq_true_iff, ux_nat]
    constructor
    · intro h; exact lt_of_le_of_ne (hs0 h) (Ne.symm hx0)
    · intro h; by_contra hc; have := hs1 (by omega); linarith only [this, h]
  have eF : F = κ * atan2R (F32.val y) (F32.val x) := by
    rw [hF, o7 Q, hs, ← a2fG_eq hx0 hy0 _ inv hxp, ← va, ← vb, ux_nat]; ring
  have hvb : |val v| ≤ 2 ^ (127 : ℤ) := by
    have hF4 : |F| ≤ 4 := by
      rw [eF, hs, abs_mul, abs_of_pos hκ0, abs_mul]
      obtain ⟨m0, m4⟩ := a2fF_bnd (F32.val y) (F32.val x)
      have e1 : |(if ExecFloat.Binary.toNatBits y < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
        split_ifs <;> simp
      rw [e1, one_mul, abs_of_nonneg m0]
      exact (mul_le_of_le_one_left m0 hκ1).trans m4
    have : (8 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, k2, ev, hF4]
  obtain ⟨w1, w2⟩ := rnd_spec fv hvb
  exact ⟨w1, by rw [w2, ← hr, eF]⟩

theorem word_facts {x : Binary32} (h0 : 0x00800000 ≤ (wordOf x &&& 0x7fffffff#32).toNat)
    (h1 : (wordOf x &&& 0x7fffffff#32).toNat < 0x7f800000) :
    F32.Fin32 x ∧ F32.val x ≠ 0 ∧ Fin64 (ofW (wordOf x &&& 0x7fffffff#32)) ∧
      val (ofW (wordOf x &&& 0x7fffffff#32)) = |F32.val x| ∧
      val (ofW (wordOf x &&& 0x7fffffff#32)) = wordAbs32 (wordOf x &&& 0x7fffffff#32).toNat := by
  rw [ax_nat] at h0 h1 ⊢
  have fx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨f, v, -⟩ := Mathri.Atan.abs_spec fx
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x fx
  exact ⟨fx, hnz (by omega), f, v, by rw [v, F32.abs_val_word fx (by omega)]⟩

/-- **The model** runs the slow path, or gives `RN(κ·atan2(y, x))`. -/
theorem model_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (slow : Binary32 → Binary32 → Binary32)
    (y x : Binary32) (fm : Bool := true) : model K slow y x fm = slow y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ F32.Fin32 (model K slow y x fm) ∧
        F32.val (model K slow y x fm) = Model.roundAt F32.fmt (κ * atan2R (F32.val y) (F32.val x))) := by
  rw [model_eq (fm := fm)]
  dsimp only
  have hlt : ∀ a : BitVec 32, (a &&& 0x7fffffff#32).toNat < 2 ^ 31 := fun a => by
    rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hx := hlt (wordOf x)
  have hy := hlt (wordOf y)
  have wx := word_facts (x := x)
  have wy := word_facts (x := y)
  unfold bodyF
  by_cases hi : (wordOf x &&& 0x7fffffff#32).toNat < (wordOf y &&& 0x7fffffff#32).toNat
  · simp only [hi, decide_true, ite_true]
    split_ifs with h hg
    · obtain ⟨h2, h3⟩ := outW_spec hy h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx h2 (by omega)
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy (by omega) h3
      obtain ⟨m1, m2⟩ := fast_val hK hz (inv := true) fy hy0 fx hx0 ax ay vx vy ux uy hi.le h2 h3 rfl hg
      exact .inr ⟨fy, fx, hy0, hx0, m1, m2⟩
    · exact .inl rfl
    · exact .inl rfl
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
    split_ifs with h hg
    · obtain ⟨h2, h3⟩ := outW_spec hx h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx (by omega) h3
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy h2 (by omega)
      obtain ⟨m1, m2⟩ := fast_val hK hz (inv := false) fy hy0 fx hx0 ay ax vy vx uy ux (not_lt.1 hi) h2 h3
        rfl hg
      exact .inr ⟨fy, fx, hy0, hx0, m1, m2⟩
    · exact .inl rfl
    · exact .inl rfl

/-- The special values of the slow path. -/
theorem ends_of_slow {W : A2Words} {f g : Binary32 → Binary32 → Binary32}
    (h : ∀ y x, f y x = g y x ∨ (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0))
    (hg : A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits W g) :
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F32.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits W f := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have key : ∀ y x, ¬ (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0) → f y x = g y x :=
    fun y x hn => (h y x).resolve_right hn
  refine ⟨fun y x hh => ?_, fun y x a b c => ?_, fun y x a b c d => ?_, fun y x a b c => ?_,
    fun y x a c => ?_⟩
  · rw [key y x]
    · exact g1 y x hh
    · rintro ⟨fy, fx, -, -⟩
      rcases hh with hh | hh
      · rw [F32.not_nan_of_fin fy] at hh; exact Bool.noConfusion hh
      · rw [F32.not_nan_of_fin fx] at hh; exact Bool.noConfusion hh
  · rw [key y x (fun hn => hn.2.2.1 b)]; exact g2 y x a b c
  · rw [key y x (fun hn => hn.2.2.2 d)]; exact g3 y x a b c d
  · rw [key y x (fun hn => by have := hn.2.1; rw [F32.Fin32, c.1] at this; exact Bool.noConfusion this)]
    exact g4 y x a b c
  · rw [key y x (fun hn => by have := hn.1; rw [F32.Fin32, a.1] at this; exact Bool.noConfusion this)]
    exact g5 y x a c

end Mathri.Atan2.Row
