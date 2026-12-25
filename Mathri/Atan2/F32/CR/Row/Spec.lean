/-
`Mathri.Atan2.Row.model` is `RN(κ·atan2(y, x))` wherever it does not run the slow path
(`model_cases`), with no axiom: the rounding test covers the error of the kernel. The special
values are those of the slow path (`ends_of_slow`).
-/
module

public import Mathri.Atan2.F32.CR.Row.Red
public import Mathri.Atan2.Spec
import Mathri.Atan2.F32.CR.Row.Gate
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

/-- The quotient of the words' values, and what the row gives for it. -/
private theorem fast_val {fm : Bool} {K : Tab} {κ : ℝ} (hK : TabOK K κ) {y x : Binary32} {lo hi : BitVec 32}
    {inv : Bool} (fy : F32.Fin32 y) (hy0 : F32.val y ≠ 0) (fx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (fa : Fin64 (ofW lo)) (fb : Fin64 (ofW hi))
    (va : val (ofW lo) = if inv then |F32.val x| else |F32.val y|)
    (vb : val (ofW hi) = if inv then |F32.val y| else |F32.val x|)
    (wa : val (ofW lo) = wordAbs32 lo.toNat) (wb : val (ofW hi) = wordAbs32 hi.toNat)
    (h1 : lo.toNat ≤ hi.toNat) (h2 : 0x00800000 ≤ lo.toNat) (h3 : hi.toNat < 0x7f800000)
    (h4 : hi.toNat ≤ lo.toNat + 0x0c800000)
    {v : Binary64} (hv : v = kerF K (ofW lo) (ofW hi) (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0)
      (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 1) (at2 K.O (octW (wordOf y) (wordOf x) inv) 0)
      (at2 K.O (octW (wordOf y) (wordOf x) inv) 1) fm) (hg : gate v) :
    F32.Fin32 (rndF v) ∧
      F32.val (rndF v) = Model.roundAt F32.fmt (κ * atan2R (F32.val y) (F32.val x)) := by
  have hκ : 1 / 4 ≤ κ := hK.poly.pos
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hκ1 := hK.poly.le
  -- the row
  have hi' : (((lo + 0x0c800000#32) - hi) >>> 19).toNat = (lo.toNat + 0x0c800000 - hi.toNat) / 2 ^ 19 := by
    bv_omega
  have hilt := row_lt h1
  have hR := hK.rows _ hilt
  rw [← hi'] at hR hilt
  obtain ⟨t0, t1⟩ := at2_eq K.T (hilt.trans (by norm_num))
  rw [← t0, ← t1, hi'] at hR
  -- the quotient
  obtain ⟨r1, r2⟩ := quot_range h1 h4
  rw [← wa, ← wb] at r1 r2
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
  obtain ⟨n1, n2, n3⟩ := hR.near Q r1 r2 hQ1
  have hQl : 1 / 2 ^ 25 ≤ Q := by
    refine le_trans ?_ r1
    have : (1 : ℚ) / 2 ^ 25 ≤ qlo ((lo.toNat + 0x0c800000 - hi.toNat) / 2 ^ 19) := by
      unfold qlo
      set i := (lo.toNat + 0x0c800000 - hi.toNat) / 2 ^ 19
      have hk : ((i % 16 : ℕ) : ℚ) ≤ 15 := by exact_mod_cast (by omega : i % 16 ≤ 15)
      have hk0 : (0 : ℚ) ≤ ((i % 16 : ℕ) : ℚ) := Nat.cast_nonneg _
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le 25 (i / 16)))).trans
        (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [le_div_iff₀ (by linarith only [hk])]; linarith only [hk0]
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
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
  have eH : (Q - val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0)) /
      ((1 : ℝ) + val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0) * Q) =
      (a - val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0) * b) /
      (val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0) * a + b) := by
    rw [hQ]; field_simp; ring
  have eA : Real.arctan (val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0)) +
      Real.arctan ((Q - val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0)) /
      ((1 : ℝ) + val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0) * Q)) = Real.arctan Q := by
    have := Mathri.Real.arctan_sub_eq (q := Q) (t := val (at2 K.T (((lo + 0x0c800000#32) - hi) >>> 19) 0))
      (by have := mul_nonneg hQ0.le hc0; linarith only [this])
    rw [mul_comm Q] at this; linarith only [this]
  set F := C₀ + val (at2 K.O (octW (wordOf y) (wordOf x) inv) 1) * (κ * Real.arctan Q) with hF
  have hF0 : 1 / 2 ^ 40 ≤ |F| := by
    refine le_trans ?_ g2
    have : 1 / 4 * (1 / 2 ^ 25 / 2) ≤ κ * Real.arctan Q :=
      mul_le_mul hκ (by linarith only [hQl, hA2]) (by positivity) hκ0.le
    exact le_trans (by norm_num) this
  obtain ⟨fv, ev⟩ := ker_spec fm hK.poly fa fb hR.fc hR.ft o0 o1 hap.le hab (ha0.trans hab) hb1 hc0 hR.c1 o2
    eH n1 (A := Real.arctan Q) (F := F) (by rw [hF, eA]) g2 g1 hF0 n2 n3 hR.t0 hR.t1 hR.close o3 o4 rfl
  rw [← hv] at fv ev
  -- the test
  have hF3 := abs_nonneg F
  have k1 := abs_sub_abs_le_abs_sub F (val v)
  rw [abs_sub_comm] at k1
  have hFv : |F| ≤ 1.001 * |val v| := by linarith only [k1, ev, hF3]
  have k2 := abs_sub_abs_le_abs_sub (val v) F
  have hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |val v| := by
    have : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 41 := by
      rw [zpow_neg]; norm_num
    refine this.trans ?_
    linarith only [hFv, hF0]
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
theorem model_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ) (slow : Binary32 → Binary32 → Binary32)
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
    · obtain ⟨h2, h3, h4⟩ := outW_spec hy h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx h2 (by omega)
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy (by omega) h3
      obtain ⟨m1, m2⟩ := fast_val hK (inv := true) fy hy0 fx hx0 ax ay vx vy ux uy hi.le h2 h3 h4 rfl hg
      exact .inr ⟨fy, fx, hy0, hx0, m1, m2⟩
    · exact .inl rfl
    · exact .inl rfl
  · simp only [hi, decide_false, Bool.false_eq_true, ite_false]
    split_ifs with h hg
    · obtain ⟨h2, h3, h4⟩ := outW_spec hx h
      obtain ⟨fx, hx0, ax, vx, ux⟩ := wx (by omega) h3
      obtain ⟨fy, hy0, ay, vy, uy⟩ := wy h2 (by omega)
      obtain ⟨m1, m2⟩ := fast_val hK (inv := false) fy hy0 fx hx0 ay ax vy vx uy ux (not_lt.1 hi) h2 h3 h4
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
