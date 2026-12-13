/-
What the rows of `Mathri.LaneGeo.checkSin` hold.

* `linLo_row`, `linHi_row`: the rows of a signed sum hold, lane by lane, the sums `linLoN`,
  `linHiN` of the lanes; `linLoN_le`, `le_linHiN` bound those below and above.
* `sinRows_spec`: the base rows enclose `2^P·(cos(j·d) + 2)` and `2^P·(sin(j·d) + 2)`.
-/
module

public import Mathri.F32.SinEnc
public import Mathri.F32.GeoReal

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Lane by lane -/

/-- Lane by lane, `tLo`. -/
def tLoN (P a b : Nat) (k : Int) : Nat × Nat :=
  if 0 ≤ k then (fl P a k.toNat, 0) else (0, cl P b k.natAbs)

/-- Lane by lane, `tHi`. -/
def tHiN (P a b : Nat) (k : Int) : Nat × Nat :=
  if 0 ≤ k then (cl P b k.toNat, 0) else (0, fl P a k.natAbs)

/-- Lane by lane, `tC`. -/
def tCN (k : Int) : Nat × Nat := (k.toNat, (-k).toNat)

/-- Lane by lane, `linLo`. -/
def linLoN (P a₁ b₁ a₂ b₂ : Nat) (k₁ k₂ k₀ : Int) : Nat × Nat :=
  pp (tLoN P a₁ b₁ k₁) (pp (tLoN P a₂ b₂ k₂) (tCN k₀))

/-- Lane by lane, `linHi`. -/
def linHiN (P a₁ b₁ a₂ b₂ : Nat) (k₁ k₂ k₀ : Int) : Nat × Nat :=
  pp (tHiN P a₁ b₁ k₁) (pp (tHiN P a₂ b₂ k₂) (tCN k₀))

section Rows

variable {W : Nat}

private theorem row_zero (n : Nat) : Row W n (fun _ => 0) 0 :=
  ⟨Nat.two_pow_pos _, fun k _ => lane_zero' k⟩

/-- The bounds that the rows of a signed sum need: lanes below `2^(P+2)`, factors below
`2^(P+1)`, constants below `2^(P+5)`. -/
structure LinOK (W P : Nat) : Prop where
  hW : 1 ≤ W
  hPW : 2 * P + 8 ≤ W
  hP : 3 ≤ P

private theorem LinOK.mul_lt {W P : Nat} (h : LinOK W P) {a c : Nat} (ha : a < 2 ^ (P + 2))
    (hc : c < 2 ^ (P + 1)) : a * c + (2 ^ P - 1) < 2 ^ W := by
  have h1 := Nat.mul_lt_mul'' ha hc
  have h2 : 2 ^ (P + 2) * 2 ^ (P + 1) * 2 ≤ 2 ^ W := by
    rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := h.hPW; omega)
  have h3 : 2 ^ P ≤ 2 ^ (P + 2) * 2 ^ (P + 1) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem fl_lt' {P a c : Nat} (ha : a < 2 ^ (P + 2)) (hc : c < 2 ^ (P + 1)) : fl P a c < 2 ^ (P + 5) :=
  lt_of_lt_of_le (fl_lt_of ha (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))) le_rfl)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem cl_lt' {P a c : Nat} (ha : a < 2 ^ (P + 2)) (hc : c < 2 ^ (P + 1)) : cl P a c < 2 ^ (P + 5) :=
  lt_of_lt_of_le (cl_lt_of ha (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))) le_rfl)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem tLoN_lt {P a b : Nat} {k : Int} (ha : a < 2 ^ (P + 2)) (hb : b < 2 ^ (P + 2))
    (hk : k.natAbs < 2 ^ (P + 1)) : (tLoN P a b k).1 < 2 ^ (P + 5) ∧ (tLoN P a b k).2 < 2 ^ (P + 5) := by
  unfold tLoN
  split
  · rename_i h0
    have : k.toNat = k.natAbs := by omega
    exact ⟨fl_lt' ha (by rw [this]; exact hk), Nat.two_pow_pos _⟩
  · exact ⟨Nat.two_pow_pos _, cl_lt' hb hk⟩

private theorem tHiN_lt {P a b : Nat} {k : Int} (ha : a < 2 ^ (P + 2)) (hb : b < 2 ^ (P + 2))
    (hk : k.natAbs < 2 ^ (P + 1)) : (tHiN P a b k).1 < 2 ^ (P + 5) ∧ (tHiN P a b k).2 < 2 ^ (P + 5) := by
  unfold tHiN
  split
  · rename_i h0
    have : k.toNat = k.natAbs := by omega
    exact ⟨cl_lt' hb (by rw [this]; exact hk), Nat.two_pow_pos _⟩
  · exact ⟨Nat.two_pow_pos _, fl_lt' ha hk⟩

private theorem tCN_lt {P : Nat} {k : Int} (hk : k.natAbs < 2 ^ (P + 5)) :
    (tCN k).1 < 2 ^ (P + 5) ∧ (tCN k).2 < 2 ^ (P + 5) := by
  unfold tCN; constructor <;> omega

/-- The rows of `tLo` hold `tLoN` of the lanes. -/
private theorem tLo_row {P : Nat} (h : LinOK W P) {n rl rh : Nat} {f g : Nat → Nat} (hl : Row W n f rl)
    (hh : Row W n g rh) (hf : ∀ j < n, f j < 2 ^ (P + 2)) (hg : ∀ j < n, g j < 2 ^ (P + 2)) {k : Int}
    (hk : k.natAbs < 2 ^ (P + 1)) :
    Row W n (fun j => (tLoN P (f j) (g j) k).1) (tLo W P n rl rh k).1 ∧
      Row W n (fun j => (tLoN P (f j) (g j) k).2) (tLo W P n rl rh k).2 := by
  have hPW : P ≤ W := by have := h.hPW; omega
  unfold tLo tLoN
  split
  · rename_i h0
    have e : k.toNat = k.natAbs := by omega
    refine ⟨row_fl h.hW hPW hl fun j hj => ?_, row_zero n⟩
    have := h.mul_lt (hf j hj) (show k.toNat < 2 ^ (P + 1) by rw [e]; exact hk); omega
  · exact ⟨row_zero n, row_cl h.hW hPW hh fun j hj => h.mul_lt (hg j hj) hk⟩

/-- The rows of `tHi` hold `tHiN` of the lanes. -/
private theorem tHi_row {P : Nat} (h : LinOK W P) {n rl rh : Nat} {f g : Nat → Nat} (hl : Row W n f rl)
    (hh : Row W n g rh) (hf : ∀ j < n, f j < 2 ^ (P + 2)) (hg : ∀ j < n, g j < 2 ^ (P + 2)) {k : Int}
    (hk : k.natAbs < 2 ^ (P + 1)) :
    Row W n (fun j => (tHiN P (f j) (g j) k).1) (tHi W P n rl rh k).1 ∧
      Row W n (fun j => (tHiN P (f j) (g j) k).2) (tHi W P n rl rh k).2 := by
  have hPW : P ≤ W := by have := h.hPW; omega
  unfold tHi tHiN
  split
  · rename_i h0
    have e : k.toNat = k.natAbs := by omega
    exact ⟨row_cl h.hW hPW hh fun j hj => h.mul_lt (hg j hj) (by rw [e]; exact hk), row_zero n⟩
  · refine ⟨row_zero n, row_fl h.hW hPW hl fun j hj => ?_⟩
    have := h.mul_lt (hf j hj) hk; omega

private theorem pow_P5_lt {P : Nat} (h : LinOK W P) : 2 ^ (P + 7) ≤ 2 ^ W :=
  Nat.pow_le_pow_right (by decide) (by have := h.hPW; omega)

/-- The rows of `tC`. -/
private theorem tC_row {P : Nat} (h : LinOK W P) {n : Nat} {k : Int} (hk : k.natAbs < 2 ^ (P + 5)) :
    Row W n (fun _ => (tCN k).1) (tC W n k).1 ∧ Row W n (fun _ => (tCN k).2) (tC W n k).2 := by
  have hb := pow_P5_lt h
  have h5 : 2 ^ (P + 5) ≤ 2 ^ (P + 7) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c1, c2⟩ := tCN_lt (P := P) hk
  exact ⟨row_const h.hW (by omega) n, row_const h.hW (by omega) n⟩

private theorem sum3_lt {P a b c : Nat} (ha : a < 2 ^ (P + 5)) (hb : b < 2 ^ (P + 5)) (hc : c < 2 ^ (P + 5)) :
    a + (b + c) < 2 ^ (P + 7) := by
  have : 2 ^ (P + 7) = 2 ^ (P + 5) * 4 := by
    rw [show P + 7 = (P + 5) + 2 by omega, Nat.pow_add]
  omega

/-- The rows of `linLo` hold `linLoN` of the lanes, below `2^(P+7)`. -/
theorem linLo_row {P : Nat} (h : LinOK W P) {n xl xh yl yh : Nat} {fx gx fy gy : Nat → Nat}
    (hxl : Row W n fx xl) (hxh : Row W n gx xh) (hyl : Row W n fy yl) (hyh : Row W n gy yh)
    (bx : ∀ j < n, fx j < 2 ^ (P + 2) ∧ gx j < 2 ^ (P + 2))
    (byy : ∀ j < n, fy j < 2 ^ (P + 2) ∧ gy j < 2 ^ (P + 2)) {k₁ k₂ k₀ : Int}
    (h₁ : k₁.natAbs < 2 ^ (P + 1)) (h₂ : k₂.natAbs < 2 ^ (P + 1)) (h₀ : k₀.natAbs < 2 ^ (P + 5)) :
    Row W n (fun j => (linLoN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).1)
        (linLo W P n xl xh yl yh k₁ k₂ k₀).1 ∧
      Row W n (fun j => (linLoN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).2)
        (linLo W P n xl xh yl yh k₁ k₂ k₀).2 ∧
      ∀ j < n, (linLoN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).1 < 2 ^ (P + 7) ∧
        (linLoN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).2 < 2 ^ (P + 7) := by
  obtain ⟨a1, a2⟩ := tLo_row h hxl hxh (fun j hj => (bx j hj).1) (fun j hj => (bx j hj).2) h₁
  obtain ⟨b1, b2⟩ := tLo_row h hyl hyh (fun j hj => (byy j hj).1) (fun j hj => (byy j hj).2) h₂
  obtain ⟨c1, c2⟩ := tC_row (n := n) h h₀
  have hb := pow_P5_lt h
  have lt := fun j (hj : j < n) =>
    And.intro (tLoN_lt (bx j hj).1 (bx j hj).2 h₁) (tLoN_lt (byy j hj).1 (byy j hj).2 h₂)
  have lc := tCN_lt (P := P) h₀
  unfold linLo linLoN pp
  refine ⟨row_add h.hW a1 (row_add h.hW b1 c1 fun j hj => ?_) fun j hj => ?_,
    row_add h.hW a2 (row_add h.hW b2 c2 fun j hj => ?_) fun j hj => ?_, fun j hj => ⟨?_, ?_⟩⟩
  all_goals
    first
    | (have := lt j hj; have := sum3_lt this.1.1 this.2.1 lc.1; omega)
    | (have := lt j hj; have := sum3_lt this.1.2 this.2.2 lc.2; omega)

/-- The rows of `linHi` hold `linHiN` of the lanes, below `2^(P+7)`. -/
theorem linHi_row {P : Nat} (h : LinOK W P) {n xl xh yl yh : Nat} {fx gx fy gy : Nat → Nat}
    (hxl : Row W n fx xl) (hxh : Row W n gx xh) (hyl : Row W n fy yl) (hyh : Row W n gy yh)
    (bx : ∀ j < n, fx j < 2 ^ (P + 2) ∧ gx j < 2 ^ (P + 2))
    (byy : ∀ j < n, fy j < 2 ^ (P + 2) ∧ gy j < 2 ^ (P + 2)) {k₁ k₂ k₀ : Int}
    (h₁ : k₁.natAbs < 2 ^ (P + 1)) (h₂ : k₂.natAbs < 2 ^ (P + 1)) (h₀ : k₀.natAbs < 2 ^ (P + 5)) :
    Row W n (fun j => (linHiN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).1)
        (linHi W P n xl xh yl yh k₁ k₂ k₀).1 ∧
      Row W n (fun j => (linHiN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).2)
        (linHi W P n xl xh yl yh k₁ k₂ k₀).2 ∧
      ∀ j < n, (linHiN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).1 < 2 ^ (P + 7) ∧
        (linHiN P (fx j) (gx j) (fy j) (gy j) k₁ k₂ k₀).2 < 2 ^ (P + 7) := by
  obtain ⟨a1, a2⟩ := tHi_row h hxl hxh (fun j hj => (bx j hj).1) (fun j hj => (bx j hj).2) h₁
  obtain ⟨b1, b2⟩ := tHi_row h hyl hyh (fun j hj => (byy j hj).1) (fun j hj => (byy j hj).2) h₂
  obtain ⟨c1, c2⟩ := tC_row (n := n) h h₀
  have hb := pow_P5_lt h
  have lt := fun j (hj : j < n) =>
    And.intro (tHiN_lt (bx j hj).1 (bx j hj).2 h₁) (tHiN_lt (byy j hj).1 (byy j hj).2 h₂)
  have lc := tCN_lt (P := P) h₀
  unfold linHi linHiN pp
  refine ⟨row_add h.hW a1 (row_add h.hW b1 c1 fun j hj => ?_) fun j hj => ?_,
    row_add h.hW a2 (row_add h.hW b2 c2 fun j hj => ?_) fun j hj => ?_, fun j hj => ⟨?_, ?_⟩⟩
  all_goals
    first
    | (have := lt j hj; have := sum3_lt this.1.1 this.2.1 lc.1; omega)
    | (have := lt j hj; have := sum3_lt this.1.2 this.2.2 lc.2; omega)

end Rows

end Mathri.LaneGeo

namespace Mathri.F32

open Mathri.LaneGeo FloatLib.Numerics.Packed

/-! ## Real bounds of the signed terms -/

private theorem natAbs_real {k : ℤ} (hk : k < 0) : ((k.natAbs : ℕ) : ℝ) = -k := by
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hk)]

theorem toNat_real {k : ℤ} (hk : 0 ≤ k) : ((k.toNat : ℕ) : ℝ) = k := by
  exact_mod_cast Int.toNat_of_nonneg hk

private theorem tLoN_le {P a b : ℕ} {k : ℤ} {X K : ℝ} (ha : (a : ℝ) ≤ X) (hb : X ≤ b) (hk : (k : ℝ) ≤ K) :
    ((tLoN P a b k).1 : ℝ) - (tLoN P a b k).2 ≤ X * K / 2 ^ P := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hX : (0 : ℝ) ≤ X := le_trans (Nat.cast_nonneg a) ha
  unfold tLoN
  split
  · rename_i h0
    have h1 := fl_le P a k.toNat
    rw [toNat_real h0] at h1
    have h0' : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have : (a : ℝ) * k ≤ X * K := by nlinarith
    simp only [Nat.cast_zero, sub_zero]
    calc _ ≤ (a : ℝ) * k / 2 ^ P := h1
      _ ≤ X * K / 2 ^ P := by gcongr
  · rename_i h0
    have h1 := le_cl P b k.natAbs
    rw [natAbs_real (by omega)] at h1
    have h0' : (k : ℝ) < 0 := by exact_mod_cast (show k < 0 by omega)
    have : (b : ℝ) * k ≤ X * K := by nlinarith
    simp only [Nat.cast_zero, zero_sub]
    have e : (b : ℝ) * -k / 2 ^ P = -((b : ℝ) * k / 2 ^ P) := by ring
    rw [e] at h1
    calc _ ≤ (b : ℝ) * k / 2 ^ P := by linarith
      _ ≤ X * K / 2 ^ P := by gcongr

private theorem le_tHiN {P a b : ℕ} {k : ℤ} {X K : ℝ} (ha : (a : ℝ) ≤ X) (hb : X ≤ b) (hk : K ≤ (k : ℝ)) :
    X * K / 2 ^ P ≤ ((tHiN P a b k).1 : ℝ) - (tHiN P a b k).2 := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hX : (0 : ℝ) ≤ X := le_trans (Nat.cast_nonneg a) ha
  unfold tHiN
  split
  · rename_i h0
    have h1 := le_cl P b k.toNat
    rw [toNat_real h0] at h1
    have h0' : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have : X * K ≤ (b : ℝ) * k := by nlinarith
    simp only [Nat.cast_zero, sub_zero]
    calc X * K / 2 ^ P ≤ (b : ℝ) * k / 2 ^ P := by gcongr
      _ ≤ _ := h1
  · rename_i h0
    have h1 := fl_le P a k.natAbs
    rw [natAbs_real (by omega)] at h1
    have h0' : (k : ℝ) < 0 := by exact_mod_cast (show k < 0 by omega)
    have : X * K ≤ (a : ℝ) * k := by nlinarith
    simp only [Nat.cast_zero, zero_sub]
    have e : (a : ℝ) * -k / 2 ^ P = -((a : ℝ) * k / 2 ^ P) := by ring
    rw [e] at h1
    calc X * K / 2 ^ P ≤ (a : ℝ) * k / 2 ^ P := by gcongr
      _ ≤ _ := by linarith

private theorem tCN_eq (k : ℤ) : ((tCN k).1 : ℝ) - (tCN k).2 = k := by
  unfold tCN
  rcases le_total 0 k with h | h
  · have e : (-k).toNat = 0 := Int.toNat_eq_zero.2 (by omega)
    rw [toNat_real h, e]; simp
  · have e : k.toNat = 0 := Int.toNat_eq_zero.2 h
    rw [e, toNat_real (show 0 ≤ -k by omega)]; push_cast; ring

private theorem pp_sub (a b : ℕ × ℕ) : ((pp a b).1 : ℝ) - (pp a b).2 = ((a.1 : ℝ) - a.2) + ((b.1 : ℝ) - b.2) := by
  unfold pp; push_cast; ring

/-- `linLoN` bounds `X·K₁ + Y·K₂ + K₀` from below. -/
theorem linLoN_le {P a₁ b₁ a₂ b₂ : ℕ} {k₁ k₂ k₀ : ℤ} {X Y K₁ K₂ K₀ : ℝ} (h1 : (a₁ : ℝ) ≤ X)
    (h2 : X ≤ b₁) (h3 : (a₂ : ℝ) ≤ Y) (h4 : Y ≤ b₂) (hk₁ : (k₁ : ℝ) ≤ K₁) (hk₂ : (k₂ : ℝ) ≤ K₂)
    (hk₀ : (k₀ : ℝ) ≤ K₀) :
    ((linLoN P a₁ b₁ a₂ b₂ k₁ k₂ k₀).1 : ℝ) - (linLoN P a₁ b₁ a₂ b₂ k₁ k₂ k₀).2 ≤
      X * K₁ / 2 ^ P + Y * K₂ / 2 ^ P + K₀ := by
  unfold linLoN
  rw [pp_sub, pp_sub, tCN_eq]
  linarith [tLoN_le (P := P) h1 h2 hk₁, tLoN_le (P := P) h3 h4 hk₂]

/-- `linHiN` bounds `X·K₁ + Y·K₂ + K₀` from above. -/
theorem le_linHiN {P a₁ b₁ a₂ b₂ : ℕ} {k₁ k₂ k₀ : ℤ} {X Y K₁ K₂ K₀ : ℝ} (h1 : (a₁ : ℝ) ≤ X)
    (h2 : X ≤ b₁) (h3 : (a₂ : ℝ) ≤ Y) (h4 : Y ≤ b₂) (hk₁ : K₁ ≤ (k₁ : ℝ)) (hk₂ : K₂ ≤ (k₂ : ℝ))
    (hk₀ : K₀ ≤ (k₀ : ℝ)) :
    X * K₁ / 2 ^ P + Y * K₂ / 2 ^ P + K₀ ≤
      ((linHiN P a₁ b₁ a₂ b₂ k₁ k₂ k₀).1 : ℝ) - (linHiN P a₁ b₁ a₂ b₂ k₁ k₂ k₀).2 := by
  unfold linHiN
  rw [pp_sub, pp_sub, tCN_eq]
  linarith [le_tHiN (P := P) h1 h2 hk₁, le_tHiN (P := P) h3 h4 hk₂]

/-! ## The base rows -/

/-- `q` encloses `2^P·(cos t + 2)` and `2^P·(sin t + 2)`. -/
def EncOff (P : ℕ) (q : RQ) (t : ℝ) : Prop :=
  (q.cLo : ℝ) ≤ 2 ^ P * (Real.cos t + 2) ∧ 2 ^ P * (Real.cos t + 2) ≤ q.cHi ∧
    (q.sLo : ℝ) ≤ 2 ^ P * (Real.sin t + 2) ∧ 2 ^ P * (Real.sin t + 2) ≤ q.sHi

/-- The parts of the lane `t + u` from the lane `x` of `t` and the enclosures `c` of `u`. -/
def stepParts (P : ℕ) (x : RQ) (c : SQ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  let two : ℤ := 2 * pow2 P
  (linLoN P x.cLo x.cHi x.sLo x.sHi c.cLo (-c.sHi) (two - 2 * c.cHi + 2 * c.sLo),
    linHiN P x.cLo x.cHi x.sLo x.sHi c.cHi (-c.sLo) (two - 2 * c.cLo + 2 * c.sHi),
    linLoN P x.sLo x.sHi x.cLo x.cHi c.cLo c.sLo (two - 2 * c.cHi - 2 * c.sHi),
    linHiN P x.sLo x.sHi x.cLo x.cHi c.cHi c.sHi (two - 2 * c.cLo - 2 * c.sLo))

/-- The lane `t + u`. -/
def stepN (P : ℕ) (x : RQ) (c : SQ) : RQ :=
  let p := stepParts P x c
  ⟨p.1.1 - p.1.2, p.2.1.1 - p.2.1.2, p.2.2.1.1 - p.2.2.1.2, p.2.2.2.1 - p.2.2.2.2⟩

theorem sub_real {a b : ℕ} (h : b ≤ a) : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := by
  push_cast [h]; ring

/-- The lane `t + u` encloses `2^P·(cos(t+u) + 2)` and `2^P·(sin(t+u) + 2)`, when its differences
do not borrow. -/
private theorem stepN_enc {P : ℕ} {x : RQ} {c : SQ} {t u : ℝ} (hx : EncOff P x t) (hc : SEnc P c u)
    (g1 : (stepParts P x c).1.2 ≤ (stepParts P x c).1.1)
    (g2 : (stepParts P x c).2.1.2 ≤ (stepParts P x c).2.1.1)
    (g3 : (stepParts P x c).2.2.1.2 ≤ (stepParts P x c).2.2.1.1)
    (g4 : (stepParts P x c).2.2.2.2 ≤ (stepParts P x c).2.2.2.1) :
    EncOff P (stepN P x c) (t + u) := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have h2 : ((2 * pow2 P : ℤ) : ℝ) = 2 * 2 ^ P := by rw [pow2_eq]; push_cast; ring
  have ec : 2 ^ P * (Real.cos (t + u) + 2) =
      (2 ^ P * (Real.cos t + 2)) * (2 ^ P * Real.cos u) / 2 ^ P +
        (2 ^ P * (Real.sin t + 2)) * (-(2 ^ P * Real.sin u)) / 2 ^ P +
        (2 * 2 ^ P - 2 * (2 ^ P * Real.cos u) + 2 * (2 ^ P * Real.sin u)) := by
    rw [Real.cos_add]; field_simp; ring
  have es : 2 ^ P * (Real.sin (t + u) + 2) =
      (2 ^ P * (Real.sin t + 2)) * (2 ^ P * Real.cos u) / 2 ^ P +
        (2 ^ P * (Real.cos t + 2)) * (2 ^ P * Real.sin u) / 2 ^ P +
        (2 * 2 ^ P - 2 * (2 ^ P * Real.cos u) - 2 * (2 ^ P * Real.sin u)) := by
    rw [Real.sin_add]; field_simp; ring
  unfold stepN
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_real g1, ec]
    refine linLoN_le x1 x2 x3 x4 c1 (by push_cast; linarith) ?_
    rw [Int.cast_add, Int.cast_sub, h2]; push_cast; linarith
  · rw [sub_real g2, ec]
    refine le_linHiN x1 x2 x3 x4 c2 (by push_cast; linarith) ?_
    rw [Int.cast_add, Int.cast_sub, h2]; push_cast; linarith
  · rw [sub_real g3, es]
    refine linLoN_le x3 x4 x1 x2 c1 c3 ?_
    rw [Int.cast_sub, Int.cast_sub, h2]; push_cast; linarith
  · rw [sub_real g4, es]
    refine le_linHiN x3 x4 x1 x2 c2 c4 ?_
    rw [Int.cast_sub, Int.cast_sub, h2]; push_cast; linarith

private theorem abs_of_natAbs {k : ℤ} {B : ℕ} (h : k.natAbs < 2 ^ B) : |k| < 2 ^ B := by
  have e := Int.natCast_natAbs k
  rw [← e]; exact_mod_cast h

theorem natAbs_of_abs {k : ℤ} {B : ℕ} (h : |k| < 2 ^ B) : k.natAbs < 2 ^ B := by
  have e := Int.natCast_natAbs k
  rw [← e] at h; exact_mod_cast h

theorem SQ.bnd_abs {B : ℕ} {c : SQ} (h : c.bnd B = true) :
    |c.cLo| < 2 ^ B ∧ |c.cHi| < 2 ^ B ∧ |c.sLo| < 2 ^ B ∧ |c.sHi| < 2 ^ B := by
  simp only [SQ.bnd, Bool.and_eq_true, Nat.blt_eq, pow2_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨abs_of_natAbs h1, abs_of_natAbs h2, abs_of_natAbs h3, abs_of_natAbs h4⟩

theorem SQ.bnd_natAbs {B : ℕ} {c : SQ} (h : c.bnd B = true) :
    c.cLo.natAbs < 2 ^ B ∧ c.cHi.natAbs < 2 ^ B ∧ c.sLo.natAbs < 2 ^ B ∧ c.sHi.natAbs < 2 ^ B := by
  simp only [SQ.bnd, Bool.and_eq_true, Nat.blt_eq, pow2_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- The constants of a step are below `2^(P+5)`. -/
private theorem const_lt {P : ℕ} {a b : ℤ} (ha : |a| < 2 ^ (P + 1)) (hb : |b| < 2 ^ (P + 1)) :
    (2 * (pow2 P : ℤ) - 2 * a + 2 * b).natAbs < 2 ^ (P + 5) ∧
      (2 * (pow2 P : ℤ) - 2 * a - 2 * b).natAbs < 2 ^ (P + 5) := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have e1 : (pow2 P : ℤ) = 2 ^ P := by rw [pow2_eq]; push_cast; rfl
  have e2 : (2 : ℤ) ^ (P + 1) = 2 * 2 ^ P := by rw [pow_succ]; ring
  have e5 : (2 : ℤ) ^ (P + 5) = 32 * 2 ^ P := by rw [pow_add]; norm_num; ring
  have hp : (0 : ℤ) < 2 ^ P := by positivity
  rw [e2] at a1 a2 b1 b2
  exact ⟨natAbs_of_abs (abs_lt.2 ⟨by rw [e5, e1]; linarith, by rw [e5, e1]; linarith⟩),
    natAbs_of_abs (abs_lt.2 ⟨by rw [e5, e1]; linarith, by rw [e5, e1]; linarith⟩)⟩

private theorem sinRows_false (W P B : ℕ) : ∀ (cs : List SQ) (n : ℕ) (r : RQ),
    (sinRows W P B cs n r false).2 = false
  | c :: cs, n, r => by simp [sinRows, sinRows_false W P B cs]
  | [], _, _ => by simp [sinRows]

private theorem sinRows_ok {W P B : ℕ} {cs : List SQ} {n : ℕ} {r : RQ} {ok : Bool}
    (h : (sinRows W P B cs n r ok).2 = true) : ok = true := by
  cases ok
  · rw [sinRows_false] at h; exact h
  · rfl

/-- **The base rows** enclose `2^P·(cos(j·d) + 2)` and `2^P·(sin(j·d) + 2)`, below `2^(P+2)`. -/
theorem sinRows_spec {W P : ℕ} (hL : LinOK W P) :
    ∀ (cs : List SQ) (n : ℕ) (r : RQ) (ok : Bool) (f : ℕ → RQ) (d : ℝ), 0 < n → RowQ W n f r →
      (∀ j < n, EncOff P (f j) (j * d)) → SEncList P cs (n * d) →
      (sinRows W P (P + 2) cs n r ok).2 = true →
      ∃ g : ℕ → RQ, RowQ W (n * 2 ^ cs.length) g (sinRows W P (P + 2) cs n r ok).1 ∧
        (∀ j < n * 2 ^ cs.length, EncOff P (g j) (j * d)) ∧
        ∀ j < n * 2 ^ cs.length, BndQ (P + 2) (g j)
  | [], n, r, ok, f, d, _, hr, he, _, h => by
    simp only [sinRows, Bool.and_eq_true] at h
    simp only [List.length_nil, pow_zero, Nat.mul_one, sinRows]
    exact ⟨f, hr, he, small_bnd hL.hW (by have := hL.hPW; omega) hr h.2⟩
  | c :: cs, n, r, ok, f, d, hn, hr, he, hl, h => by
    simp only [sinRows] at h ⊢
    have hok := sinRows_ok h
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨-, hsm⟩, hcb⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩ := hok
    obtain ⟨hc, hl⟩ := hl
    have hfB := small_bnd hL.hW (by have := hL.hPW; omega) hr hsm
    obtain ⟨n1, n2, n3, n4⟩ := SQ.bnd_natAbs hcb
    obtain ⟨a1, a2, a3, a4⟩ := SQ.bnd_abs hcb
    have nsHi : (-c.sHi).natAbs < 2 ^ (P + 1) := by rw [Int.natAbs_neg]; exact n4
    have nsLo : (-c.sLo).natAbs < 2 ^ (P + 1) := by rw [Int.natAbs_neg]; exact n3
    obtain ⟨k1, -⟩ := const_lt (P := P) a2 a3
    obtain ⟨k2, -⟩ := const_lt (P := P) a1 a4
    obtain ⟨-, k3⟩ := const_lt (P := P) a2 a4
    obtain ⟨-, k4⟩ := const_lt (P := P) a1 a3
    have bc := fun j (hj : j < n) => And.intro (hfB j hj).cLo (hfB j hj).cHi
    have bs := fun j (hj : j < n) => And.intro (hfB j hj).sLo (hfB j hj).sHi
    obtain ⟨rc1, rc2, lc⟩ := linLo_row hL hr.cLo hr.cHi hr.sLo hr.sHi bc bs n1 nsHi k1
    obtain ⟨rh1, rh2, lh⟩ := linHi_row hL hr.cLo hr.cHi hr.sLo hr.sHi bc bs n2 nsLo k2
    obtain ⟨rs1, rs2, ls⟩ := linLo_row hL hr.sLo hr.sHi hr.cLo hr.cHi bs bc n1 n3 k3
    obtain ⟨rt1, rt2, lt⟩ := linHi_row hL hr.sLo hr.sHi hr.cLo hr.cHi bs bc n2 n4 k4
    have hG : P + 7 + 4 ≤ W := by have := hL.hPW; have := hL.hP; omega
    have ge1 := rowGe_sound hL.hW hG rc1 rc2 (fun j hj => (lc j hj).1) (fun j hj => (lc j hj).2) hg1
    have ge2 := rowGe_sound hL.hW hG rh1 rh2 (fun j hj => (lh j hj).1) (fun j hj => (lh j hj).2) hg2
    have ge3 := rowGe_sound hL.hW hG rs1 rs2 (fun j hj => (ls j hj).1) (fun j hj => (ls j hj).2) hg3
    have ge4 := rowGe_sound hL.hW hG rt1 rt2 (fun j hj => (lt j hj).1) (fun j hj => (lt j hj).2) hg4
    have nr : RowQ W n (fun j => stepN P (f j) c) ⟨_, _, _, _⟩ :=
      ⟨row_sub hL.hW rc1 rc2 ge1, row_sub hL.hW rh1 rh2 ge2, row_sub hL.hW rs1 rs2 ge3,
        row_sub hL.hW rt1 rt2 ge4⟩
    have he' : ∀ j < 2 * n, EncOff P (if j < n then f j else stepN P (f (j - n)) c) (j * d) := by
      intro j hj
      split
      · rename_i h; exact he j h
      · rename_i h
        have e : (j : ℝ) * d = (j - n : ℕ) * d + n * d := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [e]
        exact stepN_enc (he (j - n) (by omega)) hc (ge1 _ (by omega)) (ge2 _ (by omega))
          (ge3 _ (by omega)) (ge4 _ (by omega))
    have hl' : SEncList P cs ((2 * n : ℕ) * d) := by
      rw [show ((2 * n : ℕ) : ℝ) * d = 2 * (n * d) by push_cast; ring]; exact hl
    obtain ⟨g, hg, hge, hgb⟩ := sinRows_spec hL cs (2 * n) _ _ _ d (by omega)
      (rowQ_append hr nr) he' hl' h
    simp only [List.length_cons, pow_succ]
    rw [show n * (2 ^ cs.length * 2) = 2 * n * 2 ^ cs.length by ring]
    exact ⟨g, hg, hge, hgb⟩

end Mathri.F32
