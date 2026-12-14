/-
A kernel-checked proof that a polynomial with integer coefficients is nonnegative on an interval
`[0, 2n/2^m]`: the polynomial in `u = 2^m·v` (`zscale`) is re-expanded around the centres
`2i + 1` of `n` boxes of half-width `1` (`zshift`), and on each box its constant term must dominate
the sum of the absolute values of the others (`zbox`). Everything is integer arithmetic, which the
kernel decides (`zboxes`); `zpos` turns the check into the inequality.

It certifies the polynomial approximation of `arcsin` (`Mathri.Atan.F64.P0.SqData`, `SqCertA`,
`SqCertB`), whose margins (about `2^-58` against coefficients near `1`) are beyond the interval
evaluation of a box.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Atan

/-! ## Integer polynomials, lowest coefficient first -/

/-- `a₀ + x·(a₁ + x·(…))`. -/
noncomputable def zev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => a + x * zev as x

/-- The sum of two polynomials. -/
def zadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: zadd p q

/-- The product of two polynomials. -/
def zmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zadd (q.map (a * ·)) (0 :: zmul p q)

/-- The coefficients of `p(j + s)` in `s`. -/
def zshift (j : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => zadd [a] (zmul [j, 1] (zshift j p))

/-- `|a₀| + |a₁| + …`. -/
def zabs : List ℤ → ℤ
  | [] => 0
  | a :: p => |a| + zabs p

/-- The constant term dominates the others: nonnegative on `[-1, 1]`. -/
def zbox : List ℤ → Bool
  | [] => true
  | a :: p => decide (zabs p ≤ a)

/-- The coefficients `aₖ·2^(m·(d - k))` of `2^(m·d)·p(u/2^m)` (`d` the length less one). -/
def zscale (m : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: p => a * 2 ^ (m * p.length) :: zscale m p

/-- Every box `[2i, 2i + 2]`, `i < n`, passes `zbox` around its centre. -/
def zboxes (p : List ℤ) (n : ℕ) : Bool :=
  (List.range n).all fun i => zbox (zshift (2 * i + 1 : ℕ) p)

/-! ## Soundness -/

theorem zev_add (p q : List ℤ) (x : ℝ) : zev (zadd p q) x = zev p x + zev q x := by
  induction p generalizing q with
  | nil => simp [zadd, zev]
  | cons a p ih =>
    cases q with
    | nil => simp [zadd, zev]
    | cons b q => simp only [zadd, zev, ih]; push_cast; ring

private theorem zev_map (a : ℤ) (q : List ℤ) (x : ℝ) : zev (q.map (a * ·)) x = a * zev q x := by
  induction q with
  | nil => simp [zev]
  | cons b q ih => simp only [List.map, zev, ih]; push_cast; ring

theorem zev_mul (p q : List ℤ) (x : ℝ) : zev (zmul p q) x = zev p x * zev q x := by
  induction p with
  | nil => simp [zmul, zev]
  | cons a p ih => simp only [zmul, zev_add, zev_map, zev, ih]; push_cast; ring

theorem zev_shift (j : ℤ) (p : List ℤ) (s : ℝ) : zev (zshift j p) s = zev p (j + s) := by
  induction p with
  | nil => simp [zshift, zev]
  | cons a p ih => simp only [zshift, zev_add, zev_mul, ih, zev]; push_cast; ring

private theorem zabs_nonneg (p : List ℤ) : 0 ≤ zabs p := by
  induction p with
  | nil => simp [zabs]
  | cons a p ih => simp only [zabs]; have := abs_nonneg a; omega

private theorem zev_abs_le (p : List ℤ) {s : ℝ} (hs : |s| ≤ 1) : |zev p s| ≤ zabs p := by
  induction p with
  | nil => simp [zev, zabs]
  | cons a p ih =>
    simp only [zev, zabs]; push_cast
    have h0 : (0 : ℝ) ≤ zabs p := by exact_mod_cast zabs_nonneg p
    have h1 : |s * zev p s| ≤ zabs p := by
      rw [abs_mul]
      calc |s| * |zev p s| ≤ 1 * zabs p := mul_le_mul hs ih (abs_nonneg _) zero_le_one
        _ = zabs p := one_mul _
    exact (abs_add_le _ _).trans (by linarith only [h1])

private theorem zbox_ok {p : List ℤ} (h : zbox p = true) {s : ℝ} (hs : |s| ≤ 1) : 0 ≤ zev p s := by
  cases p with
  | nil => simp [zev]
  | cons a p =>
    simp only [zbox, decide_eq_true_eq] at h
    have h1 := zev_abs_le p hs
    have h2 : (zabs p : ℝ) ≤ a := by exact_mod_cast h
    have h3 : |s * zev p s| ≤ zabs p := by
      rw [abs_mul]
      calc |s| * |zev p s| ≤ 1 * zabs p := mul_le_mul hs h1 (abs_nonneg _) zero_le_one
        _ = zabs p := one_mul _
    simp only [zev]
    linarith only [(abs_le.1 h3).1, h2]

theorem zev_scale (m : ℕ) (p : List ℤ) (u : ℝ) :
    2 ^ m * zev (zscale m p) u = 2 ^ (m * p.length) * zev p (u / 2 ^ m) := by
  induction p with
  | nil => simp [zscale, zev]
  | cons a p ih =>
    simp only [zscale, zev, List.length_cons]; push_cast
    have e : (2 : ℝ) ^ (m * (p.length + 1)) = 2 ^ m * 2 ^ (m * p.length) := by
      rw [← pow_add]; ring_nf
    have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [e, mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ m) (a : ℝ), mul_assoc, ← mul_assoc _ u,
      mul_comm _ u, mul_assoc u, ih]
    field_simp

private theorem zboxes_ok {p : List ℤ} {n : ℕ} (hn : 0 < n) (h : zboxes p n = true) {u : ℝ}
    (h0 : 0 ≤ u) (h1 : u ≤ 2 * n) : 0 ≤ zev p u := by
  unfold zboxes at h
  rw [List.all_eq_true] at h
  set i := min (⌊u / 2⌋₊) (n - 1) with hi
  have hin : i < n := by omega
  have hb := h i (List.mem_range.2 hin)
  have hf1 := Nat.floor_le (show 0 ≤ u / 2 by linarith only [h0])
  have hf2 := Nat.lt_floor_add_one (u / 2)
  have hs : |u - ((2 * i + 1 : ℕ) : ℤ)| ≤ 1 := by
    push_cast
    rcases le_total (⌊u / 2⌋₊) (n - 1) with hle | hle
    · rw [hi, min_eq_left hle]
      rw [abs_le]; constructor <;> linarith only [hf1, hf2]
    · rw [hi, min_eq_right hle]
      have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hl : ((n - 1 : ℕ) : ℝ) ≤ ⌊u / 2⌋₊ := by exact_mod_cast hle
      rw [hc] at hl ⊢
      rw [abs_le]; constructor <;> linarith only [hf1, hl, h1]
  have := zbox_ok hb hs
  rwa [zev_shift, add_sub_cancel] at this

/-- **Nonnegative on `[0, 2n/2^m]`** once the kernel has checked the boxes. -/
theorem zpos {p : List ℤ} {m n : ℕ} (hn : 0 < n) (h : zboxes (zscale m p) n = true) {v : ℝ}
    (h0 : 0 ≤ v) (h1 : v ≤ 2 * n / 2 ^ m) : 0 ≤ zev p v := by
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have hu := zboxes_ok hn h (u := 2 ^ m * v) (by positivity) (by
    rw [le_div_iff₀ hm] at h1; linarith only [h1])
  have e := zev_scale m p (2 ^ m * v)
  rw [mul_div_cancel_left₀ _ hm.ne'] at e
  have h2 : 0 ≤ 2 ^ (m * p.length) * zev p v := by rw [← e]; exact mul_nonneg hm.le hu
  by_contra hc; push Not at hc
  have : 2 ^ (m * p.length) * zev p v < 0 := mul_neg_of_pos_of_neg (by positivity) hc
  linarith only [this, h2]

end Mathri.Atan
