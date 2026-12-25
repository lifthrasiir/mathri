/-
A row of coefficients against the certified polynomial of its cell (`Mathri.Atan.Geo.Anch`), by
integer arithmetic: `apxB` computes a bound of the difference, `apx_spec`.

The row is `w, c_0, …, c_n`: rationals `m/2^64` and `m_k/2^256`, given by their integers, for
`S(w + t) ≈ Σ c_k·t^k`. Nothing here depends on the format of the coefficients.
-/
module

public import Mathri.Atan.Geo.Cells

@[expose] public section

namespace Mathri.Atan.Geo

open Mathri.Poly Mathri.ArcGeo

set_option exponentiation.threshold 2000

/-- `Σ c_k·t^k`. -/
def pv : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: l, t => c + t * pv l t

/-- `2^(256 + 64·n)·Σ c_k·t^k`, `n` coefficients, for `2^64·t = a + b·y`. -/
def comp (a b : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: l => force (comp a b l) fun q => add [c * (2 ^ (64 * (l.length + 1)) : ℕ)] (mulLin a b q)

theorem comp_ev (a b : ℤ) (y t : ℝ) (ht : (a : ℝ) + b * y = 2 ^ 64 * t) : ∀ l : List ℤ,
    ev (comp a b l) y = 2 ^ (256 + 64 * l.length) * pv (l.map fun m : ℤ => (m : ℝ) / 2 ^ 256) t
  | [] => by simp [comp, ev, pv]
  | c :: l => by
    have h := comp_ev a b y t ht l
    simp only [comp, force_eq, ev_add, ev_mulLin, h, ht, ev, pv, List.map_cons, List.length_cons]
    push_cast
    generalize pv (l.map fun m : ℤ => (m : ℝ) / 2 ^ 256) t = V
    rw [show 256 + 64 * (l.length + 1) = 256 + (64 * l.length + 64) by ring, pow_add, pow_add, pow_add,
      show 64 * (l.length + 1) = 64 * l.length + 64 by ring, pow_add]
    field_simp
    ring

variable {A : Anch}

/-- The reduced argument, `2^64·(x² - w) = tA + tB·y`. -/
def tA (A : Anch) (p : ℕ) (m : ℤ) : ℤ := A.C p * (2 ^ (64 - A.S) : ℕ) - m
def tB (A : Anch) (p : ℕ) : ℤ := A.H p * (2 ^ (64 - A.S) : ℕ)

/-- `2^256·|x² - w|` is at most this. -/
def tM (A : Anch) (p : ℕ) (m : ℤ) : ℕ := ((tA A p m).natAbs + (tB A p).natAbs) * 2 ^ 192

/-- The row is within `apxB·2^-256` of the certified polynomial. -/
def apxB (A : Anch) (p : ℕ) (m : ℤ) (cs : List ℤ) : ℕ :=
  forceZ (tA A p m) fun a => forceZ (tB A p) fun b => force (comp a b cs) fun P =>
    force (A.pQ p) fun Q => force (add P (smul (-(2 ^ (146 + 64 * cs.length) : ℕ)) Q)) fun D =>
      supB D / 2 ^ (64 * cs.length) + 1

/-- **A row** follows the function, `t = x² - w`, up to the distance `δ` of the certified polynomial. -/
theorem apx_spec_of {p : ℕ} (hH0 : 0 < A.H0 p) {δ : ℝ}
    (hc : ∀ z : ℝ, 0 ≤ z → A.In p (z ^ 2) → |z * (A.Qv p (z ^ 2) / 2 ^ 110) - F A.asn z| ≤ δ * z) {m : ℤ}
    {cs : List ℤ} (hS64 : A.S ≤ 64) {x : ℝ} (hW : A.In p (x ^ 2)) :
    |x ^ 2 - m / 2 ^ 64| * 2 ^ 256 ≤ (tM A p m : ℝ) ∧
    |x * pv (cs.map fun m : ℤ => (m : ℝ) / 2 ^ 256) (x ^ 2 - m / 2 ^ 64) - F A.asn x| ≤
      ((apxB A p m cs : ℝ) / 2 ^ 256 + δ) * |x| := by
  obtain ⟨B, hB⟩ : ∃ B, apxB A p m cs = B := ⟨_, rfl⟩
  rw [hB]
  simp only [apxB, force_eq, forceZ_eq] at hB
  have hHp : (0 : ℝ) < A.H p := by
    unfold Anch.H; exact_mod_cast (by omega : 0 < 1025 * A.H0 p)
  have hS : (0 : ℝ) < 2 ^ A.S := by positivity
  set y : ℝ := (x ^ 2 - A.C p / 2 ^ A.S) / (A.H p / 2 ^ A.S) with hy
  have hy1 : |y| ≤ 1 := by
    rw [hy, abs_div, abs_of_pos (div_pos hHp hS)]; exact (div_le_one (div_pos hHp hS)).2 hW
  have hxy : (A.C p : ℝ) + A.H p * y = 2 ^ A.S * x ^ 2 := by rw [hy]; field_simp; ring
  have h64 : (2 : ℝ) ^ (64 - A.S) * 2 ^ A.S = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have ht : ((tA A p m : ℤ) : ℝ) + tB A p * y = 2 ^ 64 * (x ^ 2 - m / 2 ^ 64) := by
    unfold tA tB; push_cast
    linear_combination 2 ^ (64 - A.S) * hxy + x ^ 2 * h64
  refine ⟨?_, ?_⟩
  · have h1 : |2 ^ 64 * (x ^ 2 - m / 2 ^ 64)| ≤ |((tA A p m : ℤ) : ℝ)| + |((tB A p : ℤ) : ℝ)| := by
      rw [← ht]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy1
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)] at h1
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 192)
    have e : ((tM A p m : ℕ) : ℝ) = (|((tA A p m : ℤ) : ℝ)| + |((tB A p : ℤ) : ℝ)|) * 2 ^ 192 := by
      unfold tM; push_cast [Nat.cast_natAbs]; norm_num
    rw [e]
    refine le_trans (le_of_eq ?_) this
    ring
  · set P := pv (cs.map fun m : ℤ => (m : ℝ) / 2 ^ 256) (x ^ 2 - m / 2 ^ 64) with hP
    have h1 := supB_spec (add (comp (tA A p m) (tB A p) cs)
      (smul (-(2 ^ (146 + 64 * cs.length) : ℕ)) (A.pQ p))) hy1
    rw [ev_add, ev_smul, comp_ev _ _ _ _ ht, ← hP] at h1
    set M := supB (add (comp (tA A p m) (tB A p) cs)
      (smul (-(2 ^ (146 + 64 * cs.length) : ℕ)) (A.pQ p)))
    have h2 : (M : ℝ) ≤ B * 2 ^ (64 * cs.length) := by
      have := Nat.lt_div_mul_add (a := M) (Nat.two_pow_pos (64 * cs.length))
      rw [← hB]
      exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact this.le :
        M ≤ (M / 2 ^ (64 * cs.length) + 1) * 2 ^ (64 * cs.length))
    have h3 : |P - A.Qv p (x ^ 2) / 2 ^ 110| ≤ (B : ℝ) / 2 ^ 256 := by
      have hL : (0 : ℝ) < 2 ^ (64 * cs.length) := by positivity
      have e : 2 ^ (256 + 64 * cs.length) * P + ((-(2 ^ (146 + 64 * cs.length) : ℕ) : ℤ) : ℝ) *
          ev (A.pQ p) y = (P - A.Qv p (x ^ 2) / 2 ^ 110) * (2 ^ 256 * 2 ^ (64 * cs.length)) := by
        unfold Anch.Qv; rw [← hy]; push_cast; rw [pow_add, pow_add]; field_simp; ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256 * 2 ^ (64 * cs.length))] at h1
      refine le_of_mul_le_mul_right (h1.trans ?_)
        (by positivity : (0 : ℝ) < 2 ^ 256 * 2 ^ (64 * cs.length))
      have e2 : (B : ℝ) / 2 ^ 256 * (2 ^ 256 * 2 ^ (64 * cs.length)) =
          B * 2 ^ (64 * cs.length) := by field_simp
      rw [e2]; exact h2
    have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 = x ^ 2 → |z * P - F A.asn z| ≤ ((B : ℝ) / 2 ^ 256 + δ) * z := by
      intro z hz e
      have c := hc z hz (by rw [e]; exact hW)
      rw [e] at c
      have d : |z * P - z * (A.Qv p (x ^ 2) / 2 ^ 110)| ≤ (B : ℝ) / 2 ^ 256 * z := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hz, mul_comm]
        exact mul_le_mul_of_nonneg_right h3 hz
      have := abs_sub_le (z * P) (z * (A.Qv p (x ^ 2) / 2 ^ 110)) (F A.asn z)
      linarith only [this, c, d]
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]; exact key x h0 rfl
    · have k := key (-x) (by linarith only [h0]) (neg_sq x)
      have o : F A.asn (-x) = -F A.asn x := by
        cases A.asn
        · simp [F, Real.arctan_neg]
        · simp [F, Real.arcsin_neg]
      rw [abs_of_nonpos h0, ← abs_neg]
      rw [o] at k
      refine le_trans (le_of_eq (congrArg _ ?_)) k
      ring

theorem H0_pos {e η p : ℕ} (h : A.okE e η p = true) : 0 < A.H0 p := by
  simp only [Anch.okE, Anch.geoOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- **A row** follows the function: `t = x² - w`. -/
theorem apx_spec (hA : ∀ p < A.N, A.ok p = true) (hN : A.N ≤ 256) {p : ℕ} (hp : p < A.N) {m : ℤ}
    {cs : List ℤ} (hS64 : A.S ≤ 64) {x : ℝ} (hW : A.In p (x ^ 2)) :
    |x ^ 2 - m / 2 ^ 64| * 2 ^ 256 ≤ (tM A p m : ℝ) ∧
    |x * pv (cs.map fun m : ℤ => (m : ℝ) / 2 ^ 256) (x ^ 2 - m / 2 ^ 64) - F A.asn x| ≤
      ((apxB A p m cs : ℝ) / 2 ^ 256 + 1 / 2 ^ 65) * |x| :=
  apx_spec_of (H0_pos (hA p hp)) (fun _ hz hz' => Anch.close hA hN hp hz hz') hS64 hW

end Mathri.Atan.Geo
