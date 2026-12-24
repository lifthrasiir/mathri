/-
A bound of a polynomial on an interval by the sum of the magnitudes of its Chebyshev coefficients
(`chebB`): close to the maximum for the error of a minimax approximation, whatever its degree, where
`Mathri.Real.pbnd` needs a hundred pieces. With `t = cos θ` the Chebyshev polynomials are `cos kθ`.
-/
module

public import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Erf

open Mathri.Real

/-- `Σ dᵢ·cos ((k + i)θ)`. -/
private noncomputable def cv (θ : ℝ) : ℕ → List ℚ → ℝ
  | _, [] => 0
  | k, d :: ds => d * Real.cos (k * θ) + cv θ (k + 1) ds

/-- `cos θ` times a combination of `cos kθ`. -/
def chebX : List ℚ → List ℚ
  | [] => []
  | d :: ds => padd (0 :: d :: psmul (1 / 2) ds) (psmul (1 / 2) ds)

/-- The coefficients in `cos kθ` of a polynomial at `c + w·cos θ`. -/
def chebOf (c w : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => padd [a] (padd (psmul c (chebOf c w p)) (psmul w (chebX (chebOf c w p))))

/-- The sum of the magnitudes. -/
def sumAbs : List ℚ → ℚ
  | [] => 0
  | a :: p => |a| + sumAbs p

/-- **The bound** on `[a, b]`. -/
def chebB (p : List ℚ) (a b : ℚ) : ℚ := sumAbs (chebOf ((a + b) / 2) ((b - a) / 2) p)

private theorem cv_padd (θ : ℝ) : ∀ (p q : List ℚ) (k : ℕ), cv θ k (padd p q) = cv θ k p + cv θ k q
  | [], q, k => by simp [padd, cv]
  | a :: p, [], k => by simp [padd, cv]
  | a :: p, b :: q, k => by
    simp only [padd, cv, cv_padd θ p q (k + 1)]; push_cast; ring

private theorem cv_psmul (θ : ℝ) (a : ℚ) : ∀ (p : List ℚ) (k : ℕ),
    cv θ k (psmul a p) = a * cv θ k p
  | [], k => by simp [psmul, cv]
  | b :: p, k => by
    have := cv_psmul θ a p (k + 1)
    simp only [psmul, List.map_cons, cv] at this ⊢; rw [this]; push_cast; ring

private theorem cos_mul_cv (θ : ℝ) : ∀ (p : List ℚ) (k : ℕ),
    Real.cos θ * cv θ (k + 1) p = cv θ (k + 2) (psmul (1 / 2) p) + cv θ k (psmul (1 / 2) p)
  | [], k => by simp [psmul, cv]
  | b :: p, k => by
    have ih := cos_mul_cv θ p (k + 1)
    rw [cv_psmul, cv_psmul] at ih ⊢
    simp only [cv]
    have e1 : (((k + 2 : ℕ) : ℝ)) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub, mul_add, ih]
    push_cast; ring

private theorem cv_chebX (θ : ℝ) : ∀ p : List ℚ, cv θ 0 (chebX p) = Real.cos θ * cv θ 0 p
  | [] => by simp [chebX, cv]
  | d :: p => by
    have h := cos_mul_cv θ p 0
    simp only [chebX, cv_padd, cv]
    simp only [Nat.zero_add] at h ⊢
    rw [mul_add, h]; push_cast; simp; ring

private theorem cv_chebOf (θ : ℝ) (c w : ℚ) : ∀ p : List ℚ,
    cv θ 0 (chebOf c w p) = pv p (c + w * Real.cos θ)
  | [] => by simp [chebOf, cv]
  | a :: p => by
    simp only [chebOf, cv_padd, cv_psmul, cv_chebX, cv_chebOf θ c w p, pv_cons, cv]
    simp; ring

private theorem abs_cv_le (θ : ℝ) : ∀ (p : List ℚ) (k : ℕ), |cv θ k p| ≤ (sumAbs p : ℝ)
  | [], k => by simp [cv, sumAbs]
  | a :: p, k => by
    simp only [cv, sumAbs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * θ)) (abs_nonneg (a : ℝ))
    push_cast
    linarith only [this, abs_cv_le θ p (k + 1)]

/-- **The bound is right.** -/
theorem abs_pv_le_chebB (p : List ℚ) {a b : ℚ} (hab : a < b) {x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    |pv p x| ≤ chebB p a b := by
  have hw : (0 : ℝ) < (b - a) / 2 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith only [this]
  have hc : Real.cos (Real.arccos ((x - (a + b) / 2) / ((b - a) / 2))) =
      (x - (a + b) / 2) / ((b - a) / 2) := by
    refine Real.cos_arccos ?_ ?_
    · rw [le_div_iff₀ hw]; linarith only [h1]
    · rw [div_le_iff₀ hw]; linarith only [h2]
  have h := cv_chebOf (Real.arccos ((x - (a + b) / 2) / ((b - a) / 2))) ((a + b) / 2) ((b - a) / 2) p
  rw [hc] at h
  push_cast at h
  rw [mul_div_cancel₀ _ hw.ne', add_sub_cancel] at h
  rw [← h]
  exact abs_cv_le _ _ _

/-! ## On integers

The kernel is many times faster on integers than on rationals: the coefficients are multiples of
`2^-K`, the pieces `[(2t - n)/2^s, (2t + 2 - n)/2^s]`. -/

def addZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addZ p q

def mulZ (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)

/-- `aₖ·2^(s(d - k))`. -/
def sclZ (s : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: p => a * 2 ^ (s * p.length) :: sclZ s p

/-- `2v·chebX`. -/
def chebXZ (v : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: ds => addZ (0 :: 2 * v * d :: mulZ v ds) (mulZ v ds)

def chebZ (c v : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => addZ [a] (addZ (mulZ c (chebZ c v p)) (chebXZ v (chebZ c v p)))

def sumZ : List ℤ → ℕ
  | [] => 0
  | a :: p => a.natAbs + sumZ p

/-- The coefficients as multiples of `2^-K`. -/
def toZ (K : ℕ) (p : List ℚ) : List ℤ := p.map fun q => (q * 2 ^ K).num

/-- Whether they are. -/
def isZ (K : ℕ) (p : List ℚ) : Bool := p.all fun q => decide ((q * 2 ^ K).den = 1)

/-- The check that the polynomial `A/2^K` is at most `e` on the piece `t` of `n`, of width
`2/2^s`. -/
def chebZOK (A : List ℤ) (K s n : ℕ) (e : ℚ) (t : ℕ) : Bool :=
  decide ((sumZ (chebZ (2 * (2 * t + 1 - n)) 1 (sclZ (s + 1) A)) : ℚ) * 2 ^ (s + 1) ≤
    e * 2 ^ (K + (s + 1) * A.length))

def cst (p : List ℤ) : List ℚ := p.map fun z : ℤ => (z : ℚ)

private theorem cst_addZ : ∀ p q : List ℤ, cst (addZ p q) = padd (cst p) (cst q)
  | [], q => by simp [cst, addZ, padd]
  | a :: p, [] => by simp [cst, addZ, padd]
  | a :: p, b :: q => by
    have := cst_addZ p q
    simp only [cst, addZ, padd, List.map_cons] at this ⊢; rw [this]; push_cast; rfl

private theorem cst_mulZ (a : ℤ) (p : List ℤ) : cst (mulZ a p) = psmul a (cst p) := by
  simp [cst, mulZ, psmul, List.map_map, Function.comp_def]

private theorem psmul_psmul (a b : ℚ) (p : List ℚ) : psmul a (psmul b p) = psmul (a * b) p := by
  simp [psmul, List.map_map, Function.comp_def, mul_assoc]

private theorem psmul_padd (a : ℚ) : ∀ p q : List ℚ,
    psmul a (padd p q) = padd (psmul a p) (psmul a q)
  | [], q => by simp [psmul, padd]
  | b :: p, [] => by simp [psmul, padd]
  | b :: p, c :: q => by
    have := psmul_padd a p q
    simp only [psmul, padd, List.map_cons] at this ⊢; rw [this, mul_add]

private theorem cst_chebXZ (v : ℤ) : ∀ p : List ℤ,
    cst (chebXZ v p) = psmul (2 * v) (chebX (cst p))
  | [] => by simp [cst, chebXZ, chebX, psmul]
  | d :: p => by
    have e : cst (0 :: 2 * v * d :: mulZ v p) = 0 :: (2 * v * d : ℚ) :: psmul v (cst p) := by
      rw [← cst_mulZ]; simp [cst]
    have h2 : psmul (2 * (v : ℚ)) (0 :: (d : ℚ) :: psmul (1 / 2) (cst p)) =
        0 :: (2 * v * d : ℚ) :: psmul v (cst p) := by
      have := psmul_psmul (2 * (v : ℚ)) (1 / 2) (cst p)
      rw [show 2 * (v : ℚ) * (1 / 2) = v by ring] at this
      rw [← this]; simp [psmul]
    rw [chebXZ, cst_addZ, e, cst_mulZ, show cst (d :: p) = (d : ℚ) :: cst p from rfl, chebX,
      psmul_padd, h2, psmul_psmul, show 2 * (v : ℚ) * (1 / 2) = v by ring]

private theorem cst_chebZ (c v : ℤ) : ∀ p : List ℤ,
    cst (chebZ c v p) = chebOf c (2 * v) (cst p)
  | [] => by simp [cst, chebZ, chebOf]
  | a :: p => by
    rw [chebZ, cst_addZ, cst_addZ, cst_mulZ, cst_chebXZ, cst_chebZ c v p]
    rfl

private theorem sumZ_eq : ∀ p : List ℤ, (sumZ p : ℚ) = sumAbs (cst p)
  | [] => by simp [sumZ, cst, sumAbs]
  | a :: p => by
    have := sumZ_eq p
    simp only [sumZ, cst, sumAbs, List.map_cons] at this ⊢
    rw [← this]; push_cast; simp

private theorem pv_sclZ (s : ℕ) (y : ℝ) : ∀ p : List ℤ,
    2 ^ s * pv (cst (sclZ s p)) y = 2 ^ (s * p.length) * pv (cst p) (y / 2 ^ s)
  | [] => by simp [cst, sclZ]
  | a :: p => by
    have ih := pv_sclZ s y p
    have e1 : cst (sclZ s (a :: p)) = ((a * 2 ^ (s * p.length) : ℤ) : ℚ) :: cst (sclZ s p) := rfl
    have e2 : cst (a :: p) = (a : ℚ) :: cst p := rfl
    rw [e1, e2, pv_cons, pv_cons, List.length_cons, Nat.mul_succ, pow_add]
    have h : (2 : ℝ) ^ s ≠ 0 := by positivity
    calc _ = 2 ^ s * (((a * 2 ^ (s * p.length) : ℤ) : ℚ) : ℝ) + y * (2 ^ s * pv (cst (sclZ s p)) y) := by
          ring
      _ = _ := by rw [ih]; push_cast; field_simp

theorem toZ_eq {K : ℕ} : ∀ {p : List ℚ}, isZ K p = true → ∀ x : ℝ,
    pv p x = pv (cst (toZ K p)) x / 2 ^ K
  | [], _, x => by simp [toZ, cst]
  | q :: p, h, x => by
    simp only [isZ, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := toZ_eq (p := p) h.2 x
    have e : (((q * 2 ^ K).num : ℚ)) = q * 2 ^ K := (Rat.den_eq_one_iff _).1 h.1
    have e2 : cst (toZ K (q :: p)) = ((q * 2 ^ K).num : ℚ) :: cst (toZ K p) := rfl
    rw [e2, pv_cons, pv_cons, ih, e]; push_cast; field_simp

/-- **The integer check is right.** -/
theorem chebZOK_spec {p : List ℚ} {K s n t : ℕ} {e : ℚ} (hz : isZ K p = true)
    (hok : chebZOK (toZ K p) K s n e t = true) {x : ℝ} (h1 : (2 * t - n) / 2 ^ s ≤ x)
    (h2 : x ≤ (2 * t + 2 - n) / 2 ^ s) : |pv p x| ≤ e := by
  set A := toZ K p with hA
  have hs : (0 : ℝ) < 2 ^ (s + 1) := by positivity
  have hs0 : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_le_iff₀ hs0] at h1
  rw [le_div_iff₀ hs0] at h2
  have hy := abs_pv_le_chebB (cst (sclZ (s + 1) A)) (a := 2 * (2 * t + 1 - n) - 2)
    (b := 2 * (2 * t + 1 - n) + 2) (by linarith) (x := x * 2 ^ (s + 1))
    (by push_cast; rw [pow_succ]; linarith only [h1]) (by push_cast; rw [pow_succ]; linarith only [h2])
  have hc : chebB (cst (sclZ (s + 1) A)) (2 * (2 * t + 1 - n) - 2) (2 * (2 * t + 1 - n) + 2) =
      (sumZ (chebZ (2 * (2 * t + 1 - n)) 1 (sclZ (s + 1) A)) : ℚ) := by
    rw [sumZ_eq, cst_chebZ, chebB]
    congr 2 <;> push_cast <;> ring
  rw [hc] at hy
  have hsc := pv_sclZ (s + 1) (x * 2 ^ (s + 1)) A
  rw [mul_div_cancel_right₀ _ hs.ne'] at hsc
  have hb := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true hok)
  push_cast at hb hy
  rw [toZ_eq hz x, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ K), div_le_iff₀ (by positivity)]
  have hL : (0 : ℝ) < 2 ^ ((s + 1) * A.length) := by positivity
  refine le_of_mul_le_mul_left ?_ hL
  have e1 : 2 ^ ((s + 1) * A.length) * |pv (cst A) x| =
      2 ^ (s + 1) * |pv (cst (sclZ (s + 1) A)) (x * 2 ^ (s + 1))| := by
    rw [← abs_of_pos hL, ← abs_mul, ← hsc, abs_mul, abs_of_pos hs]
  rw [e1]
  have h3 := mul_le_mul_of_nonneg_left hy hs.le
  rw [pow_add 2 K] at hb
  linarith only [h3, hb]

/-- Integers over `2^160` give themselves back. -/
theorem toZ_fix (A : List ℤ) :
    isZ 160 (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) = true ∧
      toZ 160 (A.map fun z : ℤ => (z : ℚ) / 2 ^ 160) = A := by
  have e : ∀ z : ℤ, (z : ℚ) / 2 ^ 160 * 2 ^ 160 = z := fun z => by field_simp
  constructor
  · unfold isZ; rw [List.all_eq_true]; intro q hq
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hq
    rw [e, Rat.den_intCast]; rfl
  · unfold toZ; rw [List.map_map]
    conv_rhs => rw [← List.map_id A]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply, e, Rat.num_intCast, id]

end Mathri.Erf
