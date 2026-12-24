/-
Integer polynomials on `[-1, 1]`, bounded by computation.

`Poly.cheb` writes a polynomial in the Chebyshev basis; the sum of the magnitudes of the coefficients
there bounds it on `[-1, 1]` (`Poly.supLe_spec`), closely for an interpolation error, which is
nearly a multiple of one Chebyshev polynomial. The polynomials are lists of integers, the constant
coefficient first, in units the caller chooses, so that the kernel evaluates a check with integer
arithmetic alone.

The kernel passes arguments unevaluated. `force` evaluates the coefficients of an intermediate
polynomial to literals before the rest of the computation uses them, else each use would evaluate
them again.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Mathri.Poly

/-- The value at `x`. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => a + x * ev l x

/-- `k n`, with `n` evaluated first: the kernel must have `n` as a literal to choose the case. -/
def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k m.succ

/-- `k z`, with `z` evaluated first. -/
def forceZ {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => forceN n fun n => k (.ofNat n)
  | .negSucc n => forceN n fun n => k (.negSucc n)

/-- `k l`, with the elements of `l` evaluated first. -/
def force {α : Type} : List ℤ → (List ℤ → α) → α
  | [], k => k []
  | z :: l, k => forceZ z fun z => force l fun l => k (z :: l)

@[simp] theorem forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by
  cases n <;> rfl

@[simp] theorem forceZ_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceZ z k = k z := by
  cases z <;> simp [forceZ]

@[simp] theorem force_eq {α : Type} : ∀ (l : List ℤ) (k : List ℤ → α), force l k = k l
  | [], _ => rfl
  | z :: l, k => by simp [force, force_eq l]

def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => Int.add a b :: add p q

def smul (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

/-- `(b + a·x)·p`. -/
def mulLin (b a : ℤ) (p : List ℤ) : List ℤ := add (smul b p) (0 :: smul a p)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => force (mul p q) fun r => add (smul a q) (0 :: r)

/-- The sum of the magnitudes of the coefficients. -/
def l1 : List ℤ → ℕ
  | [] => 0
  | a :: p => Nat.add a.natAbs (l1 p)

/-- `a + 2·x·q`, `q` in the Chebyshev basis. -/
def chebStep (a : ℤ) : List ℤ → List ℤ
  | [] => [a]
  | b :: q => add q (a :: Int.mul 2 b :: q)

/-- `2^n·p` in the Chebyshev basis, for `n` coefficients. -/
def cheb : List ℤ → List ℤ
  | [] => []
  | a :: p => force (cheb p) fun q => chebStep (Int.mul a (2 ^ (p.length + 1) : ℕ)) q

/-- Whether `|p| ≤ E` on `[-1, 1]` by the coefficients in the Chebyshev basis. -/
def supLe (p : List ℤ) (E : ℕ) : Bool := Nat.ble (l1 (cheb p)) (E * 2 ^ p.length)

/-- A bound of `|p|` on `[-1, 1]`. -/
def supB (p : List ℤ) : ℕ := l1 (cheb p) / 2 ^ p.length + 1

/-- The derivative, with `k` the degree of the first coefficient plus one. -/
def derivFrom : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, a :: p => (k * a) :: derivFrom (k + 1) p

def deriv (p : List ℤ) : List ℤ := derivFrom 1 p.tail

theorem ev_add : ∀ (p q : List ℤ) (x : ℝ), ev (add p q) x = ev p x + ev q x
  | [], q, x => by simp [add, ev]
  | a :: p, [], x => by simp [add, ev]
  | a :: p, b :: q, x => by
    simp only [add, ev, ev_add p q x, Int.add_def]; push_cast; ring

theorem ev_smul (c : ℤ) : ∀ (p : List ℤ) (x : ℝ), ev (smul c p) x = c * ev p x
  | [], x => by simp [smul, ev]
  | a :: p, x => by
    have h := ev_smul c p x
    simp only [smul, List.map_cons, ev] at h ⊢
    rw [h]; push_cast; ring

theorem ev_mulLin (b a : ℤ) (p : List ℤ) (x : ℝ) :
    ev (mulLin b a p) x = (b + a * x) * ev p x := by
  simp only [mulLin, ev_add, ev_smul, ev]; push_cast; ring

theorem ev_mul : ∀ (p q : List ℤ) (x : ℝ), ev (mul p q) x = ev p x * ev q x
  | [], q, x => by simp [mul, ev]
  | a :: p, q, x => by
    simp only [mul, force_eq, ev_add, ev_smul, ev, ev_mul p q x]; push_cast; ring

theorem ev_le_l1 : ∀ (p : List ℤ) {x : ℝ}, |x| ≤ 1 → |ev p x| ≤ l1 p
  | [], x, _ => by simp [ev, l1]
  | a :: p, x, hx => by
    have h := ev_le_l1 p hx
    have h1 : |x * ev p x| ≤ l1 p := by
      rw [abs_mul]
      calc |x| * |ev p x| ≤ 1 * |ev p x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
        _ ≤ l1 p := by rw [one_mul]; exact h
    have h2 : |(a : ℝ)| = a.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [ev, l1, Nat.add_eq]
    rw [Nat.cast_add, ← h2]
    exact (abs_add_le _ _).trans (by linarith only [h1])

/-- A polynomial whose constant coefficient outweighs the others is positive. -/
def posOK : List ℤ → Bool
  | [] => false
  | a :: p => decide ((l1 p : ℤ) ≤ a)

theorem posOK_spec {p : List ℤ} (h : posOK p = true) {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ ev p x := by
  cases p with
  | nil => simp [ev]
  | cons a p =>
    have h1 : (l1 p : ℝ) ≤ a := by exact_mod_cast of_decide_eq_true h
    have h2 := ev_le_l1 p hx
    have h3 : |x * ev p x| ≤ l1 p := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h2
    have h4 := (abs_le.1 h3).1
    simp only [ev]; linarith only [h1, h4]

/-- `Σ b_i·cos((k + i)·θ)`. -/
noncomputable def cv (θ : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, b :: q => b * Real.cos (k * θ) + cv θ (k + 1) q

private theorem cv_add (θ : ℝ) : ∀ (p q : List ℤ) (k : ℕ), cv θ k (add p q) = cv θ k p + cv θ k q
  | [], q, k => by simp [add, cv]
  | a :: p, [], k => by simp [add, cv]
  | a :: p, b :: q, k => by
    simp only [add, cv, cv_add θ p q (k + 1), Int.add_def]; push_cast; ring

/-- `2·cos θ·cos(k·θ) = cos((k + 1)·θ) + cos((k - 1)·θ)`. -/
private theorem two_cos_mul (θ : ℝ) : ∀ (q : List ℤ) (k : ℕ),
    2 * Real.cos θ * cv θ (k + 1) q = cv θ (k + 2) q + cv θ k q
  | [], k => by simp [cv]
  | b :: q, k => by
    have h := two_cos_mul θ q (k + 1)
    have e1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have e2 : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    simp only [cv, mul_add, h]
    rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

private theorem cv_chebStep (θ : ℝ) (a : ℤ) (q : List ℤ) :
    cv θ 0 (chebStep a q) = a + 2 * Real.cos θ * cv θ 0 q := by
  cases q with
  | nil => simp [chebStep, cv]
  | cons b q =>
    have h := two_cos_mul θ q 0
    simp only [Nat.zero_add] at h
    simp only [chebStep, cv_add, cv, Nat.zero_add, Nat.reduceAdd, mul_add, h, Int.mul_def]
    simp; ring

private theorem cv_cheb (θ : ℝ) : ∀ p : List ℤ,
    cv θ 0 (cheb p) = 2 ^ p.length * ev p (Real.cos θ)
  | [] => by simp [cheb, cv, ev]
  | a :: p => by
    simp only [cheb, force_eq, cv_chebStep, cv_cheb θ p, ev, List.length_cons, Int.mul_def]
    push_cast; ring

private theorem abs_cv_le (θ : ℝ) : ∀ (q : List ℤ) (k : ℕ), |cv θ k q| ≤ l1 q
  | [], k => by simp [cv, l1]
  | b :: q, k => by
    have h := abs_cv_le θ q (k + 1)
    have h1 : |(b : ℝ) * Real.cos (k * θ)| ≤ b.natAbs := by
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    simp only [cv, l1, Nat.add_eq]
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h)

/-- **The check bounds the polynomial.** -/
theorem supLe_spec {p : List ℤ} {E : ℕ} (h : supLe p E = true) {x : ℝ} (hx : |x| ≤ 1) :
    |ev p x| ≤ E := by
  obtain ⟨a, b⟩ := abs_le.1 hx
  have h1 := (abs_cv_le (Real.arccos x) (cheb p) 0).trans
    (by exact_mod_cast Nat.le_of_ble_eq_true h : _ ≤ ((E : ℝ) * 2 ^ p.length))
  rw [cv_cheb, Real.cos_arccos a b, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p.length),
    mul_comm] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem supB_spec (p : List ℤ) {x : ℝ} (hx : |x| ≤ 1) : |ev p x| ≤ supB p := by
  refine supLe_spec ?_ hx
  unfold supLe supB
  refine Nat.ble_eq_true_of_le ?_
  have := Nat.lt_div_mul_add (a := l1 (cheb p)) (Nat.two_pow_pos p.length)
  rw [Nat.add_mul, one_mul]; exact this.le

private theorem ev_derivFrom : ∀ (p : List ℤ) (k : ℕ) (x : ℝ),
    ev (derivFrom (k + 1) p) x = k * ev p x + ev (derivFrom 1 p) x
  | [], k, x => by simp [derivFrom, ev]
  | a :: p, k, x => by
    simp only [derivFrom, ev, ev_derivFrom p (k + 1) x, ev_derivFrom p 1 x]; push_cast; ring

theorem hasDerivAt_ev : ∀ (p : List ℤ) (x : ℝ), HasDerivAt (ev p) (ev (deriv p) x) x
  | [], x => by simpa [deriv, derivFrom, ev] using hasDerivAt_const x (0 : ℝ)
  | a :: p, x => by
    have h := ((hasDerivAt_id x).mul (hasDerivAt_ev p x)).const_add (a : ℝ)
    have e : ev (deriv (a :: p)) x = 1 * ev p x + id x * ev (deriv p) x := by
      cases p with
      | nil => simp [deriv, derivFrom, ev]
      | cons b p =>
        simp only [deriv, List.tail_cons, derivFrom, ev, id, ev_derivFrom p 1 x]; push_cast; ring
    rw [e]; exact h

/-- A function whose derivative on `[-1, 1]` is within `δ` of that of `p` stays within `δ` of `p`
but for their difference at `0`. -/
theorem abs_sub_le_of_deriv {p : List ℤ} {f f' : ℝ → ℝ} {δ : ℝ}
    (hf : ∀ x, |x| ≤ 1 → HasDerivAt f (f' x) x)
    (hd : ∀ x, |x| ≤ 1 → |f' x - ev (deriv p) x| ≤ δ) {x : ℝ} (hx : |x| ≤ 1) :
    |f x - ev p x| ≤ |f 0 - ev p 0| + δ := by
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := δ)
    (f := fun x => f x - ev p x) (f' := fun x => f' x - ev (deriv p) x)
    (fun y hy => ((hf y (abs_le.2 hy)).sub (hasDerivAt_ev p y)).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact hd y (abs_le.2 hy))
    (x := 0) (y := x) (by norm_num) (abs_le.1 hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (hd x hx)
  have h1 : δ * |x| ≤ δ := by nlinarith only [h0, hx]
  have h2 := abs_sub_abs_le_abs_sub (f x - ev p x) (f 0 - ev p 0)
  linarith only [h, h1, h2]

end Mathri.Poly
