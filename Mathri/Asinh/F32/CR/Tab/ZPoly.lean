/-
Polynomials with integer coefficients that stand for those with rational ones of
`Mathri.Real.ListPoly` over a common denominator (`sc a p`: the coefficients `a·pₖ`), and the
operations of the certificates of `Mathri.Asinh.F32.CR.Tab.Check` on them: the kernel of Lean runs
integers many times faster than rationals.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Chain

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.Real Mathri.Real.Cheb

/-- The polynomial with the coefficients `a·pₖ`. -/
def sc (a : ℚ) (p : List ℤ) : List ℚ := p.map fun n => a * n

@[simp] theorem sc_nil (a : ℚ) : sc a [] = [] := rfl
@[simp] theorem sc_cons (a : ℚ) (n : ℤ) (p : List ℤ) : sc a (n :: p) = a * n :: sc a p := rfl

def zadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zadd p q

theorem padd_sc (a : ℚ) : ∀ p q : List ℤ, padd (sc a p) (sc a q) = sc a (zadd p q)
  | [], q => by simp [padd, zadd]
  | x :: p, [] => by simp [padd, zadd]
  | x :: p, y :: q => by
    simp only [sc_cons, padd, zadd, padd_sc a p q]; push_cast; rw [mul_add]

def zsmul (n : ℤ) (p : List ℤ) : List ℤ := p.map (n * ·)

theorem sc_zsmul (a : ℚ) (n : ℤ) : ∀ p : List ℤ, sc a (zsmul n p) = sc (a * n) p
  | [] => rfl
  | x :: p => by
    have := sc_zsmul a n p
    simp only [zsmul, List.map_cons, sc_cons] at this ⊢
    rw [this]; push_cast; rw [mul_assoc]

theorem psmul_sc (b a : ℚ) : ∀ p : List ℤ, psmul b (sc a p) = sc (b * a) p
  | [] => rfl
  | x :: p => by
    have := psmul_sc b a p
    simp only [psmul, List.map_cons, sc_cons] at this ⊢
    rw [this, mul_assoc]

def zmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => zadd (zsmul a q) (0 :: zmul p q)

theorem pmul_sc (a b : ℚ) : ∀ p q : List ℤ, pmul (sc a p) (sc b q) = sc (a * b) (zmul p q)
  | [], q => rfl
  | x :: p, q => by
    have e : (0 : ℚ) :: sc (a * b) (zmul p q) = sc (a * b) (0 :: zmul p q) := by simp
    rw [sc_cons, pmul, pmul_sc a b p q, psmul_sc, e, zmul, ← padd_sc, sc_zsmul]
    congr 2; ring

def zder : List ℤ → List ℤ
  | [] => []
  | _ :: cs => zadd cs (0 :: zder cs)

theorem pder_sc (a : ℚ) : ∀ p : List ℤ, pder (sc a p) = sc a (zder p)
  | [] => rfl
  | x :: p => by
    have e : (0 : ℚ) :: sc a (zder p) = sc a (0 :: zder p) := by simp
    rw [sc_cons, pder, pder_sc a p, e, padd_sc]; rfl

/-- `Σ |pₖ|`. -/
def zsum : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs + zsum cs

theorem natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℚ) = |(n : ℚ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp

theorem pabs_sc {a : ℚ} (ha : 0 ≤ a) : ∀ p : List ℤ, pabs (sc a p) 1 = a * zsum p
  | [] => by simp [pabs, zsum]
  | x :: p => by
    simp only [sc_cons, pabs, zsum, pabs_sc ha p, abs_mul, abs_of_nonneg ha]
    push_cast [natAbs_cast]; ring

theorem sabs_sc {a : ℚ} (ha : 0 ≤ a) : ∀ p : List ℤ, sabs (sc a p) = a * zsum p
  | [] => by simp [sabs, zsum]
  | x :: p => by
    simp only [sc_cons, sabs, zsum, sabs_sc ha p, abs_mul, abs_of_nonneg ha]
    push_cast [natAbs_cast]; ring

/-- The constant term less the other coefficients. -/
def zlow : List ℤ → ℤ
  | [] => 0
  | c :: cs => c - zsum cs

theorem plow_sc {a : ℚ} (ha : 0 ≤ a) : ∀ p : List ℤ, plow (sc a p) = a * zlow p
  | [] => by simp [plow, zlow]
  | x :: p => by simp only [sc_cons, plow, zlow, pabs_sc ha p]; push_cast; ring

/-- The values at `1` and `-1`. -/
def zat1 : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + zat1 cs

def zatm1 : List ℤ → ℤ
  | [] => 0
  | c :: cs => c - zatm1 cs

theorem pvQ_sc_one (a : ℚ) : ∀ p : List ℤ, pvQ (sc a p) 1 = a * zat1 p
  | [] => by simp [pvQ, zat1]
  | x :: p => by simp only [sc_cons, pvQ, zat1, pvQ_sc_one a p]; push_cast; ring

theorem pvQ_sc_neg_one (a : ℚ) : ∀ p : List ℤ, pvQ (sc a p) (-1) = a * zatm1 p
  | [] => by simp [pvQ, zatm1]
  | x :: p => by simp only [sc_cons, pvQ, zatm1, pvQ_sc_neg_one a p]; push_cast; ring

/-! ## Chebyshev polynomials -/

def zchebSum : List ℤ → List ℤ → List ℤ → List ℤ
  | [], _, _ => []
  | c :: cs, a, b => zadd (zsmul c a) (zchebSum cs b (zadd (zsmul 2 (0 :: b)) (zsmul (-1) a)))

theorem chebSum_sc (k : ℚ) :
    ∀ p a b : List ℤ, chebSum (sc k p) (sc 1 a) (sc 1 b) = sc k (zchebSum p a b)
  | [], _, _ => rfl
  | c :: cs, a, b => by
    have e : (0 : ℚ) :: sc 1 b = sc 1 (0 :: b) := by simp
    have e2 : psub (psmul 2 (0 :: sc 1 b)) (sc 1 a) =
        sc 1 (zadd (zsmul 2 (0 :: b)) (zsmul (-1) a)) := by
      rw [psub, e, psmul_sc, psmul_sc, ← padd_sc, sc_zsmul, sc_zsmul]
      congr 2 <;> norm_num
    rw [sc_cons, chebSum, e2, chebSum_sc k cs, zchebSum, psmul_sc, ← padd_sc, sc_zsmul, mul_one]

/-- `2·x·p` in the Chebyshev polynomials. -/
def zmulX : List ℤ → List ℤ
  | [] => []
  | b :: bs => zadd (0 :: 2 * b :: bs) bs

/-- `2^j·p` in the Chebyshev polynomials, for `p` of degree `j`; `zcheb p` pairs it with `2^j`. -/
def zcheb : List ℤ → List ℤ × ℤ
  | [] => ([], 1)
  | [c] => ([c], 1)
  | c :: cs => let r := zcheb cs; (zadd [2 * r.2 * c] (zmulX r.1), 2 * r.2)

/-- `|p| ≤ b/2^K` on `[-1, 1]` for the coefficients `pₖ/2^K`. -/
def zsmall (p : List ℤ) (b : ℤ) : Bool :=
  let r := zcheb p
  decide (0 < r.2) && decide (zchebSum r.1 [1] [0, 1] = zsmul r.2 p) &&
    decide ((zsum r.1 : ℤ) ≤ b * r.2)

theorem zsmall_spec {p : List ℤ} {b : ℤ} (h : zsmall p b = true) {k : ℚ} (hk : 0 ≤ k) {s : ℝ}
    (hs : |s| ≤ 1) : |pv (sc k p) s| ≤ k * b := by
  unfold zsmall at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  set φ := (zcheb p).1
  set n := (zcheb p).2
  have n0 : (0 : ℚ) < n := by exact_mod_cast h0
  have e1 : ([1] : List ℚ) = sc 1 [1] := by simp
  have e2 : ([0, 1] : List ℚ) = sc 1 [0, 1] := by simp
  have e : chebSum (sc (k / n) φ) [1] [0, 1] = sc k p := by
    rw [e2, e1, chebSum_sc, h1, sc_zsmul, div_mul_cancel₀ _ n0.ne']
  have hc := cheb_bound _ _ e hs
  refine hc.trans ?_
  have hq : sabs (sc (k / n) φ) ≤ k * b := by
    rw [sabs_sc (div_nonneg hk n0.le)]
    have h2' : ((zsum φ : ℕ) : ℚ) ≤ b * n := by exact_mod_cast h2
    calc k / n * (zsum φ : ℚ) ≤ k / n * (b * n) :=
          mul_le_mul_of_nonneg_left h2' (div_nonneg hk n0.le)
      _ = k * b := by field_simp
  exact_mod_cast hq

end Mathri.Asinh.Tab
