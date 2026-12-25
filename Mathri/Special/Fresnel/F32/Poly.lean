/-
The data of the binary32 Fresnel integrals as checks on rationals that a generated certificate
decides (`Mathri.Special.Fresnel.F32.Cert`).

* `FCell`: the cell `[i/16, (i + 1)/16]` around `(2i + 1)/32`: polynomials `F`, `G`, whose integer
  coefficients over `2^45` are exact binary64 values, for the auxiliary functions.
* `cellOK i`: the residuals `F' + πx·G` and `G' - πx·F + 1` are below `2^-36`, and the jumps from the
  cell before (from `1/2`, `1/2` at `0`) below `2^-42`: so `F`, `G` give both integrals within
  `(i + 1)·2^-38` on the cell (`near`).
* `smallOK`: `S(x) ≈ x³·Q(x⁴)` and `C(x) ≈ x·Q(x⁴)` for `x ≤ 3/4`, by their derivatives.
-/
module

public import Mathri.Special.Fresnel.Real
public import Mathri.Special.Erfi.Poly
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.Sin.OddPolyApprox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Fresnel

open Mathri.Real Mathri.Erf Mathri.Special.Erfi

/-- `π` as midpoint and radius. -/
def pq : ℚ := 314159265358979323846 / 10 ^ 20
def pr : ℚ := 1 / 10 ^ 19

theorem pq_spec : |Real.pi - pq| ≤ pr := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  unfold pq pr
  push_cast
  rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

/-- A cell: the coefficients over `2^45`. -/
structure FCell where
  f : List ℤ
  g : List ℤ

def qs (l : List ℤ) : List ℚ := l.map fun z => (z : ℚ) / 2 ^ 45

def ctr (i : ℕ) : ℚ := (2 * i + 1) / 32

/-- `F' + s·πx·G + k` around `c`: a bound for `|h| ≤ 1/32`. -/
def resB (c : ℚ) (s k : ℚ) (F G : List ℚ) : ℚ :=
  pabs (padd (padd (pder F) (psmul (s * pq) (pmul [c, 1] G))) [k]) (1 / 32) +
    pr * pabs (pmul [c, 1] G) (1 / 32)

theorem resB_spec {c s k : ℚ} (hs : |s| = 1) (F G : List ℚ) {h : ℝ} (hh : |h| ≤ 1 / 32) :
    |pv (pder F) h + s * (Real.pi * (c + h) * pv G h) + k| ≤ (resB c s k F G : ℚ) := by
  have hh' : |h| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hh
  have p1 := abs_pv_le hh' (padd (padd (pder F) (psmul (s * pq) (pmul [c, 1] G))) [k])
  have p2 := abs_pv_le hh' (pmul [c, 1] G)
  have hs' : |(s : ℝ)| = 1 := by rw [← Rat.cast_abs, hs, Rat.cast_one]
  have p3 := mul_le_mul pq_spec p2 (abs_nonneg _) ((abs_nonneg _).trans pq_spec)
  rw [← abs_mul, ← one_mul |_|, ← hs', ← abs_mul] at p3
  simp only [pv_padd, pv_psmul, pv_pmul, pv_cons, pv_nil] at p1 p3
  push_cast at p1 p3
  have t := abs_add_le (pv (pder F) h + s * pq * ((c + h * (1 + h * 0)) * pv G h) + (k + h * 0))
    (s * ((Real.pi - pq) * ((c + h * (1 + h * 0)) * pv G h)))
  unfold resB
  push_cast
  refine (le_of_eq (congrArg abs ?_)).trans (t.trans (by linarith only [p1, p3]))
  ring

def cellOK (cells : List FCell) (i : ℕ) : Bool :=
  let F := qs (cells.getD i ⟨[], []⟩).f
  let G := qs (cells.getD i ⟨[], []⟩).g
  let F' := if i = 0 then [1 / 2] else qs (cells.getD (i - 1) ⟨[], []⟩).f
  let G' := if i = 0 then [1 / 2] else qs (cells.getD (i - 1) ⟨[], []⟩).g
  decide (resB (ctr i) 1 0 F G ≤ 1 / 2 ^ 36) && decide (resB (ctr i) (-1) 1 G F ≤ 1 / 2 ^ 36) &&
    decide (|evq F (-(1 / 32)) - evq F' (1 / 32)| ≤ 1 / 2 ^ 42) &&
    decide (|evq G (-(1 / 32)) - evq G' (1 / 32)| ≤ 1 / 2 ^ 42)

/-- The polynomials of the cell `i` as functions of `x`. -/
noncomputable def cF (cells : List FCell) (i : ℕ) (x : ℝ) : ℝ :=
  pv (qs (cells.getD i ⟨[], []⟩).f) (x - ctr i)
noncomputable def cG (cells : List FCell) (i : ℕ) (x : ℝ) : ℝ :=
  pv (qs (cells.getD i ⟨[], []⟩).g) (x - ctr i)

private theorem hd (p : List ℚ) (c x : ℝ) :
    HasDerivAt (fun x => pv p (x - c)) (pv (pder p) (x - c)) x := by
  exact (hasDerivAt_pv p (x - c)).comp_sub_const x c

/-- The step within the cell `i`. -/
private theorem near_cell {cells : List FCell} {i : ℕ} (hok : cellOK cells i = true) {E x : ℝ}
    (h1 : (i : ℝ) / 16 ≤ x) (h2 : x ≤ (i + 1) / 16)
    (h : Near (cF cells i) (cG cells i) E (i / 16)) :
    Near (cF cells i) (cG cells i) (E + 1 / 2 ^ 39) x := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨o1, o2⟩, -⟩, -⟩ := hok
  have o1' := (Rat.cast_le (K := ℝ)).2 o1
  have o2' := (Rat.cast_le (K := ℝ)).2 o2
  push_cast at o1' o2'
  have hc : ((ctr i : ℚ) : ℝ) = (2 * i + 1) / 32 := by unfold ctr; push_cast; ring
  have hr : ∀ t ∈ Set.Icc ((i : ℝ) / 16) x, |t - ctr i| ≤ 1 / 32 := fun t ht => by
    rw [hc, abs_le]; constructor <;> linarith only [ht.1, ht.2, h2]
  have hs := Near.step (e₁ := 1 / 2 ^ 36) (e₂ := 1 / 2 ^ 36) h1 (fun t => hd _ (ctr i) t)
    (fun t => hd _ (ctr i) t) (fun t ht => by
      have r := resB_spec (c := ctr i) (s := 1) (k := 0) (by norm_num)
        (qs (cells.getD i ⟨[], []⟩).f) (qs (cells.getD i ⟨[], []⟩).g) (hr t ht)
      refine (le_of_eq (congrArg abs ?_)).trans (r.trans o1')
      push_cast; ring) (fun t ht => by
      have r := resB_spec (c := ctr i) (s := -1) (k := 1) (by norm_num)
        (qs (cells.getD i ⟨[], []⟩).g) (qs (cells.getD i ⟨[], []⟩).f) (hr t ht)
      refine (le_of_eq (congrArg abs ?_)).trans (r.trans o2')
      push_cast; ring) h
  exact ⟨hs.1.trans (by linarith only [h1, h2]), hs.2.trans (by linarith only [h1, h2])⟩

/-- **The chain**: the polynomials of the cell `i` give both integrals within `(i + 1)·2^-38`. -/
theorem near {cells : List FCell} {N : ℕ} (hok : ((List.range N).all (cellOK cells)) = true) :
    ∀ i < N, ∀ x : ℝ, (i : ℝ) / 16 ≤ x → x ≤ (i + 1) / 16 →
      Near (cF cells i) (cG cells i) ((i + 1) / 2 ^ 38) x := by
  intro i
  induction i with
  | zero =>
    intro hi x h1 h2
    have ho := List.all_eq_true.1 hok 0 (List.mem_range.2 hi)
    have ho' := ho
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq, ite_true] at ho'
    obtain ⟨⟨-, o3⟩, o4⟩ := ho'
    have o3' := (Rat.cast_le (K := ℝ)).2 o3
    have o4' := (Rat.cast_le (K := ℝ)).2 o4
    push_cast [evq_eq] at o3' o4'
    simp only [pv_cons, pv_nil] at o3' o4'
    push_cast at o3' o4'
    have hc : ((ctr 0 : ℚ) : ℝ) = 1 / 32 := by unfold ctr; norm_num
    have h0 : Near (fun _ => 1 / 2) (fun _ => 1 / 2) 0 (((0 : ℕ) : ℝ) / 16) := by
      constructor <;> simp [US, UC, S_zero, C_zero]
    have h3 := h0.change (P := cF cells 0) (Q := cG cells 0) (e₁ := 1 / 2 ^ 42) (e₂ := 1 / 2 ^ 42)
      (by unfold cF; rw [hc]; norm_num at o3' ⊢; exact o3')
      (by unfold cG; rw [hc]; norm_num at o4' ⊢; exact o4')
    have h4 := near_cell ho h1 h2 h3
    exact ⟨h4.1.trans (by norm_num), h4.2.trans (by norm_num)⟩
  | succ i ih =>
    intro hi x h1 h2
    have hp := ih (by omega) ((i + 1) / 16) (by linarith only) le_rfl
    have ho := List.all_eq_true.1 hok (i + 1) (List.mem_range.2 hi)
    have ho' := ho
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq, Nat.add_one_ne_zero, ite_false,
      Nat.add_sub_cancel] at ho'
    obtain ⟨⟨-, o3⟩, o4⟩ := ho'
    have o3' := (Rat.cast_le (K := ℝ)).2 o3
    have o4' := (Rat.cast_le (K := ℝ)).2 o4
    push_cast [evq_eq] at o3' o4'
    have e1 : ((i : ℝ) + 1) / 16 - ctr (i + 1) = -(1 / 32) := by unfold ctr; push_cast; ring
    have e2 : ((i : ℝ) + 1) / 16 - ctr i = 1 / 32 := by unfold ctr; push_cast; ring
    have h3 := hp.change (P := cF cells (i + 1)) (Q := cG cells (i + 1)) (e₁ := 1 / 2 ^ 42)
      (e₂ := 1 / 2 ^ 42) (by unfold cF; rw [e1, e2]; exact o3') (by unfold cG; rw [e1, e2]; exact o4')
    have e3 : ((i : ℝ) + 1) / 16 = ((i + 1 : ℕ) : ℝ) / 16 := by push_cast; ring
    rw [e3] at h3
    have h4 := near_cell ho h1 h2 h3
    push_cast
    exact ⟨h4.1.trans (by linarith only), h4.2.trans (by linarith only)⟩

/-! ## Near `0` -/

/-- Taylor's polynomials of `sin(p·s)/s` and `cos(p·s)` in `s²`, `p = pq/2`. -/
def tay (c : Bool) (n : ℕ) : List ℚ := (List.range n).map fun j =>
  if c then (-1) ^ j / ((2 * j).factorial : ℚ) * (pq / 2) ^ (2 * j)
  else (-1) ^ j / ((2 * j + 1).factorial : ℚ) * (pq / 2) ^ (2 * j + 1)

theorem pv_range (c : ℕ → ℚ) (x : ℝ) : ∀ n, pv ((List.range n).map c) x =
    ∑ j ∈ Finset.range n, (c j : ℝ) * x ^ j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, pv_append, pv_range c x n, Finset.sum_range_succ]
    simp [mul_comm]

/-- `t²·T(t⁴)` or `T(t⁴)` against `sin(πt²/2)` or `cos(πt²/2)`. -/
theorem tay_spec (c : Bool) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 3 / 4) :
    |(if c then Real.cos (Real.pi / 2 * t ^ 2) else Real.sin (Real.pi / 2 * t ^ 2)) -
      (if c then 1 else t ^ 2) * pv (tay c 9) (t ^ 4)| ≤ 1 / 2 ^ 45 * (if c then 1 else t ^ 2) := by
  set s := t ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg t
  have hs1 : s ≤ 9 / 16 := by have := pow_le_pow_left₀ h0 ht 2; norm_num at this; exact this
  have h4 : t ^ 4 = s ^ 2 := by rw [hs]; ring
  have hpq := pq_spec
  set y := ((pq / 2 : ℚ) : ℝ) * s with hy
  have hp2 : ((pq / 2 : ℚ) : ℝ) ≤ 8 / 5 := by unfold pq; norm_num
  have hp0 : 0 ≤ ((pq / 2 : ℚ) : ℝ) := by unfold pq; norm_num
  have hy0 : 0 ≤ y := mul_nonneg hp0 hs0
  have hdy : |Real.pi / 2 * s - y| ≤ 1 / 2 ^ 60 * s := by
    have e : Real.pi / 2 * s - y = (Real.pi - pq) * (s / 2) := by rw [hy]; push_cast; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s / 2)]
    have := mul_le_mul_of_nonneg_right hpq (by positivity : 0 ≤ s / 2)
    have hr : ((pr : ℚ) : ℝ) ≤ 1 / 2 ^ 60 := by unfold pr; norm_num
    have h' := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ s / 2)
    linarith only [this, h', hs0]
  have hyp : ∀ n : ℕ, y ^ (n + 1) ≤ 9 / 10 * s * (9 / 10) ^ n * 2 := fun n => by
    have a : y ≤ 9 / 10 := by
      have := mul_le_mul hp2 hs1 hs0 (by norm_num); linarith only [this]
    have b := pow_le_pow_left₀ hy0 a n
    have d := mul_le_mul_of_nonneg_right hp2 hs0
    rw [pow_succ]
    have := mul_le_mul b (by linarith only [d] : y ≤ 8 / 5 * s) hy0 (by positivity)
    refine this.trans ?_
    have : 0 ≤ (9 / 10 : ℝ) ^ n * s := by positivity
    linarith only [this]
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    have hT := abs_sin_sub_taylor_le y (2 * 8 + 1)
    rw [show 2 * 8 + 1 + 1 = 2 * 8 + 2 from rfl, Mathri.Kernel.sin_taylor_odd] at hT
    have e : s * pv (tay false 9) (t ^ 4) =
        ∑ j ∈ Finset.range (8 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * y ^ (2 * j + 1) := by
      unfold tay
      rw [pv_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Bool.false_eq_true, ite_false]
      rw [h4, hy, mul_pow]; push_cast; ring
    rw [e]
    have h1 := Real.abs_sin_sub_sin_le (Real.pi / 2 * s) y
    have t1 := abs_sub_le (Real.sin (Real.pi / 2 * s)) (Real.sin y)
      (∑ j ∈ Finset.range (8 + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * y ^ (2 * j + 1))
    rw [abs_of_nonneg hy0] at hT
    have h2 := hyp (2 * 8 + 1)
    have h3 : y ^ (2 * 8 + 2) / ((2 * 8 + 2).factorial : ℝ) ≤ 1 / 2 ^ 46 * s := by
      rw [div_le_iff₀ (by positivity)]
      refine h2.trans ?_
      have : (9 / 10 : ℝ) * (9 / 10) ^ (2 * 8 + 1) * 2 ≤ 1 / 2 ^ 46 * ((2 * 8 + 2).factorial : ℝ) := by
        norm_num [Nat.factorial]
      have := mul_le_mul_of_nonneg_right this hs0
      linarith only [this]
    linarith only [t1, h1, hT, h3, hdy, hs0]
  · simp only [ite_true]
    have hT := abs_cos_sub_taylor_le y (2 * 8 + 1)
    rw [show 2 * 8 + 1 + 1 = 2 * 8 + 2 from rfl, cos_taylor_even] at hT
    have e : 1 * pv (tay true 9) (t ^ 4) =
        ∑ j ∈ Finset.range (8 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * y ^ (2 * j) := by
      unfold tay
      rw [pv_range, one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_true]
      rw [h4, hy, mul_pow]; push_cast; ring
    rw [e]
    have h1 := Real.abs_cos_sub_cos_le (Real.pi / 2 * s) y
    have t1 := abs_sub_le (Real.cos (Real.pi / 2 * s)) (Real.cos y)
      (∑ j ∈ Finset.range (8 + 1), (-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) * y ^ (2 * j))
    rw [abs_of_nonneg hy0] at hT
    have h2 := hyp (2 * 8 + 1)
    have h3 : y ^ (2 * 8 + 2) / ((2 * 8 + 2).factorial : ℝ) ≤ 1 / 2 ^ 46 := by
      rw [div_le_iff₀ (by positivity)]
      refine h2.trans ?_
      have h5 : (9 / 10 : ℝ) * (9 / 10) ^ (2 * 8 + 1) * 2 ≤ 1 / 2 ^ 46 * ((2 * 8 + 2).factorial : ℝ) := by
        norm_num [Nat.factorial]
      have := mul_le_mul h5 (hs1.trans (by norm_num : (9 / 16 : ℝ) ≤ 1)) hs0 (by positivity)
      linarith only [this]
    linarith only [t1, h1, hT, h3, hdy, hs1]

/-- The power of `x` in front: `x³` for `S`, `x` for `C`. -/
def pw : Bool → ℕ
  | false => 3
  | true => 1

/-- The checks of the small path: `d/dx (x^k·Q(x⁴)) = x^(k-1)·(k·Q + 4w·Q')`, `w = x⁴`. -/
def smallOK (c : Bool) (Q : List ℚ) : Bool :=
  decide (pabs (padd (padd (psmul (pw c) Q) (psmul 4 (0 :: pder Q))) (psmul (-1) (tay c 9)))
    (81 / 256) ≤ 1 / 2 ^ 44) &&
  decide (1 / 4 ≤ Q.headD 0 - 81 / 256 * pabs Q.tail (81 / 256))

/-- **Near `0`**: `x^k·Q(x⁴)` is within `x^k·2^-43` of the integral. -/
theorem smallOK_spec {c : Bool} {Q : List ℚ} (hok : smallOK c Q = true) {x : ℝ} (h0 : 0 ≤ x)
    (hx : x ≤ 3 / 4) :
    |x ^ pw c * pv Q (x ^ 4) - fresnel c x| ≤ 1 / 2 ^ 43 * x ^ pw c ∧ 1 / 4 ≤ pv Q (x ^ 4) := by
  simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨o1, o2⟩ := hok
  have o1' := (Rat.cast_le (K := ℝ)).2 o1
  have o2' := (Rat.cast_le (K := ℝ)).2 o2
  push_cast at o1' o2'
  have hw : ∀ {t : ℝ}, 0 ≤ t → t ≤ 3 / 4 → |t ^ 4| ≤ ((81 / 256 : ℚ) : ℝ) := fun {t} a b => by
    rw [abs_of_nonneg (by positivity)]; push_cast
    have := pow_le_pow_left₀ a b 4; norm_num at this ⊢; exact this
  constructor
  · -- the difference has a small derivative
    set V : ℝ → ℝ := fun t => t ^ pw c * pv Q (t ^ 4) - fresnel c t with hV
    have hder : ∀ t : ℝ, 0 ≤ t → t ≤ 3 / 4 → ∃ d, HasDerivAt V d t ∧ |d| ≤ 1 / 2 ^ 43 * x ^ (pw c - 1) ∨
        ¬ t ≤ x := fun t a b => by
      by_cases htx : t ≤ x
      swap
      · exact ⟨0, Or.inr htx⟩
      have p1 := abs_pv_le (hw a b)
        (padd (padd (psmul (pw c) Q) (psmul 4 (0 :: pder Q))) (psmul (-1) (tay c 9)))
      have p2 := tay_spec c a b
      have hq := (hasDerivAt_pv Q (t ^ 4)).comp t (hasDerivAt_pow 4 t)
      simp only [pv_padd, pv_psmul, pv_cons] at p1
      push_cast at p1
      have p3 := p1.trans o1'
      cases c
      · refine ⟨_, Or.inl ⟨(((hasDerivAt_pow 3 t).mul hq).sub (hasDerivAt_S t)), ?_⟩⟩
        simp only [pw, Bool.false_eq_true, ite_false, Function.comp] at p2 p3 ⊢
        have hm := mul_le_mul_of_nonneg_left p3 (sq_nonneg t)
        rw [← abs_of_nonneg (sq_nonneg t), ← abs_mul, abs_of_nonneg (sq_nonneg t)] at hm
        have t1 := abs_sub (t ^ 2 * ((3 : ℕ) * pv Q (t ^ 4) + 4 * (0 + t ^ 4 * pv (pder Q) (t ^ 4)) +
          -1 * pv (tay false 9) (t ^ 4))) (Real.sin (Real.pi / 2 * t ^ 2) -
            t ^ 2 * pv (tay false 9) (t ^ 4))
        have h2 := pow_le_pow_left₀ a htx 2
        refine (le_of_eq (congrArg abs ?_)).trans (t1.trans ?_)
        · push_cast; ring
        · norm_num at hm p2 h2 ⊢; linarith only [hm, p2, h2, sq_nonneg t]
      · refine ⟨_, Or.inl ⟨(((hasDerivAt_pow 1 t).mul hq).sub (hasDerivAt_C t)), ?_⟩⟩
        simp only [pw, ite_true, Function.comp] at p2 p3 ⊢
        have t1 := abs_sub ((1 : ℕ) * pv Q (t ^ 4) + 4 * (0 + t ^ 4 * pv (pder Q) (t ^ 4)) +
          -1 * pv (tay true 9) (t ^ 4)) (Real.cos (Real.pi / 2 * t ^ 2) -
            1 * pv (tay true 9) (t ^ 4))
        refine (le_of_eq (congrArg abs ?_)).trans (t1.trans ?_)
        · push_cast; ring
        · norm_num at p3 p2 ⊢; linarith only [p3, p2]
    have hder' : ∀ t ∈ Set.Icc 0 x, ∃ d, HasDerivAt V d t ∧ |d| ≤ 1 / 2 ^ 43 * x ^ (pw c - 1) :=
      fun t ht => by
        obtain ⟨d, h | h⟩ := hder t ht.1 (ht.2.trans hx)
        · exact ⟨d, h⟩
        · exact absurd ht.2 h
    choose! d hd using hder'
    have hmv := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := V) (f' := d)
      (C := 1 / 2 ^ 43 * x ^ (pw c - 1)) (fun t ht => (hd t ht).1.hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact (hd t ht).2)
      (Set.left_mem_Icc.2 h0) (Set.right_mem_Icc.2 h0)
    have hV0 : V 0 = 0 := by simp only [hV, fresnel_zero]; cases c <;> simp [pw]
    rw [hV0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at hmv
    refine hmv.trans (le_of_eq ?_)
    cases c <;> simp only [pw] <;> ring
  · have h2 : pv Q (x ^ 4) = (Q.headD 0 : ℚ) + x ^ 4 * pv Q.tail (x ^ 4) := by cases Q <;> simp
    have h3 := abs_pv_le (hw h0 hx) Q.tail
    have h4 : |x ^ 4 * pv Q.tail (x ^ 4)| ≤ ((81 / 256 : ℚ) : ℝ) * (pabs Q.tail (81 / 256) : ℚ) := by
      rw [abs_mul]; exact mul_le_mul (hw h0 hx) h3 (abs_nonneg _) (by norm_num)
    push_cast at h4
    rw [h2]; linarith only [o2', (abs_le.1 h4).1]

end Mathri.Special.Fresnel
