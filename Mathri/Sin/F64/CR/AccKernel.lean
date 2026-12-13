/-
The kernel of the accurate path of the correctly rounded binary64 `sin`, in 224-bit fixed point on
natural numbers: a natural number `a` stands for `a / 2^224`.

With `ρ = |θ|` the reduced argument (`θ = φπ/128`, `|φ| ≤ 1/2`) and `a = jπ/128` the table point:

    r ≈ ρ,  z ≈ ρ²,
    u ≈ 1 - cos ρ   = z·(1/2! - z·(1/4! - … - z/14!)),
    v ≈ 1 - sin ρ/ρ = z·(1/3! - z·(1/5! - … - z/13!)),
    sin(a ± ρ) = sin a·(1 - u) ± |cos a|·(r - r·v)·(sign of cos a).

Every product truncates (`c64Mul`), and the Horner schemes never go below zero: their coefficients
decrease and `z ≤ 2^-12`.
-/
module

public import Mathri.Sin.F64.CR.AccRed
public import Mathri.Sin.F64.Core
public import Mathri.Sin.OddPolyApprox
public import Mathri.Real.CosTaylor

@[expose] public section

namespace Mathri.Sin

open Mathri.Sin.F64.CR.AccTableData

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The fixed-point product, truncated. -/
def c64Mul (a b : ℕ) : ℕ := a * b / 2 ^ 224

/-- Horner in `z`: `c₁ - z·(c₂ - z·(… - z·cₙ))`. -/
def c64Hor (z : ℕ) : List ℕ → ℕ
  | [] => 0
  | [c] => c
  | c :: cs => c - c64Mul z (c64Hor z cs)

/-- The same scheme on real numbers. -/
noncomputable def c64HorR (ζ : ℝ) : List ℝ → ℝ
  | [] => 0
  | [c] => c
  | c :: cs => c - ζ * c64HorR ζ cs

/-! ## The product -/

private theorem c64Mul_le (a b : ℕ) : (c64Mul a b : ℝ) ≤ (a : ℝ) * b / 2 ^ 224 := by
  unfold c64Mul
  rw [le_div_iff₀ (by positivity)]
  have := Nat.div_mul_le_self (a * b) (2 ^ 224)
  exact_mod_cast this

private theorem c64Mul_gt (a b : ℕ) : (a : ℝ) * b / 2 ^ 224 < c64Mul a b + 1 := by
  unfold c64Mul
  rw [div_lt_iff₀ (by positivity)]
  have := Nat.lt_div_mul_add (a := a * b) (show 0 < 2 ^ 224 by positivity)
  have h : a * b < (a * b / 2 ^ 224 + 1) * 2 ^ 224 := by rw [add_mul, one_mul]; exact this
  exact_mod_cast h

/-- The truncation error of a product, in fixed point. -/
private theorem c64Mul_err (a b : ℕ) :
    |(c64Mul a b : ℝ) / 2 ^ 224 - (a / 2 ^ 224) * (b / 2 ^ 224)| ≤ 1 / 2 ^ 224 := by
  have h1 := c64Mul_le a b
  have h2 := c64Mul_gt a b
  have hS : (0 : ℝ) < 2 ^ 224 := by positivity
  generalize (2 : ℝ) ^ 224 = S at h1 h2 hS ⊢
  have e : (c64Mul a b : ℝ) / S - a / S * (b / S) = ((c64Mul a b : ℝ) - a * b / S) / S := by
    field_simp
  rw [e, abs_div, abs_of_pos hS, div_le_div_iff_of_pos_right hS, abs_le]
  constructor <;> linarith

/-- A product by a factor at most one does not grow. -/
theorem c64Mul_le_left {a b : ℕ} (hb : b ≤ 2 ^ 224) : c64Mul a b ≤ a := by
  unfold c64Mul
  calc a * b / 2 ^ 224 ≤ a * 2 ^ 224 / 2 ^ 224 := Nat.div_le_div_right (Nat.mul_le_mul_left a hb)
    _ = a := Nat.mul_div_cancel a (by positivity)

theorem c64Mul_le_right {a b : ℕ} (ha : a ≤ 2 ^ 224) : c64Mul a b ≤ b := by
  unfold c64Mul
  calc a * b / 2 ^ 224 ≤ 2 ^ 224 * b / 2 ^ 224 := Nat.div_le_div_right (Nat.mul_le_mul_right b ha)
    _ = b := Nat.mul_div_cancel_left b (by positivity)

/-- The error of a product from the errors of its factors (`|a/S - α| ≤ ea`, `|b/S - β| ≤ eb`). -/
private theorem c64Mul_err2 {a b : ℕ} {α β ea eb : ℝ} (ha : |(a : ℝ) / 2 ^ 224 - α| ≤ ea)
    (hb : |(b : ℝ) / 2 ^ 224 - β| ≤ eb) :
    |(c64Mul a b : ℝ) / 2 ^ 224 - α * β| ≤ 1 / 2 ^ 224 + (b / 2 ^ 224) * ea + |α| * eb := by
  have h0 := c64Mul_err a b
  have hb0 : (0 : ℝ) ≤ b / 2 ^ 224 := by positivity
  have e : (c64Mul a b : ℝ) / 2 ^ 224 - α * β = ((c64Mul a b : ℝ) / 2 ^ 224 - (a / 2 ^ 224) * (b / 2 ^ 224)) +
      ((a / 2 ^ 224 - α) * (b / 2 ^ 224) + α * (b / 2 ^ 224 - β)) := by ring
  rw [e, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add h0 ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul, abs_of_nonneg hb0, mul_comm]; exact mul_le_mul_of_nonneg_left ha hb0
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg α)

/-! ## Horner -/

/-- The coefficients: decreasing naturals, each within `2^-225` of its real counterpart, at most one. -/
def C64Coefs (z : ℕ) : List ℕ → List ℝ → Prop
  | [], [] => True
  | [c], [γ] => c ≤ 2 ^ 224 ∧ |(c : ℝ) / 2 ^ 224 - γ| ≤ 1 / 2 ^ 225 ∧ |γ| ≤ 1
  | c :: c' :: cs, γ :: γs => c ≤ 2 ^ 224 ∧ c' ≤ c ∧ |(c : ℝ) / 2 ^ 224 - γ| ≤ 1 / 2 ^ 225 ∧ |γ| ≤ 1 ∧
      C64Coefs z (c' :: cs) γs
  | _, _ => False

/-- **Horner in fixed point**: for `z/2^224 ≤ 2^-12` within `δ` of `ζ`, `|ζ| ≤ 2^-12`, the result is
at most the leading coefficient and within `2^-222 + 4δ` of the real scheme, which is at most 2. -/
private theorem c64Hor_spec {z : ℕ} {ζ δ : ℝ} (hz : (z : ℝ) / 2 ^ 224 ≤ 1 / 2 ^ 12) (hζ : |ζ| ≤ 1 / 2 ^ 12)
    (hδ : 0 ≤ δ) (hzζ : |(z : ℝ) / 2 ^ 224 - ζ| ≤ δ) :
    ∀ (cs : List ℕ) (γs : List ℝ), C64Coefs z cs γs → cs ≠ [] →
      c64Hor z cs ≤ cs.headD 0 ∧ |c64HorR ζ γs| ≤ 2 ∧
        |(c64Hor z cs : ℝ) / 2 ^ 224 - c64HorR ζ γs| ≤ 1 / 2 ^ 222 + 4 * δ
  | [], _, _, h => absurd rfl h
  | [c], [γ], ⟨_, h2, h3⟩, _ => by
      refine ⟨le_refl _, by simp only [c64HorR]; linarith, ?_⟩
      simp only [c64Hor, c64HorR]
      have : (1 : ℝ) / 2 ^ 225 ≤ 1 / 2 ^ 222 := by norm_num
      linarith
  | c :: c' :: cs, γ :: γs, ⟨h1, h2, h3, h4, h5⟩, _ => by
      obtain ⟨ih1, ih2, ih3⟩ := c64Hor_spec hz hζ hδ hzζ (c' :: cs) γs h5 (List.cons_ne_nil _ _)
      simp only [List.headD] at ih1 ⊢
      have hz1 : z ≤ 2 ^ 224 := by
        have : (z : ℝ) ≤ 2 ^ 224 := by
          have := (div_le_iff₀ (show (0 : ℝ) < 2 ^ 224 by positivity)).1 (hz.trans (by norm_num : (1 : ℝ) / 2 ^ 12 ≤ 1))
          linarith
        exact_mod_cast this
      have hm : c64Mul z (c64Hor z (c' :: cs)) ≤ c := (c64Mul_le_right hz1).trans (ih1.trans h2)
      have hH : c64Hor z (c :: c' :: cs) = c - c64Mul z (c64Hor z (c' :: cs)) := rfl
      have hHR : c64HorR ζ (γ :: γs) = γ - ζ * c64HorR ζ γs := by
        cases γs with
        | nil => simp [C64Coefs] at h5
        | cons _ _ => rfl
      refine ⟨by rw [hH]; exact Nat.sub_le _ _, ?_, ?_⟩
      · rw [hHR]
        have : |ζ * c64HorR ζ γs| ≤ 1 / 2 ^ 12 * 2 := by
          rw [abs_mul]; exact mul_le_mul hζ ih2 (abs_nonneg _) (by positivity)
        have := abs_sub (γ) (ζ * c64HorR ζ γs)
        linarith
      · rw [hH, hHR, Nat.cast_sub hm]
        have hb : (c64Hor z (c' :: cs) : ℝ) / 2 ^ 224 ≤ 1 := by
          have h1' : (c64Hor z (c' :: cs) : ℝ) ≤ 2 ^ 224 := by exact_mod_cast ih1.trans (h2.trans h1)
          rw [div_le_one (by positivity)]; exact h1'
        have hp := c64Mul_err2 hzζ ih3
        have e : ((c : ℝ) - c64Mul z (c64Hor z (c' :: cs))) / 2 ^ 224 - (γ - ζ * c64HorR ζ γs) =
            ((c : ℝ) / 2 ^ 224 - γ) - ((c64Mul z (c64Hor z (c' :: cs)) : ℝ) / 2 ^ 224 - ζ * c64HorR ζ γs) := by
          ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        have hb' : (c64Hor z (c' :: cs) : ℝ) / 2 ^ 224 * δ ≤ δ := by nlinarith
        have hζ' : |ζ| * (1 / 2 ^ 222 + 4 * δ) ≤ 1 / 2 ^ 12 * (1 / 2 ^ 222 + 4 * δ) :=
          mul_le_mul_of_nonneg_right hζ (by positivity)
        rw [mul_comm (c64Hor z (c' :: cs) / 2 ^ 224 : ℝ) δ] at hp
        have hbδ : δ * ((c64Hor z (c' :: cs) : ℝ) / 2 ^ 224) ≤ δ := by linarith
        have : (1 : ℝ) / 2 ^ 225 + 1 / 2 ^ 224 + 1 / 2 ^ 12 * (1 / 2 ^ 222) ≤ 1 / 2 ^ 222 := by norm_num
        nlinarith [abs_nonneg ζ]

/-- `C64Coefs` from facts about each entry, by index. -/
private theorem c64Coefs_of (z : ℕ) : ∀ (cs : List ℕ) (γ : ℕ → ℝ), cs ≠ [] →
    (∀ k < cs.length, cs.getD k 0 ≤ 2 ^ 224 ∧ |(cs.getD k 0 : ℝ) / 2 ^ 224 - γ k| ≤ 1 / 2 ^ 225 ∧
      |γ k| ≤ 1) →
    (∀ k, k + 1 < cs.length → cs.getD (k + 1) 0 ≤ cs.getD k 0) →
    C64Coefs z cs ((List.range cs.length).map γ)
  | [], _, h, _, _ => absurd rfl h
  | [c], γ, _, h, _ => by
      obtain ⟨h1, h2, h3⟩ := h 0 (by simp)
      simp only [List.getD_cons_zero] at h1 h2
      change C64Coefs z [c] [γ 0]
      exact ⟨h1, h2, h3⟩
  | c :: c' :: cs, γ, _, h, hd => by
      obtain ⟨h1, h2, h3⟩ := h 0 (by simp)
      have hrest := c64Coefs_of z (c' :: cs) (fun k => γ (k + 1)) (List.cons_ne_nil _ _)
        (fun k hk => h (k + 1) (by simp at hk ⊢; omega)) (fun k hk => hd (k + 1) (by simp at hk ⊢; omega))
      have hdec := hd 0 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h1 h2 hdec
      rw [show (c :: c' :: cs).length = (c' :: cs).length + 1 from rfl, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      exact ⟨h1, hdec, h2, h3, hrest⟩

private theorem inv_factorial_le_one (n : ℕ) : |(1 : ℝ) / n.factorial| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast Nat.factorial_pos n)]
  exact_mod_cast Nat.factorial_pos n

/-- The cosine coefficients `1/2!, 1/4!, …, 1/14!`. -/
private theorem c64CC_coefs (z : ℕ) :
    C64Coefs z c64CC ((List.range 7).map fun k => 1 / ((2 * k + 2).factorial : ℝ)) := by
  obtain ⟨hl, hc⟩ := c64CC_ok
  rw [List.all_eq_true] at hc
  have := c64Coefs_of z c64CC (fun k => 1 / ((2 * k + 2).factorial : ℝ)) (by decide)
    (fun k hk => by
      have h := hc k (List.mem_range.2 (hl ▸ hk))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.2, c64CoefOK_spec h.1.1, inv_factorial_le_one _⟩)
    (fun k hk => by
      have h := hc k (List.mem_range.2 (by omega))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2)
  rwa [hl] at this

/-- The sine coefficients `1/3!, 1/5!, …, 1/13!`. -/
private theorem c64CS_coefs (z : ℕ) :
    C64Coefs z c64CS ((List.range 6).map fun k => 1 / ((2 * k + 3).factorial : ℝ)) := by
  obtain ⟨hl, hc⟩ := c64CS_ok
  rw [List.all_eq_true] at hc
  have := c64Coefs_of z c64CS (fun k => 1 / ((2 * k + 3).factorial : ℝ)) (by decide)
    (fun k hk => by
      have h := hc k (List.mem_range.2 (hl ▸ hk))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.2, c64CoefOK_spec h.1.1, inv_factorial_le_one _⟩)
    (fun k hk => by
      have h := hc k (List.mem_range.2 (by omega))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2)
  rwa [hl] at this

/-! ## The polynomials against cosine and sine -/

/-- `1 - cos ρ` by its Taylor polynomial through `ρ^14`, in Horner form in `ρ²`. -/
private theorem c64_cos_tail (ρ : ℝ) :
    |ρ ^ 2 * c64HorR (ρ ^ 2) ((List.range 7).map fun k => 1 / ((2 * k + 2).factorial : ℝ)) -
      (1 - Real.cos ρ)| ≤ |ρ| ^ 16 / 20922789888000 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le ρ 15
  rw [show 15 + 1 = 2 * 7 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  simp [List.range_succ, c64HorR, Nat.factorial]
  convert h using 2
  ring

/-- `sin ρ` by its Taylor polynomial through `ρ^13`, as `ρ·(1 - ρ²·H(ρ²))`. -/
private theorem c64_sin_tail (ρ : ℝ) :
    |ρ * (1 - ρ ^ 2 * c64HorR (ρ ^ 2) ((List.range 6).map fun k => 1 / ((2 * k + 3).factorial : ℝ))) -
      Real.sin ρ| ≤ |ρ| ^ 15 / 1307674368000 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le ρ 14
  rw [Finset.sum_range_succ, show 14 = 2 * 6 + 2 by norm_num, Mathri.Kernel.sin_taylor_odd] at h
  have h8 : iteratedDeriv (2 * 6 + 2) Real.sin 0 = 0 := by
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    simp [FloatLib.Numerics.Enclosure.sinCoefficient]
  rw [h8] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  simp [List.range_succ, c64HorR, Nat.factorial]
  rw [abs_sub_comm] at h
  convert h using 2
  ring

/-! ## The table -/

theorem c64T_spec {i : ℕ} (hi : i ≤ 64) :
    c64T.getD i 0 ≤ 2 ^ 224 ∧ |(c64T.getD i 0 : ℝ) / 2 ^ 224 - Real.sin (i * Real.pi / 128)| ≤ 2 / 2 ^ 224 := by
  have h := List.all_eq_true.1 c64T_ok i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, c64EntryOK_spec h.1⟩

/-- The table point of `jj < 128`: `sin(jjπ/128) ≥ 0` from entry `jj` or `128 - jj`, and `|cos(jjπ/128)|`
from entry `64 - jj` or `jj - 64`, with the sign of the cosine. -/
private theorem c64_tab_point {jj : ℕ} (hjj : jj < 128) :
    let iS := if jj ≤ 64 then jj else 128 - jj
    let iC := if jj ≤ 64 then 64 - jj else jj - 64
    iS ≤ 64 ∧ iC ≤ 64 ∧ 0 ≤ Real.sin (jj * Real.pi / 128) ∧
      Real.sin (iS * Real.pi / 128) = Real.sin (jj * Real.pi / 128) ∧
      Real.sin (iC * Real.pi / 128) = |Real.cos (jj * Real.pi / 128)| ∧
      (Real.cos (jj * Real.pi / 128) = if 64 < jj then -|Real.cos (jj * Real.pi / 128)|
        else |Real.cos (jj * Real.pi / 128)|) := by
  intro iS iC
  have hp := Real.pi_pos
  have hj0 : (0 : ℝ) ≤ jj := Nat.cast_nonneg _
  have hj1 : (jj : ℝ) ≤ 127 := by exact_mod_cast Nat.le_of_lt_succ hjj
  set y := (jj : ℝ) * Real.pi / 128 with hy
  have hy0 : 0 ≤ y := by positivity
  have hyπ : y ≤ Real.pi := by rw [hy]; nlinarith
  refine ⟨by simp only [iS]; split_ifs <;> omega, by simp only [iC]; split_ifs <;> omega,
    Real.sin_nonneg_of_nonneg_of_le_pi hy0 hyπ, ?_, ?_, ?_⟩
  · simp only [iS]; split_ifs with h
    · rfl
    · rw [Nat.cast_sub (by omega), show ((128 : ℕ) - (jj : ℝ)) * Real.pi / 128 = Real.pi - y by
        push_cast; rw [hy]; ring, Real.sin_pi_sub]
  · simp only [iC]; split_ifs with h
    · have h' : (jj : ℝ) ≤ 64 := by exact_mod_cast h
      rw [Nat.cast_sub h, show ((64 : ℕ) - (jj : ℝ)) * Real.pi / 128 = Real.pi / 2 - y by
        push_cast; rw [hy]; ring, Real.sin_pi_div_two_sub, abs_of_nonneg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by rw [hy]; nlinarith⟩
    · have h' : (64 : ℝ) < jj := by exact_mod_cast not_le.1 h
      rw [Nat.cast_sub (by omega), show ((jj : ℝ) - (64 : ℕ)) * Real.pi / 128 = y - Real.pi / 2 by
        push_cast; rw [hy]; ring, Real.sin_sub_pi_div_two, abs_of_nonpos]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by rw [hy]; nlinarith) (by linarith)
  · split_ifs with h
    · have h' : (64 : ℝ) < jj := by exact_mod_cast h
      rw [abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le (by rw [hy]; nlinarith) (by linarith)),
        neg_neg]
    · have h' : (jj : ℝ) ≤ 64 := by exact_mod_cast not_lt.1 h
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by rw [hy]; nlinarith⟩)]

/-! ## The kernel -/

/-- The kernel: from the index `j < 256`, the sign `neg` of `φ` and `f ≈ |φ|·2^224`, the magnitude of
`sin(jπ/128 + φπ/128)` in fixed point, and whether the value is negative. -/
def c64Ker (j : ℕ) (neg : Bool) (f : ℕ) : ℕ × Bool :=
  let r := c64Mul f c64PI
  let z := c64Mul r r
  let u := c64Mul z (c64Hor z c64CC)
  let v := c64Mul z (c64Hor z c64CS)
  let sr := r - c64Mul r v
  let jj := j % 128
  let S := c64T.getD (if jj ≤ 64 then jj else 128 - jj) 0
  let C := c64T.getD (if jj ≤ 64 then 64 - jj else jj - 64) 0
  let a := S - c64Mul S u
  let b := c64Mul C sr
  let s0 := decide (128 ≤ j)
  if neg = decide (64 < jj) then (a + b, s0)
  else if a < b then (b - a, !s0) else (a - b, s0)

/-- The reduced argument in fixed point: `r ≈ ρ`, `z ≈ ρ²`, with `ρ = σ·φπ/128` (`σ` the sign the
reduction chose), all small. -/
private theorem c64_rz {f : ℕ} {ρ ψ : ℝ} (hψ : |ψ| ≤ 1 / 2 + 1 / 2 ^ 227)
    (hfψ : |(f : ℝ) / 2 ^ 224 - ψ| ≤ 1 / 2 ^ 223) (hρ : ρ = ψ * (Real.pi / 128)) :
    let r := c64Mul f c64PI
    let z := c64Mul r r
    |ρ| ≤ 1 / 81 ∧ r ≤ 2 ^ 224 ∧ (r : ℝ) / 2 ^ 224 ≤ 1 / 80 ∧ |(r : ℝ) / 2 ^ 224 - ρ| ≤ 1 / 2 ^ 222 ∧
      z ≤ 2 ^ 224 ∧ (z : ℝ) / 2 ^ 224 ≤ 1 / 2 ^ 12 ∧ |(z : ℝ) / 2 ^ 224 - ρ ^ 2| ≤ 1 / 2 ^ 222 := by
  intro r z
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  obtain ⟨hP1, hP2⟩ := c64PiOK_spec c64PI_ok
  have hP : |(c64PI : ℝ) / 2 ^ 224 - Real.pi / 128| ≤ 1 / 2 ^ 224 := by
    rw [abs_le]; constructor <;> [skip; linarith]
    have : ((c64PI : ℝ) + 1) / 2 ^ 224 = (c64PI : ℝ) / 2 ^ 224 + 1 / 2 ^ 224 := by ring
    linarith
  have hP0 : (c64PI : ℝ) / 2 ^ 224 ≤ 1 / 40 := hP1.trans (by linarith)
  have hρ1 : |ρ| ≤ 1 / 81 := by
    rw [hρ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    calc |ψ| * (Real.pi / 128) ≤ (1 / 2 + 1 / 2 ^ 227) * (3.15 / 128) :=
          mul_le_mul hψ (by linarith) (by positivity) (by positivity)
      _ ≤ 1 / 81 := by norm_num
  have hr := c64Mul_err2 hfψ hP
  rw [← hρ] at hr
  have hr' : |(r : ℝ) / 2 ^ 224 - ρ| ≤ 1 / 2 ^ 222 := by
    refine hr.trans ?_
    have h1 : (c64PI : ℝ) / 2 ^ 224 * (1 / 2 ^ 223) ≤ 1 / 40 * (1 / 2 ^ 223) :=
      mul_le_mul_of_nonneg_right hP0 (by positivity)
    have h2 : |ψ| * (1 / 2 ^ 224) ≤ (1 / 2 + 1 / 2 ^ 227) * (1 / 2 ^ 224) :=
      mul_le_mul_of_nonneg_right hψ (by positivity)
    have : (1 : ℝ) / 2 ^ 224 + 1 / 40 * (1 / 2 ^ 223) + (1 / 2 + 1 / 2 ^ 227) * (1 / 2 ^ 224) ≤ 1 / 2 ^ 222 := by
      norm_num
    linarith
  have hr80 : (r : ℝ) / 2 ^ 224 ≤ 1 / 80 := by
    have := (abs_le.1 hr').2
    have := (abs_le.1 hρ1).2
    have : (1 : ℝ) / 81 + 1 / 2 ^ 222 ≤ 1 / 80 := by norm_num
    linarith
  have hrS : r ≤ 2 ^ 224 := by
    have : (r : ℝ) ≤ 2 ^ 224 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 2 ^ 224 by positivity)).1 (hr80.trans (by norm_num : (1 : ℝ) / 80 ≤ 1))
      linarith
    exact_mod_cast this
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / 2 ^ 224 := by positivity
  have hz := c64Mul_err2 hr' hr'
  have hzle : (z : ℝ) / 2 ^ 224 ≤ 1 / 2 ^ 12 := by
    have h1 := c64Mul_le r r
    have h2 : (r : ℝ) * r / 2 ^ 224 / 2 ^ 224 = ((r : ℝ) / 2 ^ 224) * ((r : ℝ) / 2 ^ 224) := by ring
    calc (z : ℝ) / 2 ^ 224 ≤ (r : ℝ) * r / 2 ^ 224 / 2 ^ 224 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = ((r : ℝ) / 2 ^ 224) * ((r : ℝ) / 2 ^ 224) := h2
      _ ≤ 1 / 80 * (1 / 80) := mul_le_mul hr80 hr80 hr0 (by norm_num)
      _ ≤ _ := by norm_num
  refine ⟨hρ1, hrS, hr80, hr', ?_, hzle, ?_⟩
  · have : (z : ℝ) ≤ 2 ^ 224 := by
      have := (div_le_iff₀ (show (0 : ℝ) < 2 ^ 224 by positivity)).1 (hzle.trans (by norm_num : (1 : ℝ) / 2 ^ 12 ≤ 1))
      linarith
    exact_mod_cast this
  · rw [pow_two]
    refine hz.trans ?_
    have h1 : (r : ℝ) / 2 ^ 224 * (1 / 2 ^ 222) ≤ 1 / 80 * (1 / 2 ^ 222) :=
      mul_le_mul_of_nonneg_right hr80 (by positivity)
    have h2 : |ρ| * (1 / 2 ^ 222) ≤ 1 / 81 * (1 / 2 ^ 222) := mul_le_mul_of_nonneg_right hρ1 (by positivity)
    have : (1 : ℝ) / 2 ^ 224 + 1 / 80 * (1 / 2 ^ 222) + 1 / 81 * (1 / 2 ^ 222) ≤ 1 / 2 ^ 222 := by norm_num
    linarith

/-- The polynomials: `u ≈ 1 - cos ρ`, `sr ≈ sin ρ`. -/
private theorem c64_poly {r z : ℕ} {ρ : ℝ} (hρ1 : |ρ| ≤ 1 / 81) (hrS : r ≤ 2 ^ 224)
    (hr' : |(r : ℝ) / 2 ^ 224 - ρ| ≤ 1 / 2 ^ 222) (hzS : z ≤ 2 ^ 224) (hzle : (z : ℝ) / 2 ^ 224 ≤ 1 / 2 ^ 12)
    (hz' : |(z : ℝ) / 2 ^ 224 - ρ ^ 2| ≤ 1 / 2 ^ 222) :
    let u := c64Mul z (c64Hor z c64CC)
    let v := c64Mul z (c64Hor z c64CS)
    let sr := r - c64Mul r v
    u ≤ 2 ^ 224 ∧ |(u : ℝ) / 2 ^ 224 - (1 - Real.cos ρ)| ≤ 1 / 2 ^ 219 + |ρ| ^ 16 / 20922789888000 ∧
      sr ≤ 2 ^ 224 ∧ |(sr : ℝ) / 2 ^ 224 - Real.sin ρ| ≤ 1 / 2 ^ 219 + |ρ| ^ 15 / 1307674368000 := by
  intro u v sr
  have hρ2 : |ρ ^ 2| ≤ 1 / 2 ^ 12 := by
    rw [abs_pow]
    calc |ρ| ^ 2 ≤ (1 / 81) ^ 2 := pow_le_pow_left₀ (abs_nonneg ρ) hρ1 2
      _ ≤ _ := by norm_num
  have hρ2' : ρ ^ 2 ≤ 1 / 2 ^ 12 := (le_abs_self _).trans hρ2
  have hδ : (0 : ℝ) ≤ 1 / 2 ^ 222 := by positivity
  -- one Horner scheme and its product by `z`
  have tail : ∀ (cs : List ℕ) (γs : List ℝ), C64Coefs z cs γs → cs ≠ [] →
      c64Mul z (c64Hor z cs) ≤ z ∧
        |(c64Mul z (c64Hor z cs) : ℝ) / 2 ^ 224 - ρ ^ 2 * c64HorR (ρ ^ 2) γs| ≤ 1 / 2 ^ 220 := by
    intro cs γs hc hne
    obtain ⟨h1, h2, h3⟩ := c64Hor_spec hzle hρ2 hδ hz' cs γs hc hne
    have hhead : cs.headD 0 ≤ 2 ^ 224 := by
      match cs, γs, hc with
      | [c], [_], ⟨h, _⟩ => exact h
      | _ :: _ :: _, _ :: _, ⟨h, _⟩ => exact h
    have hH : c64Hor z cs ≤ 2 ^ 224 := h1.trans hhead
    refine ⟨c64Mul_le_left hH, ?_⟩
    have hp := c64Mul_err2 hz' h3
    refine hp.trans ?_
    have hb : (c64Hor z cs : ℝ) / 2 ^ 224 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hH
    have e1 : (c64Hor z cs : ℝ) / 2 ^ 224 * (1 / 2 ^ 222) ≤ 1 / 2 ^ 222 := by
      have := mul_le_mul_of_nonneg_right hb hδ; linarith
    have e2 : |ρ ^ 2| * (1 / 2 ^ 222 + 4 * (1 / 2 ^ 222)) ≤ 1 / 2 ^ 12 * (5 / 2 ^ 222) := by
      rw [show (1 : ℝ) / 2 ^ 222 + 4 * (1 / 2 ^ 222) = 5 / 2 ^ 222 by ring]
      exact mul_le_mul_of_nonneg_right hρ2 (by positivity)
    have : (1 : ℝ) / 2 ^ 224 + 1 / 2 ^ 222 + 1 / 2 ^ 12 * (5 / 2 ^ 222) ≤ 1 / 2 ^ 220 := by norm_num
    linarith
  obtain ⟨hu1, hu2⟩ := tail c64CC _ (c64CC_coefs z) (by decide)
  obtain ⟨hv1, hv2⟩ := tail c64CS _ (c64CS_coefs z) (by decide)
  have hc := c64_cos_tail ρ
  have hs := c64_sin_tail ρ
  set Hs := c64HorR (ρ ^ 2) ((List.range 6).map fun k => 1 / ((2 * k + 3).factorial : ℝ))
  have hvS : v ≤ 2 ^ 224 := hv1.trans hzS
  have hrv : c64Mul r v ≤ r := c64Mul_le_left hvS
  refine ⟨hu1.trans hzS, ?_, (Nat.sub_le _ _).trans hrS, ?_⟩
  · have e : (u : ℝ) / 2 ^ 224 - (1 - Real.cos ρ) =
        ((u : ℝ) / 2 ^ 224 - ρ ^ 2 * c64HorR (ρ ^ 2) ((List.range 7).map fun k => 1 / ((2 * k + 2).factorial : ℝ))) +
        (ρ ^ 2 * c64HorR (ρ ^ 2) ((List.range 7).map fun k => 1 / ((2 * k + 2).factorial : ℝ)) - (1 - Real.cos ρ)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : (1 : ℝ) / 2 ^ 220 ≤ 1 / 2 ^ 219 := by norm_num
    linarith
  · -- `sr = r - r·v ≈ ρ - ρ·(ρ²Hs) = ρ(1 - ρ²Hs) ≈ sin ρ`
    have hmul := c64Mul_err2 hr' hv2
    have hvb : (v : ℝ) / 2 ^ 224 ≤ 1 / 2 ^ 12 := by
      have : (v : ℝ) ≤ z := by exact_mod_cast hv1
      exact (div_le_div_of_nonneg_right this (by positivity)).trans hzle
    have e : (sr : ℝ) / 2 ^ 224 - Real.sin ρ =
        ((r : ℝ) / 2 ^ 224 - ρ) - ((c64Mul r v : ℝ) / 2 ^ 224 - ρ * (ρ ^ 2 * Hs)) +
          (ρ * (1 - ρ ^ 2 * Hs) - Real.sin ρ) := by
      simp only [sr]; rw [Nat.cast_sub hrv]; ring
    rw [e]
    have hA := (abs_sub ((r : ℝ) / 2 ^ 224 - ρ) ((c64Mul r v : ℝ) / 2 ^ 224 - ρ * (ρ ^ 2 * Hs))).trans
      (add_le_add hr' hmul)
    refine (abs_add_le _ _).trans ?_
    · have h1 : (v : ℝ) / 2 ^ 224 * (1 / 2 ^ 222) ≤ 1 / 2 ^ 12 * (1 / 2 ^ 222) :=
        mul_le_mul_of_nonneg_right hvb hδ
      have h2 : |ρ| * (1 / 2 ^ 220) ≤ 1 / 81 * (1 / 2 ^ 220) := mul_le_mul_of_nonneg_right hρ1 (by positivity)
      have : (1 : ℝ) / 2 ^ 222 + (1 / 2 ^ 224 + 1 / 2 ^ 12 * (1 / 2 ^ 222) + 1 / 81 * (1 / 2 ^ 220)) ≤
          1 / 2 ^ 219 := by norm_num
      linarith [hA, hs]

private theorem c64_sign_mul (neg : Bool) (p : Prop) [Decidable p] :
    (if neg then -1 else 1 : ℝ) * (if p then -1 else 1) = if neg = decide p then 1 else -1 := by
  cases neg <;> by_cases h : p <;> simp [h]

set_option maxHeartbeats 1000000 in
/-- **The kernel's error**, absolute: for `j < 256` and `±f/2^224` within `2^-223` of `φ`,
`|φ| ≤ 1/2 + 2^-227`, the signed result is within `2^-217 + 2^-145·|sin(jπ/128)| + 2^-128·|θ|` of
`sin(jπ/128 + θ)`, `θ = φπ/128`. -/
theorem c64Ker_spec {j : ℕ} {neg : Bool} {f : ℕ} {φ : ℝ} (hj : j < 256)
    (hφ : |φ| ≤ 1 / 2 + 1 / 2 ^ 227)
    (hfφ : |(if neg then -(f : ℝ) else f) / 2 ^ 224 - φ| ≤ 1 / 2 ^ 223) :
    let R := c64Ker j neg f
    |(if R.2 then -(R.1 : ℝ) else R.1) / 2 ^ 224 - Real.sin (j * Real.pi / 128 + φ * (Real.pi / 128))| ≤
      1 / 2 ^ 217 + |Real.sin (j * Real.pi / 128)| / 2 ^ 145 + |φ * (Real.pi / 128)| / 2 ^ 128 := by
  intro R
  -- the sign chosen by the reduction
  set σ : ℝ := if neg then -1 else 1 with hσ
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  set ψ := σ * φ with hψ
  have hψ1 : |ψ| ≤ 1 / 2 + 1 / 2 ^ 227 := by rw [hψ, abs_mul, hσ1, one_mul]; exact hφ
  have hfψ : |(f : ℝ) / 2 ^ 224 - ψ| ≤ 1 / 2 ^ 223 := by
    have e : (if neg then -(f : ℝ) else f) / 2 ^ 224 - φ = σ * ((f : ℝ) / 2 ^ 224 - ψ) := by
      rw [hψ, mul_sub, ← mul_assoc, hσ2, one_mul, hσ]; split_ifs <;> ring
    rw [e, abs_mul, hσ1, one_mul] at hfφ; exact hfφ
  set ρ := ψ * (Real.pi / 128) with hρ
  have hθ : φ * (Real.pi / 128) = σ * ρ := by rw [hρ, hψ, ← mul_assoc, ← mul_assoc, hσ2, one_mul]
  obtain ⟨hρ1, hrS, -, hr', hzS, hzle, hz'⟩ := c64_rz hψ1 hfψ hρ
  set r := c64Mul f c64PI
  set z := c64Mul r r
  obtain ⟨huS, hu, hsrS, hsr⟩ := c64_poly hρ1 hrS hr' hzS hzle hz'
  set u := c64Mul z (c64Hor z c64CC)
  set v := c64Mul z (c64Hor z c64CS)
  set sr := r - c64Mul r v
  -- the table point
  set jj := j % 128 with hjj
  have hjj1 : jj < 128 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hiS, hiC, hsa0, hsa, hca, hcs⟩ := c64_tab_point hjj1
  set iS := if jj ≤ 64 then jj else 128 - jj
  set iC := if jj ≤ 64 then 64 - jj else jj - 64
  obtain ⟨hSS, hSe⟩ := c64T_spec hiS
  obtain ⟨hCS, hCe⟩ := c64T_spec hiC
  rw [hsa] at hSe
  rw [hca] at hCe
  set St := c64T.getD iS 0
  set Ct := c64T.getD iC 0
  set sa := Real.sin (jj * Real.pi / 128)
  set ca := Real.cos (jj * Real.pi / 128)
  -- `a ≈ sin a·cos ρ`
  have hSu : c64Mul St u ≤ St := c64Mul_le_left huS
  have hub : (u : ℝ) / 2 ^ 224 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast huS
  have hsrb : (sr : ℝ) / 2 ^ 224 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hsrS
  have hsa1 : |sa| ≤ 1 := Real.abs_sin_le_one _
  have hca1 : |ca| ≤ 1 := Real.abs_cos_le_one _
  set c16 := |ρ| ^ 16 / 20922789888000
  set c15 := |ρ| ^ 15 / 1307674368000
  have hc16 : 0 ≤ c16 := by positivity
  have hc15 : 0 ≤ c15 := by positivity
  have eA : |((St - c64Mul St u : ℕ) : ℝ) / 2 ^ 224 - sa * Real.cos ρ| ≤ 1 / 2 ^ 218 + sa * c16 := by
    have hm := c64Mul_err2 hSe hu
    have e : ((St - c64Mul St u : ℕ) : ℝ) / 2 ^ 224 - sa * Real.cos ρ =
        ((St : ℝ) / 2 ^ 224 - sa) - ((c64Mul St u : ℝ) / 2 ^ 224 - sa * (1 - Real.cos ρ)) := by
      rw [Nat.cast_sub hSu]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 : (u : ℝ) / 2 ^ 224 * (2 / 2 ^ 224) ≤ 2 / 2 ^ 224 := by
      have := mul_le_mul_of_nonneg_right hub (show (0 : ℝ) ≤ 2 / 2 ^ 224 by positivity); linarith
    have h2 : |sa| * (1 / 2 ^ 219 + c16) ≤ 1 / 2 ^ 219 + sa * c16 := by
      rw [abs_of_nonneg hsa0]
      have : sa * (1 / 2 ^ 219) ≤ 1 / 2 ^ 219 := by
        have := mul_le_mul_of_nonneg_right ((le_abs_self sa).trans hsa1) (show (0 : ℝ) ≤ 1 / 2 ^ 219 by positivity)
        linarith
      linarith [mul_add sa (1 / 2 ^ 219) c16]
    have : (2 : ℝ) / 2 ^ 224 + (1 / 2 ^ 224 + 2 / 2 ^ 224 + 1 / 2 ^ 219) ≤ 1 / 2 ^ 218 := by norm_num
    linarith
  have eB : |(c64Mul Ct sr : ℝ) / 2 ^ 224 - |ca| * Real.sin ρ| ≤ 1 / 2 ^ 218 + c15 := by
    have hm := c64Mul_err2 hCe hsr
    refine hm.trans ?_
    have h1 : (sr : ℝ) / 2 ^ 224 * (2 / 2 ^ 224) ≤ 2 / 2 ^ 224 := by
      have := mul_le_mul_of_nonneg_right hsrb (show (0 : ℝ) ≤ 2 / 2 ^ 224 by positivity); linarith
    have h2 : |(|ca|)| * (1 / 2 ^ 219 + c15) ≤ 1 / 2 ^ 219 + c15 := by
      rw [abs_abs]
      have := mul_le_mul_of_nonneg_right hca1 (show (0 : ℝ) ≤ 1 / 2 ^ 219 + c15 by positivity)
      linarith
    have : (1 : ℝ) / 2 ^ 224 + 2 / 2 ^ 224 + 1 / 2 ^ 219 ≤ 1 / 2 ^ 218 := by norm_num
    linarith
  -- the value at `jj`, signed
  have hTjj : Real.sin (jj * Real.pi / 128 + σ * ρ) =
      sa * Real.cos ρ + σ * (if 64 < jj then -1 else 1) * (|ca| * Real.sin ρ) := by
    rw [Real.sin_add]
    have hcosσ : Real.cos (σ * ρ) = Real.cos ρ := by
      rw [hσ]; split_ifs <;> simp [Real.cos_neg]
    have hsinσ : Real.sin (σ * ρ) = σ * Real.sin ρ := by
      rw [hσ]; split_ifs <;> simp [Real.sin_neg]
    rw [hcosσ, hsinσ]
    change sa * Real.cos ρ + ca * (σ * Real.sin ρ) = _
    have hk : ca = (if 64 < jj then -1 else 1) * |ca| := by
      split_ifs at hcs ⊢ <;> linarith
    calc sa * Real.cos ρ + ca * (σ * Real.sin ρ) =
        sa * Real.cos ρ + ((if 64 < jj then -1 else 1) * |ca|) * (σ * Real.sin ρ) := by rw [← hk]
      _ = _ := by ring
  set a := St - c64Mul St u
  set b := c64Mul Ct sr
  set s0 := decide (128 ≤ j)
  have hR : R = if neg = decide (64 < jj) then (a + b, s0)
      else if a < b then (b - a, !s0) else (a - b, s0) := rfl
  -- the signed value before the final sign, and its error
  obtain ⟨V0, hV0, hVerr⟩ : ∃ V0 : ℝ, (if R.2 then -(R.1 : ℝ) else R.1) / 2 ^ 224 = (if s0 then -V0 else V0) ∧
      |V0 - Real.sin (jj * Real.pi / 128 + σ * ρ)| ≤ 1 / 2 ^ 217 + sa * c16 + c15 := by
    rw [hTjj]
    have hab : (1 : ℝ) / 2 ^ 218 + sa * c16 + (1 / 2 ^ 218 + c15) = 1 / 2 ^ 217 + sa * c16 + c15 := by
      ring
    by_cases hn : neg = decide (64 < jj)
    · refine ⟨((a + b : ℕ) : ℝ) / 2 ^ 224, ?_, ?_⟩
      · rw [hR, ite_eq_left hn]; simp only; split_ifs <;> ring
      · have hsk : σ * (if 64 < jj then -1 else 1) = 1 := by
          rw [hσ, c64_sign_mul, ite_eq_left hn]
        rw [hsk, one_mul]
        have e : ((a + b : ℕ) : ℝ) / 2 ^ 224 - (sa * Real.cos ρ + |ca| * Real.sin ρ) =
            ((a : ℝ) / 2 ^ 224 - sa * Real.cos ρ) + ((b : ℝ) / 2 ^ 224 - |ca| * Real.sin ρ) := by
          push_cast; ring
        rw [e, ← hab]
        exact (abs_add_le _ _).trans (add_le_add eA eB)
    · have hsk : σ * (if 64 < jj then -1 else 1) = -1 := by
        rw [hσ, c64_sign_mul, ite_eq_right hn]
      refine ⟨(a : ℝ) / 2 ^ 224 - (b : ℝ) / 2 ^ 224, ?_, ?_⟩
      · rw [hR, ite_eq_right hn]
        by_cases hab' : a < b
        · rw [ite_eq_left hab']
          dsimp only
          rw [Nat.cast_sub hab'.le]
          rcases Bool.eq_false_or_eq_true s0 with h | h <;> rw [h] <;>
            simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;> ring
        · rw [ite_eq_right hab']
          dsimp only
          rw [Nat.cast_sub (not_lt.1 hab')]
          rcases Bool.eq_false_or_eq_true s0 with h | h <;> rw [h] <;>
            simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring
      · rw [hsk]
        have e : (a : ℝ) / 2 ^ 224 - (b : ℝ) / 2 ^ 224 - (sa * Real.cos ρ + -1 * (|ca| * Real.sin ρ)) =
            ((a : ℝ) / 2 ^ 224 - sa * Real.cos ρ) - ((b : ℝ) / 2 ^ 224 - |ca| * Real.sin ρ) := by ring
        rw [e, ← hab]
        exact (abs_sub _ _).trans (add_le_add eA eB)
  -- the final sign: `sin(jπ/128 + θ) = ±sin(jjπ/128 + θ)`
  have hjsplit : Real.sin (j * Real.pi / 128 + φ * (Real.pi / 128)) =
      if s0 then -Real.sin (jj * Real.pi / 128 + σ * ρ) else Real.sin (jj * Real.pi / 128 + σ * ρ) := by
    rw [hθ]
    have hd := Nat.div_add_mod j 128
    by_cases h128 : 128 ≤ j
    · have hq : j / 128 = 1 := by omega
      rw [hq] at hd
      have : (j : ℝ) * Real.pi / 128 + σ * ρ = (jj * Real.pi / 128 + σ * ρ) + Real.pi := by
        rw [← hd]; push_cast; ring
      rw [this, Real.sin_add_pi, ite_eq_left (decide_eq_true h128)]
    · have hq : j / 128 = 0 := by omega
      rw [hq] at hd
      have : (j : ℝ) * Real.pi / 128 = jj * Real.pi / 128 := by rw [← hd]; push_cast; ring
      rw [this, ite_eq_right (fun h => h128 (of_decide_eq_true h))]
  rw [hV0, hjsplit]
  have hfin : |V0 - Real.sin (jj * Real.pi / 128 + σ * ρ)| ≤
      1 / 2 ^ 217 + |Real.sin (j * Real.pi / 128)| / 2 ^ 145 + |φ * (Real.pi / 128)| / 2 ^ 128 := by
    refine hVerr.trans ?_
    -- `|sin(jπ/128)| = sa`
    have hsaj : |Real.sin (j * Real.pi / 128)| = sa := by
      have hd := Nat.div_add_mod j 128
      by_cases h128 : 128 ≤ j
      · have hq : j / 128 = 1 := by omega
        rw [hq] at hd
        have : (j : ℝ) * Real.pi / 128 = jj * Real.pi / 128 + Real.pi := by rw [← hd]; push_cast; ring
        rw [this, Real.sin_add_pi, abs_neg, abs_of_nonneg hsa0]
      · have hq : j / 128 = 0 := by omega
        rw [hq] at hd
        have : (j : ℝ) * Real.pi / 128 = jj * Real.pi / 128 := by rw [← hd]; push_cast; ring
        rw [this, abs_of_nonneg hsa0]
    have hθρ : |φ * (Real.pi / 128)| = |ρ| := by rw [hθ, abs_mul, hσ1, one_mul]
    rw [hsaj, hθρ]
    have h16 : c16 ≤ 1 / 2 ^ 145 := by
      have : |ρ| ^ 16 ≤ (1 / 81) ^ 16 := pow_le_pow_left₀ (abs_nonneg ρ) hρ1 16
      calc c16 ≤ (1 / 81) ^ 16 / 20922789888000 := div_le_div_of_nonneg_right this (by norm_num)
        _ ≤ _ := by norm_num
    have h15 : c15 ≤ |ρ| / 2 ^ 128 := by
      have h14 : |ρ| ^ 14 ≤ (1 / 81) ^ 14 := pow_le_pow_left₀ (abs_nonneg ρ) hρ1 14
      have : |ρ| ^ 15 = |ρ| * |ρ| ^ 14 := by ring
      calc c15 = |ρ| * |ρ| ^ 14 / 1307674368000 := by rw [← this]
        _ ≤ |ρ| * (1 / 81) ^ 14 / 1307674368000 := by gcongr
        _ ≤ |ρ| / 2 ^ 128 := by
          rw [mul_div_assoc, div_eq_mul_one_div |ρ| (2 ^ 128)]
          exact mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg ρ)
    have : sa * c16 ≤ sa / 2 ^ 145 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h16 hsa0
    linarith
  split_ifs
  · rw [show -V0 - -Real.sin (jj * Real.pi / 128 + σ * ρ) = -(V0 - Real.sin (jj * Real.pi / 128 + σ * ρ)) by ring,
      abs_neg]
    exact hfin
  · exact hfin

end Mathri.Sin
