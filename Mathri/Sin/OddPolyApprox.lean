/-
The approximation error of the odd polynomial kernel against `sin`, for any degree.

With `t = x²` the kernel polynomial is `x·(1 + t·Q(t))` and the sine Taylor polynomial through
`x^(2N+1)` is `x·(1 + Σ_{j<N} (-1)^(j+1) t^(j+1)/(2j+3)!)`, so their difference is `x·q(t)` with

    q(t) = t·Q(t) - Σ_{j<N} (-1)^(j+1) t^(j+1) / (2j+3)!.

A bound on `|q|` over `[0, B²]` (an instance proves it with `interval` and SOS certificates) plus
the Lagrange remainder gives a bound relative to `|x|`.
-/
module

public import Mathri.Sin.F32.OddPoly

@[expose] public section

namespace Mathri.Kernel

open Finset

/-- The sine Taylor polynomial through `x^(2N+1)`, by its nonzero terms. -/
theorem sin_taylor_odd (x : ℝ) (N : ℕ) :
    ∑ i ∈ range (2 * N + 2), iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) =
      ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * x ^ (2 * j + 1) := by
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
  induction N with
  | zero => simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient]
  | succ N ih =>
    rw [show 2 * (N + 1) + 2 = 2 * N + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ (N + 1)]
    have h0 : FloatLib.Numerics.Enclosure.sinCoefficient (2 * N + 2) = 0 := by
      unfold FloatLib.Numerics.Enclosure.sinCoefficient; rw [ite_eq_left (by omega)]
    have h1 : FloatLib.Numerics.Enclosure.sinCoefficient (2 * N + 2 + 1) = (-1) ^ (N + 1) := by
      unfold FloatLib.Numerics.Enclosure.sinCoefficient
      rw [ite_eq_right (by omega), show (2 * N + 2 + 1) / 2 = N + 1 by omega]
    rw [h0, h1, show 2 * (N + 1) + 1 = 2 * N + 2 + 1 by ring]
    push_cast
    ring

/-- The residual `q(t)`: the kernel polynomial minus the Taylor polynomial, divided by `x`. -/
noncomputable def oddResid (c : ℝ) (cs : List ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t * hornerR t c cs - ∑ j ∈ range N,
    (-1 : ℝ) ^ (j + 1) / ((2 * (j + 1) + 1).factorial : ℝ) * t ^ (j + 1)

/-- The kernel's approximation error at each point, relative to `|x|`. -/
theorem oddPoly_approx (c : ℝ) (cs : List ℝ) (N : ℕ) {B : ℝ} (x : ℝ) (hx : |x| ≤ B) :
    |oddPolyR c cs x - Real.sin x| ≤
      |x| * (|oddResid c cs N (x ^ 2)| + B ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ)) := by
  have hT := Mathri.Real.abs_sin_sub_taylor_le x (2 * N + 2)
  rw [sum_range_succ, sin_taylor_odd] at hT
  have h0 : iteratedDeriv (2 * N + 2) Real.sin 0 = 0 := by
    rw [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
    unfold FloatLib.Numerics.Enclosure.sinCoefficient; rw [ite_eq_left (by omega)]; simp
  rw [h0, zero_mul, zero_div, add_zero] at hT
  have key : oddPolyR c cs x - Real.sin x = x * oddResid c cs N (x ^ 2) +
      (∑ j ∈ range (N + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * x ^ (2 * j + 1) -
        Real.sin x) := by
    have hs : ∑ j ∈ range (N + 1), (-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ) * x ^ (2 * j + 1) =
        x + x * ∑ j ∈ range N,
          (-1 : ℝ) ^ (j + 1) / ((2 * (j + 1) + 1).factorial : ℝ) * (x ^ 2) ^ (j + 1) := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun j _ => by ring
    rw [hs, oddResid, oddPolyR]
    ring
  have hrem : |x| ^ (2 * N + 2 + 1) / ((2 * N + 2 + 1).factorial : ℝ) ≤
      |x| * (B ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ)) := by
    rw [show 2 * N + 2 + 1 = 2 * N + 3 by ring, show |x| ^ (2 * N + 3) / ((2 * N + 3).factorial : ℝ)
      = |x| * (|x| ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ)) by ring]
    gcongr
  rw [key]
  calc |x * oddResid c cs N (x ^ 2) + _| ≤ |x * oddResid c cs N (x ^ 2)| + |_ - Real.sin x| :=
        abs_add_le _ _
    _ ≤ |x| * |oddResid c cs N (x ^ 2)| + |x| * (B ^ (2 * N + 2) / ((2 * N + 3).factorial : ℝ)) := by
        rw [abs_mul]; rw [abs_sub_comm] at hT
        exact add_le_add (le_refl _) (hT.trans hrem)
    _ = _ := by ring

end Mathri.Kernel

/-! ## No overflow, for small coefficients -/

namespace Mathri.Kernel

open Mathri.F32

theorem kEs_le {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 16) : 0 ≤ kEs S ∧ kEs S ≤ 1 := by
  unfold kEs
  rw [u_eq, η_eq]
  constructor
  · positivity
  · linarith

private theorem u_le_one : u ≤ 1 := by rw [u_eq]; norm_num

theorem horner_small {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 16) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 1 → (∀ d ∈ cs, |d| ≤ 1) →
      |hornerR S c cs| ≤ 64 ^ cs.length ∧ hornerE S (kEs S) c cs ≤ 64 ^ cs.length ∧
        hornerSafe S (kEs S) c cs ∧ cs.length ≤ 19
      ∨ 19 < cs.length
  | c, [], hc, _ => Or.inl ⟨by simpa [hornerR] using hc, by simp [hornerE], trivial, by simp⟩
  | c, d :: ds, hc, hds => by
    rcases horner_small hS0 hS d ds (hds d (by simp)) (fun e he => hds e (by simp [he])) with
      ⟨hR, hE, hsafe, hlen⟩ | hlen
    · by_cases hl : 19 < (d :: ds).length
      · exact Or.inr hl
      left
      obtain ⟨hes0, hes⟩ := kEs_le hS0 hS
      have hE0 := hornerE_nonneg S (kEs S) hes0 d ds
      have hu0 : (0 : ℝ) ≤ u := by positivity
      have hu1 := u_le_one
      have hp : (1 : ℝ) ≤ 64 ^ ds.length := one_le_pow₀ (by norm_num)
      have hP : (64 : ℝ) ^ (d :: ds).length = 64 * 64 ^ ds.length := by simp [pow_succ]; ring
      have hSR : |S * hornerR S d ds + c| ≤ 16 * 64 ^ ds.length + 1 := by
        calc |S * hornerR S d ds + c| ≤ S * |hornerR S d ds| + |c| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hS0]
          _ ≤ 16 * 64 ^ ds.length + 1 := by gcongr
      have hX : (|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds| ≤
          18 * 64 ^ ds.length := by
        rw [abs_of_nonneg hS0]
        have h1 : (S + kEs S) * hornerE S (kEs S) d ds ≤ 17 * 64 ^ ds.length := by
          calc _ ≤ 17 * hornerE S (kEs S) d ds :=
                mul_le_mul_of_nonneg_right (by linarith) hE0
            _ ≤ 17 * 64 ^ ds.length := by linarith
        have h2 : kEs S * |hornerR S d ds| ≤ 64 ^ ds.length := by
          calc _ ≤ 1 * |hornerR S d ds| := mul_le_mul_of_nonneg_right hes (abs_nonneg _)
            _ ≤ 64 ^ ds.length := by linarith
        linarith
      have hX0 : 0 ≤ (|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds| := by
        positivity
      refine ⟨?_, ?_, ⟨hsafe, ?_⟩, by simpa using hl⟩
      · simp only [hornerR, List.length_cons]; rw [pow_succ]; linarith
      · simp only [hornerE, List.length_cons]; rw [pow_succ]
        have : u * (|S * hornerR S d ds + c| +
            ((|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds|)) ≤
            34 * 64 ^ ds.length + 1 := by
          calc _ ≤ 1 * (|S * hornerR S d ds + c| +
                ((|S| + kEs S) * hornerE S (kEs S) d ds + kEs S * |hornerR S d ds|)) :=
                mul_le_mul_of_nonneg_right hu1 (by positivity)
            _ ≤ 34 * 64 ^ ds.length + 1 := by linarith
        have hη : η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
        linarith
      · have hl' : ds.length ≤ 18 := by simp at hl; omega
        have : (64 : ℝ) ^ ds.length ≤ 64 ^ 18 := pow_le_pow_right₀ (by norm_num) hl'
        rw [two_127]; norm_num at this ⊢; linarith
    · exact Or.inr (by simp; omega)

/-- `kSafe` holds on `0 ≤ S ≤ 16` for coefficients of magnitude at most 1, at most 18 of them
after the first. -/
theorem kSafe_of_small {c : ℝ} {cs : List ℝ} (hc : |c| ≤ 1) (hcs : ∀ d ∈ cs, |d| ≤ 1)
    (hlen : cs.length ≤ 18) {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 16) : kSafe c cs S := by
  rcases horner_small hS0 hS c cs hc hcs with ⟨hR, hE, hsafe, -⟩ | h
  · refine ⟨hsafe, ?_⟩
    obtain ⟨hes0, hes⟩ := kEs_le hS0 hS
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hu1 : u ≤ 1 / 16 := by rw [u_eq]; norm_num
    generalize u = U at hu0 hu1 ⊢
    have hE0 := hornerE_nonneg S (kEs S) hes0 c cs
    have hp : (64 : ℝ) ^ cs.length ≤ 64 ^ 18 := pow_le_pow_right₀ (by norm_num) hlen
    have h1 : |1 + S * hornerR S c cs| ≤ 1 + 16 * 64 ^ cs.length := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg hS0]; gcongr
    have h2 : S * hornerE S (kEs S) c cs ≤ 16 * 64 ^ cs.length :=
      mul_le_mul hS hE (hE0) (by norm_num)
    have h3 : U * (S + kEs S) + kEs S ≤ 3 := by
      have : U * (S + kEs S) ≤ 1 / 16 * 17 :=
        mul_le_mul hu1 (by linarith) (by positivity) (by norm_num)
      linarith
    have h4 : (U * (S + kEs S) + kEs S) * (hornerE S (kEs S) c cs + |hornerR S c cs|) ≤
        3 * (2 * 64 ^ cs.length) :=
      mul_le_mul h3 (by linarith) (by positivity) (by norm_num)
    rw [show (2 : ℝ) ^ (120 : ℤ) = 2 ^ (120 : ℕ) by norm_cast]
    norm_num at hp ⊢
    linarith
  · omega

end Mathri.Kernel
