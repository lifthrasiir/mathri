/-
The Horner kernel `Mathri.Exp2.e2pK` of the coarse binary32 tiers, `p ≈ 2^r` on `|r| ≤ 1/2`, with
coefficients of magnitude up to `2` (`e2pK_rel` of `p1` takes them below `1`): `horner_le2` keeps
every step below `4` with an error below `1`, and `e2pKL_rel` is `e2pK_rel` on it.
-/
module

public import Mathri.Exp2.F32.P1.Poly

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 Mathri.Kernel FloatLib.Floats

/-- On `|S| ≤ 1/2` with coefficients of magnitude at most `2` and an exact argument, Horner stays
within `4` with an error below `1`, and no step overflows. -/
theorem horner_le2 {S : ℝ} (hS : |S| ≤ 1 / 2) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 2 → (∀ d ∈ cs, |d| ≤ 2) →
      |hornerR S c cs| ≤ 4 ∧ hornerE S 0 c cs ≤ 1 ∧ hornerSafe S 0 c cs
  | c, [], hc, _ => ⟨by simp only [hornerR]; linarith only [hc], by simp [hornerE], trivial⟩
  | c, d :: ds, hc, hds => by
    obtain ⟨hR, hE, hsafe⟩ := horner_le2 hS d ds (hds d (by simp))
      (fun e he => hds e (by simp [he]))
    have hE0 := hornerE_nonneg S 0 le_rfl d ds
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hSR : |S * hornerR S d ds + c| ≤ 4 := by
      calc |S * hornerR S d ds + c| ≤ |S| * |hornerR S d ds| + |c| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 1 / 2 * 4 + 2 := by gcongr
        _ = 4 := by norm_num
    have hX : (|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds| ≤ 1 / 2 := by
      rw [add_zero, zero_mul, add_zero]
      calc |S| * hornerE S 0 d ds ≤ 1 / 2 * 1 := mul_le_mul hS hE hE0 (by norm_num)
        _ = 1 / 2 := by norm_num
    have hX0 : 0 ≤ (|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds| := by positivity
    refine ⟨?_, ?_, hsafe, ?_⟩
    · simp only [hornerR]; exact hSR
    · simp only [hornerE]
      have : u * (|S * hornerR S d ds + c| +
          ((|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds|)) ≤ 1 / 1000 * 5 :=
        mul_le_mul hu (by linarith only [hSR, hX]) (by positivity) (by norm_num)
      generalize u = U at this ⊢
      generalize η = E at hη ⊢
      linarith only [this, hX, hη]
    · have : (5 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [Mathri.F32.two_127]; norm_num
      linarith only [hSR, hX, this]

/-- **The kernel's relative error** with coefficients up to `2`, from one inequality in `r` that
an instance checks with `interval`. -/
theorem e2pKL_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc2 : ∀ d ∈ cs, |val d| ≤ 2)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      hornerE r 0 1 (cs.map val) + (|hornerR r 1 (cs.map val) - e2T 10 r| + 1 / 2 ^ 36) ≤
        ε * (2 : ℝ) ^ r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1 / 2) :
    Fin32 (e2pK cs r) ∧ |val (e2pK cs r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  have hsafe : hornerSafe (val r) 0 (val e2ONE) (cs.map val) := by
    rw [hONEv]
    refine (horner_le2 h 1 _ (by norm_num) ?_).2.2
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hc2 d' hd'
  obtain ⟨hfin, herr⟩ := horner_spec r (val r) 0 hr (by rw [sub_self, abs_zero]) e2ONE cs hONE
    hcs hsafe
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hT := e2T_near h
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  unfold e2pK
  calc |val (hornerF r e2ONE cs) - (2 : ℝ) ^ val r|
      ≤ |val (hornerF r e2ONE cs) - hornerR (val r) 1 (cs.map val)| +
          (|hornerR (val r) 1 (cs.map val) - e2T 10 (val r)| + |(2 : ℝ) ^ val r - e2T 10 (val r)|) := by
        refine (abs_sub_le _ (hornerR (val r) 1 (cs.map val)) _).trans (add_le_add le_rfl ?_)
        rw [abs_sub_comm ((2 : ℝ) ^ val r)]
        exact abs_sub_le _ _ _
    _ ≤ ε * (2 : ℝ) ^ val r := by linarith only [herr, hT, hn]

end Mathri.Exp2
