/-
The kernel of the binary32 `exp2f_p1`: `p ≈ 2^r` on `|r| ≤ 1/2`, in binary32 with FMA,

    p = fma(r, fma(r, …, fma(r, c_n, c_{n-1}) …, c1), 1)

by FMA Horner (`Mathri.Kernel.hornerF`) on `1, c1, …, c_n` in `r` itself, which is exact, so the
argument error of `hornerE` is `0`. Its rounding error is `hornerE r 0 1 [c1, …]`, and `2^r =
exp(r·log 2)` is its Taylor polynomial `e2T 10 r` within `2^-36`, so an instance checks one
inequality in `r` with `interval` (`Real.log 2` an atom it encloses) to get the relative error of
`p` against `2^r` (`e2pK_rel`).
-/
module

public import Mathri.Sin.F32.CWFn
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F32 Mathri.Kernel FloatLib.Floats Finset

/-- `1`. -/
def e2ONE : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

theorem e2ONE_dec : Fin32 e2ONE ∧ val e2ONE = 1 := by
  have h := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨h.1, by rw [e2ONE, h.2]; norm_num⟩

/-- `p ≈ 2^r`: Horner on `1, c1, …` in `r`. -/
def e2pK (cs : List Binary32) (r : Binary32) : Binary32 := hornerF r e2ONE cs

/-- The Taylor terms of `2^r = exp(r·log 2)` below degree `N`. -/
noncomputable def e2T (N : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ range N, (r * Real.log 2) ^ i / (i.factorial : ℝ)

/-- `e2T 10` is within `2^-36` of `2^r` on `|r| ≤ 1/2`. -/
private theorem e2T_near {r : ℝ} (hr : |r| ≤ 1 / 2) : |(2 : ℝ) ^ r - e2T 10 r| ≤ 1 / 2 ^ 36 := by
  obtain ⟨-, hL⟩ := Mathri.Real.ln2_mem
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLh : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, hL]
  have ht : |r * Real.log 2| ≤ 7 / 20 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * Real.log 2 ≤ 1 / 2 * (7 / 10) := mul_le_mul hr hLh hL0.le (by norm_num)
      _ = 7 / 20 := by norm_num
  have hb := Real.exp_bound (x := r * Real.log 2) (ht.trans (by norm_num)) (n := 10) (by norm_num)
  rw [Mathri.Real.two_rpow_eq]
  refine hb.trans ?_
  have hp : |r * Real.log 2| ^ 10 ≤ (7 / 20) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) ht 10
  calc |r * Real.log 2| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ)))
      ≤ (7 / 20) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ))) := by gcongr
    _ ≤ 1 / 2 ^ 36 := by norm_num [Nat.factorial]

/-- On `|S| ≤ 1/2` with coefficients of magnitude at most `1` and an exact argument, Horner stays
within `2` with an error below `1`, and no step overflows. -/
theorem horner_le1 {S : ℝ} (hS : |S| ≤ 1 / 2) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 1 → (∀ d ∈ cs, |d| ≤ 1) →
      |hornerR S c cs| ≤ 2 ∧ hornerE S 0 c cs ≤ 1 ∧ hornerSafe S 0 c cs
  | c, [], hc, _ => ⟨by simp only [hornerR]; linarith only [hc], by simp [hornerE], trivial⟩
  | c, d :: ds, hc, hds => by
    obtain ⟨hR, hE, hsafe⟩ := horner_le1 hS d ds (hds d (by simp))
      (fun e he => hds e (by simp [he]))
    have hE0 := hornerE_nonneg S 0 le_rfl d ds
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hSR : |S * hornerR S d ds + c| ≤ 2 := by
      calc |S * hornerR S d ds + c| ≤ |S| * |hornerR S d ds| + |c| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        _ ≤ 1 / 2 * 2 + 1 := by gcongr
        _ = 2 := by norm_num
    have hX : (|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds| ≤ 1 / 2 := by
      rw [add_zero, zero_mul, add_zero]
      calc |S| * hornerE S 0 d ds ≤ 1 / 2 * 1 := mul_le_mul hS hE hE0 (by norm_num)
        _ = 1 / 2 := by norm_num
    have hX0 : 0 ≤ (|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds| := by positivity
    refine ⟨?_, ?_, hsafe, ?_⟩
    · simp only [hornerR]; exact hSR
    · simp only [hornerE]
      have : u * (|S * hornerR S d ds + c| +
          ((|S| + 0) * hornerE S 0 d ds + 0 * |hornerR S d ds|)) ≤ 1 / 1000 * 3 :=
        mul_le_mul hu (by linarith only [hSR, hX]) (by positivity) (by norm_num)
      generalize u = U at this ⊢
      generalize η = E at hη ⊢
      linarith only [this, hX, hη]
    · have : (3 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [Mathri.F32.two_127]; norm_num
      linarith only [hSR, hX, this]

/-- **The kernel's relative error**, from one inequality in `r` that an instance checks with
`interval`. -/
theorem e2pK_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc1 : ∀ d ∈ cs, |val d| ≤ 1)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      hornerE r 0 1 (cs.map val) + (|hornerR r 1 (cs.map val) - e2T 10 r| + 1 / 2 ^ 36) ≤
        ε * (2 : ℝ) ^ r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1 / 2) :
    Fin32 (e2pK cs r) ∧ |val (e2pK cs r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  have hsafe : hornerSafe (val r) 0 (val e2ONE) (cs.map val) := by
    rw [hONEv]
    refine (horner_le1 h 1 _ (by norm_num) ?_).2.2
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hc1 d' hd'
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
