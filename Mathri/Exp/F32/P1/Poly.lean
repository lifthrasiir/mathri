/-
The kernel of the binary32 `expf_p1`: `p ≈ e^r` on `|r| ≤ 0.3466`, in binary32 with FMA,

    p = fma(r, fma(r, …, fma(r, c_n, c_{n-1}) …, 1), 1)

the Horner kernel `Mathri.Exp2.e2pK` on `1, 1, c2, …, c_n` in `r`, which is a binary32 input, so
the argument error of `hornerE` is `0`. Its rounding error is `hornerE r 0 1 [1, c2, …]`, and `e^r`
is its Taylor polynomial `eT 10 r` within `2^-36`, so an instance checks one inequality in `r` with
`interval` to get the relative error of `p` against `e^r` (`epK_rel`).
-/
module

public import Mathri.Exp2.F32.P1.Poly

@[expose] public section

namespace Mathri.Exp

open Mathri.F32 Mathri.Kernel Mathri.Exp2 FloatLib.Floats Finset

/-- The Taylor terms of `e^r` below degree `N`. -/
noncomputable def eT (N : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range N, r ^ i / (i.factorial : ℝ)

/-- `eT 10` is within `2^-36` of `e^r` on `|r| ≤ 0.3466`. -/
private theorem eT_near {r : ℝ} (hr : |r| ≤ 1733 / 5000) : |Real.exp r - eT 10 r| ≤ 1 / 2 ^ 36 := by
  have hb := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 10) (by norm_num)
  refine hb.trans ?_
  have hp : |r| ^ 10 ≤ (1733 / 5000) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hr 10
  calc |r| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ)))
      ≤ (1733 / 5000) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℕ))) := by gcongr
    _ ≤ 1 / 2 ^ 36 := by norm_num [Nat.factorial]

/-- **The kernel's relative error**, from one inequality in `r` that an instance checks with
`interval`. -/
theorem epK_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc1 : ∀ d ∈ cs, |val d| ≤ 1)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      hornerE r 0 1 (cs.map val) + (|hornerR r 1 (cs.map val) - eT 10 r| + 1 / 2 ^ 36) ≤
        ε * Real.exp r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1733 / 5000) :
    Fin32 (e2pK cs r) ∧ |val (e2pK cs r) - Real.exp (val r)| ≤ ε * Real.exp (val r) := by
  obtain ⟨hONE, hONEv⟩ := e2ONE_dec
  have hsafe : hornerSafe (val r) 0 (val e2ONE) (cs.map val) := by
    rw [hONEv]
    refine (horner_le1 (h.trans (by norm_num)) 1 _ (by norm_num) ?_).2.2
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hc1 d' hd'
  obtain ⟨hfin, herr⟩ := horner_spec r (val r) 0 hr (by rw [sub_self, abs_zero]) e2ONE cs hONE
    hcs hsafe
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hT := eT_near h
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  unfold e2pK
  calc |val (hornerF r e2ONE cs) - Real.exp (val r)|
      ≤ |val (hornerF r e2ONE cs) - hornerR (val r) 1 (cs.map val)| +
          (|hornerR (val r) 1 (cs.map val) - eT 10 (val r)| + |Real.exp (val r) - eT 10 (val r)|) := by
        refine (abs_sub_le _ (hornerR (val r) 1 (cs.map val)) _).trans (add_le_add le_rfl ?_)
        rw [abs_sub_comm (Real.exp (val r))]
        exact abs_sub_le _ _ _
    _ ≤ ε * Real.exp (val r) := by linarith only [herr, hT, hn]

end Mathri.Exp
