/-
The kernel of the binary32 `expf_p1`: `p ≈ e^r` on `|r| ≤ 0.3466`, in binary32 with FMA,

    p = fma(r, fma(r, …, fma(r, c_n, c_{n-1}) …, 1), 1)

the Horner kernel `Mathri.Exp2.e2pK` on `1, 1, c2, …, c_n` in `r`, which is a binary32 input, so
the argument error of `hornerE` is `0`. Its rounding error is `hornerE r 0 1 [1, c2, …]`, and `e^r`
is its Taylor polynomial `eT 10 r` within `2^-36`, so an instance checks one inequality in `r` with
`interval` to get the relative error of `p` against `e^r` (`epK_rel`). The same for the kernel by
Estrin's scheme, `Mathri.Exp2.e2pE` on `1, 1, c2, …` (`epE_rel`).
-/
module

public import Mathri.Exp2.F32.P1.Poly
public import Mathri.Exp2.F32.P1.Estrin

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

/-- **The kernel by Estrin's scheme's relative error**, from the inequalities in `r` that an
instance checks with `interval`, on the values `C1 … C6` of the coefficients (as
`Mathri.Exp2.e2pE_rel`). -/
theorem epE_rel {c1 c2 c3 c4 c5 c6 : Binary32} {C1 C2 C3 C4 C5 C6 : ℝ}
    (f1 : Fin32 c1 ∧ val c1 = C1) (f2 : Fin32 c2 ∧ val c2 = C2) (f3 : Fin32 c3 ∧ val c3 = C3)
    (f4 : Fin32 c4 ∧ val c4 = C4) (f5 : Fin32 c5 ∧ val c5 = C5) (f6 : Fin32 c6 ∧ val c6 = C6)
    (b1 : |C1| ≤ 1) (b2 : |C2| ≤ 1) (b3 : |C3| ≤ 1) (b4 : |C4| ≤ 1) (b5 : |C5| ≤ 1)
    (b6 : |C6| ≤ 1) {ε : ℝ}
    (hD : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      |esd C3 C4 C5 C6 R| + esXd C3 C4 C5 C6 R ≤ 4)
    (hQ0 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      esEq C1 C2 C3 C4 C5 C6 R + 1 / 8 ≤ esq C1 C2 C3 C4 C5 C6 R)
    (hQ2 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
      esq C1 C2 C3 C4 C5 C6 R + esEq C1 C2 C3 C4 C5 C6 R ≤ 3 / 2)
    (hneg : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) 0, esENeg C1 C2 C3 C4 C5 C6 R +
      (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - eT 10 R| + 1 / 2 ^ 36) ≤ ε * Real.exp R)
    (hpos : ∀ R ∈ Set.Icc (0 : ℝ) (1733 / 5000), esEPos C1 C2 C3 C4 C5 C6 R +
      (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - eT 10 R| + 1 / 2 ^ 36) ≤ ε * Real.exp R)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1733 / 5000) :
    Fin32 (e2pE [c1, c2, c3, c4, c5, c6] r) ∧
      |val (e2pE [c1, c2, c3, c4, c5, c6] r) - Real.exp (val r)| ≤ ε * Real.exp (val r) := by
  have hI : val r ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000) :=
    ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  obtain ⟨hf, hpe, hne⟩ := e2pE_spec f1.1 f2.1 f3.1 f4.1 f5.1 f6.1 (f1.2 ▸ b1) (f2.2 ▸ b2)
    (f3.2 ▸ b3) (f4.2 ▸ b4) (f5.2 ▸ b5) (f6.2 ▸ b6) hr (h.trans (by norm_num))
    (by rw [f3.2, f4.2, f5.2, f6.2]; exact hD _ hI)
    (by rw [f1.2, f2.2, f3.2, f4.2, f5.2, f6.2]; linarith only [hQ0 _ hI])
    (by rw [f1.2, f2.2, f3.2, f4.2, f5.2, f6.2]; linarith only [hQ2 _ hI])
  rw [f1.2, f2.2, f3.2, f4.2, f5.2, f6.2] at hpe hne
  refine ⟨hf, ?_⟩
  set R := val r
  have hH : R * esq C1 C2 C3 C4 C5 C6 R + 1 = hornerR R 1 [C1, C2, C3, C4, C5, C6] := by
    simp only [esq, esd, hornerR]; ring
  rw [hH] at hpe hne
  have hT := eT_near h
  have key : ∀ E : ℝ, |val (e2pE [c1, c2, c3, c4, c5, c6] r) -
      hornerR R 1 [C1, C2, C3, C4, C5, C6]| ≤ E →
      E + (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - eT 10 R| + 1 / 2 ^ 36) ≤ ε * Real.exp R →
      |val (e2pE [c1, c2, c3, c4, c5, c6] r) - Real.exp R| ≤ ε * Real.exp R := by
    intro E hE hn
    calc |val (e2pE [c1, c2, c3, c4, c5, c6] r) - Real.exp R|
        ≤ |val (e2pE [c1, c2, c3, c4, c5, c6] r) - hornerR R 1 [C1, C2, C3, C4, C5, C6]| +
            (|hornerR R 1 [C1, C2, C3, C4, C5, C6] - eT 10 R| + |Real.exp R - eT 10 R|) := by
          refine (abs_sub_le _ (hornerR R 1 [C1, C2, C3, C4, C5, C6]) _).trans
            (add_le_add le_rfl ?_)
          rw [abs_sub_comm (Real.exp R)]
          exact abs_sub_le _ _ _
      _ ≤ ε * Real.exp R := by linarith only [hE, hT, hn]
  rcases le_total R 0 with h0 | h0
  · exact key _ (hne h0) (hneg R ⟨hI.1, h0⟩)
  · exact key _ hpe (hpos R ⟨h0, hI.2⟩)

end Mathri.Exp
