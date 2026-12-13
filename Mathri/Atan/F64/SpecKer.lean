/-
The core of the binary64 `atan`, `asin` and `acos` as the function proofs use it:
`A64KerOK W`, the contract of `Mathri.Atan.a64Ker` (`a64Ker_spec` of `Mathri.Atan.F64.P0.Core`)
taken as a hypothesis; the core on a double-double within `2^-62` relative of `r`
(`sp64_ker`: `KNear`, within `2^-55` relative of `arctan r`); and the three ways a result is
rounded from it, each within an ulp:

* `sp64_out_sum`: `RN(H + L) ≈ arctan r`;
* `sp64_out_sub`: `RN((Ch + Cl) - (H + L)) ≈ C - arctan r`;
* `sp64_out_add`: `RN((Ch + Cl) + (H + L)) ≈ C + arctan r`.
-/
module

public import Mathri.Atan.F64.Comb
public import Mathri.Atan.F64.SpecReal
public import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The contract of the core `a64Ker W` (that of `a64Ker_spec`). -/
def A64KerOK (W : A64Words) : Prop :=
  ∀ qh ql : Binary64, Fin64 qh → Fin64 ql → 1 / 2 ^ 56 ≤ val qh → val qh ≤ 1 →
    |val ql| ≤ val qh / 2 ^ 50 →
    Fin64 (a64Ker W qh ql).1 ∧ Fin64 (a64Ker W qh ql).2 ∧
    0 ≤ val (a64Ker W qh ql).1 ∧ val (a64Ker W qh ql).1 ≤ 4 / 5 ∧
    |val (a64Ker W qh ql).2| ≤ val qh / 2 ^ 6 ∧
    |val (a64Ker W qh ql).1 + val (a64Ker W qh ql).2 - Real.arctan (val qh + val ql)| ≤
      Real.arctan (val qh + val ql) / 2 ^ 56

/-- A core result `(H, L)` within `2^-55` relative of `T ∈ [0, 4/5]`, with the bounds the
combinations ask. -/
def KNear (k : Binary64 × Binary64) (T : ℝ) : Prop :=
  Fin64 k.1 ∧ Fin64 k.2 ∧ 0 ≤ val k.1 ∧ val k.1 ≤ 4 / 5 ∧ |val k.2| ≤ 1 / 2 ^ 6 ∧
    0 ≤ T ∧ T ≤ 4 / 5 ∧ |val k.1 + val k.2 - T| ≤ T / 2 ^ 55

/-- **The core near `r`**: on `qh + ql` within `2^-62` relative of `r > 0`. -/
theorem sp64_ker {W : A64Words} (hK : A64KerOK W) {qh ql : Binary64} (fqh : Fin64 qh)
    (fql : Fin64 ql) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50)
    {r : ℝ} (hr : 0 < r) (hQr : |val qh + val ql - r| ≤ r / 2 ^ 62) :
    KNear (a64Ker W qh ql) (Real.arctan r) := by
  obtain ⟨fH, fL, hH0, hH1, hL, hE⟩ := hK qh ql fqh fql h0 h1 hl
  have hl' := abs_le.1 hl
  obtain ⟨e1, e2, e3⟩ := sp64_ker_rel (Q := val qh + val ql) (by linarith only [hl'.1, h0])
    (by linarith only [hl'.2, h1]) hr hQr hE
  exact ⟨fH, fL, hH0, hH1, by linarith only [hL, h1], e2, e3, e1⟩

/-- Within `2^-54` relative before the last rounding: within an ulp after it. -/
theorem sp64_faith {z f : ℝ} (hf : 0 ≤ f) (h : |z - f| ≤ f / 2 ^ 54) :
    |Model.roundAt fmt z - f| ≤ ulp f := by
  apply faithful
  have := ulp_ge f
  rw [abs_of_nonneg hf, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this, h]

/-- `RN(H + L)`, within an ulp of `T`. -/
theorem sp64_out_sum {k : Binary64 × Binary64} {T : ℝ} (h : KNear k T) :
    Fin64 (a64Sum k) ∧ |val (a64Sum k) - T| ≤ ulp T := by
  obtain ⟨fH, fL, hH0, hH1, hL, hT0, hT1, hE⟩ := h
  have hE' := abs_le.1 hE
  obtain ⟨f, v⟩ := a64Sum_spec fH fL
    (abs_le.2 ⟨by linarith only [hE'.1, hT0, hT1], by linarith only [hE'.2, hT0, hT1]⟩)
  exact ⟨f, v ▸ sp64_faith hT0 (by linarith only [hE, hT0])⟩

/-- `RN((Ch + Cl) - (H + L))`, within an ulp of `C - T`. -/
theorem sp64_out_sub {k : Binary64 × Binary64} {T : ℝ} (h : KNear k T) {ch cl : Binary64}
    {C : ℝ} (fch : Fin64 ch) (fcl : Fin64 cl) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hC : |val ch + val cl - C| ≤ 1 / 2 ^ 90) (hC0 : 3 / 2 ≤ C) :
    Fin64 (a64CombSub ch cl k) ∧ |val (a64CombSub ch cl k) - (C - T)| ≤ ulp (C - T) := by
  obtain ⟨fH, fL, hH0, hH1, hL, hT0, hT1, hE⟩ := h
  obtain ⟨f, v, hv, hve⟩ := a64CombSub_spec fch fcl fH fL hch0 hch1 hcl hH0 hH1 hL
  refine ⟨f, hv ▸ sp64_faith (by linarith only [hC0, hT1]) ?_⟩
  have h1 := abs_le.1 hve
  have h2 := abs_le.1 hC
  have h3 := abs_le.1 hE
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hC0, hT0, hT1]

/-- `RN((Ch + Cl) + (H + L))`, within an ulp of `C + T`. -/
theorem sp64_out_add {k : Binary64 × Binary64} {T : ℝ} (h : KNear k T) {ch cl : Binary64}
    {C : ℝ} (fch : Fin64 ch) (fcl : Fin64 cl) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hC : |val ch + val cl - C| ≤ 1 / 2 ^ 90) (hC0 : 3 / 2 ≤ C) :
    Fin64 (a64CombAdd ch cl k) ∧ |val (a64CombAdd ch cl k) - (C + T)| ≤ ulp (C + T) := by
  obtain ⟨fH, fL, hH0, hH1, hL, hT0, hT1, hE⟩ := h
  obtain ⟨f, v, hv, hve⟩ := a64CombAdd_spec fch fcl fH fL hch0 hch1 hcl hH0 hH1 hL
  refine ⟨f, hv ▸ sp64_faith (by linarith only [hC0, hT0]) ?_⟩
  have h1 := abs_le.1 hve
  have h2 := abs_le.1 hC
  have h3 := abs_le.1 hE
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hC0, hT0, hT1]

/-! ## The constants as the combinations ask -/

theorem sp64_pi_ge : 3 / 2 ≤ Real.pi / 2 := by linarith only [Real.pi_gt_three]

/-- `π/2`: the hypotheses of `sp64_out_sub` and `sp64_out_add`. -/
theorem sp64_PI2_ok : Fin64 (d64 wPI2h) ∧ Fin64 (d64 wPI2l) ∧ 3 / 2 ≤ val (d64 wPI2h) ∧
    val (d64 wPI2h) ≤ 4 ∧ |val (d64 wPI2l)| ≤ 1 / 2 ^ 52 ∧
    |val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2| ≤ 1 / 2 ^ 90 := by
  refine ⟨sp64_PI2h.1, sp64_PI2l.1, ?_, ?_, ?_, sp64_pi2.1⟩ <;>
    simp only [sp64_PI2h.2, sp64_PI2l.2] <;> norm_num [abs_of_pos]

/-- `π`: the hypotheses of `sp64_out_sub`. -/
theorem sp64_PI_ok : Fin64 (d64 wPIh) ∧ Fin64 (d64 wPIl) ∧ 3 / 2 ≤ val (d64 wPIh) ∧
    val (d64 wPIh) ≤ 4 ∧ |val (d64 wPIl)| ≤ 1 / 2 ^ 52 ∧
    |val (d64 wPIh) + val (d64 wPIl) - Real.pi| ≤ 1 / 2 ^ 90 := by
  refine ⟨sp64_PIh.1, sp64_PIl.1, ?_, ?_, ?_, sp64_pi.1⟩ <;>
    simp only [sp64_PIh.2, sp64_PIl.2] <;> norm_num [abs_of_pos]

end Mathri.Atan
