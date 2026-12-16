/-
A clamped kernel against `tanh`, for `Mathri.Sinh.tcFull_tanh`: if the kernel is within
`Kr·R + 2^-148` of a model `R` on `[0, Xc]`, and `R` within `Ka·tanh` of `tanh` there, the kernel
is within `K·tanh a + 2^-148` of `tanh a` below `Xc`, and its value at `Xc` of every `tanh t`,
`t ≥ Xc` (`kerTanh`), for `K ≥ Kr·(1 + Ka) + Ka` and `1 - R(Xc) + Kr·R(Xc) ≤ K·tanh Xc`.

The rational kernel `Mathri.Sinh.ratF` is within `Kr·R` of its model when `rA·Q ≤ Kr·P` on
`[0, Xc²]` (`ratKer`).
-/
module

public import Mathri.Sinh.F32.Rat
public import Mathri.Real.Tanh
public import Mathri.Sinh.F32.Clamp

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel FloatLib.Floats

/-- `tanh A`, as `interval` reads it. -/
noncomputable def thX (A : ℝ) : ℝ :=
  (1 / 2 - Real.exp (-2 * A) / 2) / (1 / 2 + Real.exp (-2 * A) / 2)

theorem thX_eq (A : ℝ) : thX A = Real.tanh A := (tanh_exp A).symm

/-- **A kernel against `tanh`**, below and at the clamp `Xc`. -/
theorem kerTanh {ker : Binary32 → Binary32} {R : ℝ → ℝ} {Xc Kr Ka K : ℝ} (hKr : 0 ≤ Kr)
    (hKa : 0 ≤ Ka) (hKa1 : Ka ≤ 1) (hK : Kr * (1 + Ka) + Ka ≤ K)
    (hk : ∀ a : Binary32, Fin32 a → 0 ≤ val a → val a ≤ Xc →
      Fin32 (ker a) ∧ |val (ker a) - R (val a)| ≤ Kr * R (val a) + 1 / 2 ^ 148)
    (happ : ∀ A ∈ Set.Icc 0 Xc, |R A - Real.tanh A| ≤ Ka * Real.tanh A)
    (htail : 1 - R Xc + Kr * R Xc ≤ K * Real.tanh Xc)
    {xc : Binary32} (hxc : Fin32 xc) (hv : val xc = Xc) (hXc0 : 0 ≤ Xc) :
    (∀ a : Binary32, Fin32 a → 0 ≤ val a → val a < val xc →
      Fin32 (ker a) ∧ |val (ker a) - Real.tanh (val a)| ≤ K * Real.tanh (val a) + 1 / 2 ^ 148) ∧
    (Fin32 (ker xc) ∧ ∀ t : ℝ, val xc ≤ t →
      |val (ker xc) - Real.tanh t| ≤ K * Real.tanh t + 1 / 2 ^ 148) := by
  -- the model against `tanh`: `|R - T| ≤ Ka·T` gives `R ≤ (1 + Ka)·T` and `0 ≤ R`
  have hR : ∀ A ∈ Set.Icc 0 Xc, |R A - Real.tanh A| ≤ Ka * Real.tanh A ∧
      R A ≤ (1 + Ka) * Real.tanh A ∧ 0 ≤ R A := by
    intro A hA
    have h := happ A hA
    have hT := tanh_nonneg_clamp hA.1
    have k := abs_le.1 h
    refine ⟨h, by linarith only [k.2], ?_⟩
    have : Ka * Real.tanh A ≤ Real.tanh A := by nlinarith only [hKa1, hT]
    linarith only [k.1, this]
  refine ⟨fun a ha h0 hlt => ?_, ?_⟩
  · have hle : val a ≤ Xc := hv ▸ hlt.le
    obtain ⟨hf, he⟩ := hk a ha h0 hle
    obtain ⟨h1, h2, h3⟩ := hR (val a) ⟨h0, hle⟩
    refine ⟨hf, ?_⟩
    have hT := tanh_nonneg_clamp h0
    have k := abs_sub_le (val (ker a)) (R (val a)) (Real.tanh (val a))
    have k2 : Kr * R (val a) ≤ Kr * ((1 + Ka) * Real.tanh (val a)) :=
      mul_le_mul_of_nonneg_left h2 hKr
    have k3 : (Kr * (1 + Ka) + Ka) * Real.tanh (val a) ≤ K * Real.tanh (val a) :=
      mul_le_mul_of_nonneg_right hK hT
    nlinarith only [k, he, h1, k2, k3]
  · obtain ⟨hf, he⟩ := hk xc hxc (hv ▸ hXc0) hv.le
    rw [hv] at he ⊢
    obtain ⟨h1, h2, h3⟩ := hR Xc ⟨hXc0, le_rfl⟩
    refine ⟨hf, fun t ht => ?_⟩
    have hmono := tanh_mono ht
    have h1t := Real.tanh_lt_one t
    have hT := tanh_nonneg_clamp hXc0
    have k2 : Kr * R Xc ≤ Kr * ((1 + Ka) * Real.tanh Xc) := mul_le_mul_of_nonneg_left h2 hKr
    have k3 : (Kr * (1 + Ka) + Ka) * Real.tanh Xc ≤ K * Real.tanh Xc :=
      mul_le_mul_of_nonneg_right hK hT
    have hK0 : 0 ≤ K := by nlinarith only [hK, hKr, hKa]
    have k4 := mul_le_mul_of_nonneg_left hmono hK0
    have e := abs_le.1 he
    have r := abs_le.1 h1
    rw [abs_le]; constructor
    · linarith only [e.1, e.2, htail, k4, h1t]
    · linarith only [e.1, e.2, r.1, r.2, k2, k3, k4, hmono]

/-- **The rational kernel against its model**, from `rA·Q ≤ Kr·P` on `[0, Xc²]`. -/
theorem ratKer {one : Binary32} {ps qs : List Binary32} (h1 : Fin32 one) (hv1 : val one = 1)
    (hps : ∀ d ∈ ps, Fin32 d) (hqs : ∀ d ∈ qs, Fin32 d) {Xc Kr : ℝ} (hXc : Xc ≤ 16)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2), rSafe (ps.map val) (qs.map val) S)
    (hround : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2),
      rA (ps.map val) (qs.map val) S * ratQ (qs.map val) S ≤ Kr * ratP (ps.map val) S)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (hle : val a ≤ Xc) :
    Fin32 (ratF one ps qs a) ∧
      |val (ratF one ps qs a) -
          val a * ratP (ps.map val) (val a ^ 2) / ratQ (qs.map val) (val a ^ 2)| ≤
        Kr * (val a * ratP (ps.map val) (val a ^ 2) / ratQ (qs.map val) (val a ^ 2)) +
          1 / 2 ^ 148 := by
  set A := val a with hAd
  have hS : A ^ 2 ∈ Set.Icc (0 : ℝ) (Xc ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ h0 hle 2⟩
  have hsf := hsafe _ hS
  obtain ⟨hfin, herr⟩ := rat_spec one ps qs h1 hv1 hps hqs a ha h0 (hle.trans hXc) hsf
  refine ⟨hfin, herr.trans ?_⟩
  obtain ⟨-, -, hQm, -⟩ := hsf
  have hEQ0 := ratEQ_nonneg (qs.map val) (sq_nonneg A)
  have hQ : 1 / 2 ≤ ratQ (qs.map val) (A ^ 2) := by unfold ratQm at hQm; linarith only [hQm, hEQ0]
  have hQ0 : 0 < ratQ (qs.map val) (A ^ 2) := by linarith only [hQ]
  -- `a·rA ≤ Kr·a·P/Q`
  have hr := hround _ hS
  have hA : A * rA (ps.map val) (qs.map val) (A ^ 2) ≤
      Kr * (A * ratP (ps.map val) (A ^ 2) / ratQ (qs.map val) (A ^ 2)) := by
    rw [show Kr * (A * ratP (ps.map val) (A ^ 2) / ratQ (qs.map val) (A ^ 2)) =
      A * (Kr * ratP (ps.map val) (A ^ 2) / ratQ (qs.map val) (A ^ 2)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [le_div_iff₀ hQ0]; exact hr
  -- `rB ≤ 4η`
  have hB : rB (qs.map val) (A ^ 2) ≤ 1 / 2 ^ 148 := by
    unfold rB
    have hQm0 : 0 < ratQm (qs.map val) (A ^ 2) := by linarith only [hQm]
    have : η * (u + 1) / ratQm (qs.map val) (A ^ 2) ≤ η * (u + 1) * 2 := by
      rw [div_le_iff₀ hQm0]
      have : 0 ≤ η * (u + 1) := by unfold η u; positivity
      nlinarith only [this, hQm]
    have hη : η = 1 / 2 ^ 150 := by unfold η; norm_num
    have hu : u = 1 / 2 ^ 24 := by unfold u; norm_num
    rw [hη, hu] at this ⊢
    linarith only [this]
  linarith only [hA, hB]

end Mathri.Sinh
