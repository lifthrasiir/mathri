/-
The rational kernel `a·P(s)/Q(s)` in binary32 without FMA (`P` and `Q` by `hornerM`), its rounding
error for every pair of coefficient lists on `0 ≤ a ≤ 16` (`ratM_spec`), and the kernel against its
model for `Mathri.Sinh.kerTanh` (`ratKerM`): `Mathri.Sinh.rat_spec` and `Mathri.Sinh.ratKer` with
the FMA-free Horner steps.
-/
module

public import Mathri.Sinh.F32.NoFma.Horner
public import Mathri.Sinh.F32.Rat

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

/-- `a·P(s)/Q(s)` in binary32, `s = a·a`, `P`, `Q` by `hornerM` from `one`. -/
def ratM (one : Binary32) (ps qs : List Binary32) (a : Binary32) : Binary32 :=
  (a * hornerM (a * a) one ps) / hornerM (a * a) one qs

section
variable (ps qs : List ℝ) (S : ℝ)

noncomputable def mEP : ℝ := hornerME S (kEs S) 1 ps
noncomputable def mEQ : ℝ := hornerME S (kEs S) 1 qs
noncomputable def mQm : ℝ := ratQ qs S - mEQ qs S
noncomputable def mNA : ℝ := u * (|ratP ps S| + mEP ps S) + mEP ps S

/-- The part of the kernel's error proportional to `a`. -/
noncomputable def mrA : ℝ :=
  (u * (|ratP ps S| + mNA ps S) + mNA ps S + |ratP ps S| * mEQ qs S / ratQ qs S) / mQm qs S

/-- The absolute part of the kernel's error. -/
noncomputable def mrB : ℝ := η * (u + 1) / mQm qs S + η

/-- No operation overflows, and `Q` stays above `1/2`, for `0 ≤ a ≤ 16`. -/
def mrSafe : Prop :=
  hornerMSafe S (kEs S) 1 ps ∧ hornerMSafe S (kEs S) 1 qs ∧ 1 / 2 ≤ mQm qs S ∧
    |ratP ps S| + mNA ps S ≤ 2 ^ (100 : ℤ)

end

theorem mEQ_nonneg (qs : List ℝ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ mEQ qs S :=
  hornerME_nonneg S (kEs S) (by unfold kEs; positivity) 1 qs

set_option maxHeartbeats 1000000 in
/-- **The rational kernel's rounding error**, on `0 ≤ a ≤ 16`. -/
theorem ratM_spec (one : Binary32) (ps qs : List Binary32) (h1 : Fin32 one) (hv1 : val one = 1)
    (hps : ∀ d ∈ ps, Fin32 d) (hqs : ∀ d ∈ qs, Fin32 d)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (h16 : val a ≤ 16)
    (hsafe : mrSafe (ps.map val) (qs.map val) (val a ^ 2)) :
    Fin32 (ratM one ps qs a) ∧
      |val (ratM one ps qs a) -
          val a * ratP (ps.map val) (val a ^ 2) / ratQ (qs.map val) (val a ^ 2)| ≤
        val a * mrA (ps.map val) (qs.map val) (val a ^ 2) + mrB (qs.map val) (val a ^ 2) := by
  obtain ⟨hsP, hsQ, hQm, hNb⟩ := hsafe
  set A := val a with hAd
  set S := A ^ 2 with hSd
  have hS0 : 0 ≤ S := by positivity
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  -- `s = a·a`
  have hAA : A * A = S := by rw [hSd]; ring
  have hsfin : Fin32 (a * a) := mul_fin ha ha (by
    rw [hAA, abs_of_nonneg hS0, hSd]
    have : A ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ h0 h16 2
    exact this.trans (by norm_num))
  have hs := mul_err hsfin
  rw [hAA, abs_of_nonneg hS0] at hs
  have hes : |val (a * a) - S| ≤ kEs S := by unfold kEs; exact hs
  -- `P`, `Q`
  obtain ⟨fP, eP⟩ := hornerM_spec (a * a) S (kEs S) hsfin hes one ps h1 hps (by rw [hv1]; exact hsP)
  obtain ⟨fQ, eQ⟩ := hornerM_spec (a * a) S (kEs S) hsfin hes one qs h1 hqs (by rw [hv1]; exact hsQ)
  rw [hv1] at eP eQ
  have eP' : |val (hornerM (a * a) one ps) - ratP (ps.map val) S| ≤ mEP (ps.map val) S := eP
  have eQ' : |val (hornerM (a * a) one qs) - ratQ (qs.map val) S| ≤ mEQ (qs.map val) S := eQ
  unfold ratM
  generalize hornerM (a * a) one ps = p at fP eP' ⊢
  generalize hornerM (a * a) one qs = q at fQ eQ' ⊢
  unfold mrA mrB mNA mQm at *
  generalize ratP (ps.map val) S = P at *
  generalize ratQ (qs.map val) S = Q at *
  generalize mEP (ps.map val) S = EP at *
  generalize mEQ (qs.map val) S = EQ at *
  have hEP0 : 0 ≤ EP := (abs_nonneg _).trans eP'
  have hEQ0 : 0 ≤ EQ := (abs_nonneg _).trans eQ'
  have hQm0 : 0 < Q - EQ := by linarith only [hQm]
  have hQ0 : 0 < Q := by linarith only [hQm0, hEQ0]
  -- `n = a·p`
  have hpabs : |val p| ≤ |P| + EP := by
    have := abs_sub_abs_le_abs_sub (val p) P; linarith only [this, eP']
  set NA := u * (|P| + EP) + EP with hNAd
  have hNA0 : 0 ≤ NA := by positivity
  have hnz : |A * val p| ≤ 16 * (|P| + EP) := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h16 hpabs (abs_nonneg _) (by norm_num)
  have hnfin : Fin32 (a * p) := mul_fin ha fP (by
    refine hnz.trans ?_
    have hk : 0 ≤ u * (|P| + EP) := by positivity
    have : |P| + EP ≤ 2 ^ (100 : ℤ) := by linarith only [hNb, hNAd, hk]
    calc 16 * (|P| + EP) ≤ 16 * 2 ^ (100 : ℤ) := by linarith only [this]
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  have hn := mul_err hnfin
  set n := val (a * p) with hnd
  have hApP : |A * val p - A * P| ≤ A * EP := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left eP' h0
  have hApabs : |A * val p| ≤ A * (|P| + EP) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hpabs h0
  have hne : |n - A * P| ≤ A * NA + η := by
    have k := abs_sub_le n (A * val p) (A * P)
    have k2 := mul_le_mul_of_nonneg_left hApabs hu0
    rw [hNAd]
    nlinarith only [k, hn, hApP, k2]
  have hnabs : |n| ≤ A * (|P| + NA) + η := by
    have := abs_sub_abs_le_abs_sub n (A * P)
    rw [abs_mul, abs_of_nonneg h0] at this
    nlinarith only [this, hne]
  -- `q ≥ Q - EQ`
  have hq' := abs_le.1 eQ'
  have hqlo : Q - EQ ≤ val q := by linarith only [hq'.1]
  have hqpos : 0 < val q := lt_of_lt_of_le hQm0 hqlo
  -- `y = n/q`
  have hy_fin : Fin32 ((a * p) / q) := by
    refine Mathri.Sinh.div_fin32' hnfin fQ hqpos.ne' ?_
    rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
    have hq12 : (1 : ℝ) / 2 ≤ val q := hQm.trans hqlo
    have hn' : |n| ≤ 16 * 2 ^ (100 : ℤ) + 1 := by
      have : A * (|P| + NA) ≤ 16 * 2 ^ (100 : ℤ) :=
        mul_le_mul h16 hNb (by positivity) (by norm_num)
      have : η ≤ 1 := by rw [η_eq]; norm_num
      linarith only [hnabs, this, ‹A * (|P| + NA) ≤ 16 * 2 ^ (100 : ℤ)›]
    have : (16 * 2 ^ (100 : ℤ) + 1 : ℝ) ≤ 2 ^ (127 : ℤ) * (1 / 2) := by norm_num
    nlinarith only [hn', this, hq12]
  refine ⟨hy_fin, ?_⟩
  have hy := Mathri.Sinh.div_err32' fQ hy_fin
  rw [← hnd] at hy
  have hnq := quot_err h0 hqpos hQ0 hQm0 hqlo hne eQ'
  have hndq : |n / val q| ≤ (A * (|P| + NA) + η) / (Q - EQ) := by
    rw [abs_div, abs_of_pos hqpos]
    exact div_le_div₀ (by positivity) hnabs hQm0 hqlo
  calc |val ((a * p) / q) - A * P / Q|
      ≤ |val ((a * p) / q) - n / val q| + |n / val q - A * P / Q| := abs_sub_le _ _ _
    _ ≤ (u * ((A * (|P| + NA) + η) / (Q - EQ)) + η) +
          ((A * NA + η) / (Q - EQ) + A * |P| * EQ / ((Q - EQ) * Q)) := by
        refine add_le_add (hy.trans ?_) hnq
        have := mul_le_mul_of_nonneg_left hndq hu0
        linarith only [this]
    _ = A * ((u * (|P| + NA) + NA + |P| * EQ / Q) / (Q - EQ)) + (η * (u + 1) / (Q - EQ) + η) := by
        field_simp; ring

/-- **The rational kernel against its model**, from `mrA·Q ≤ Kr·P` on `[0, Xc²]`. -/
theorem ratKerM {one : Binary32} {ps qs : List Binary32} (h1 : Fin32 one) (hv1 : val one = 1)
    (hps : ∀ d ∈ ps, Fin32 d) (hqs : ∀ d ∈ qs, Fin32 d) {Xc Kr : ℝ} (hXc : Xc ≤ 16)
    (hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2), mrSafe (ps.map val) (qs.map val) S)
    (hround : ∀ S ∈ Set.Icc (0 : ℝ) (Xc ^ 2),
      mrA (ps.map val) (qs.map val) S * ratQ (qs.map val) S ≤ Kr * ratP (ps.map val) S)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (hle : val a ≤ Xc) :
    Fin32 (ratM one ps qs a) ∧
      |val (ratM one ps qs a) -
          val a * ratP (ps.map val) (val a ^ 2) / ratQ (qs.map val) (val a ^ 2)| ≤
        Kr * (val a * ratP (ps.map val) (val a ^ 2) / ratQ (qs.map val) (val a ^ 2)) +
          1 / 2 ^ 148 := by
  set A := val a with hAd
  have hS : A ^ 2 ∈ Set.Icc (0 : ℝ) (Xc ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ h0 hle 2⟩
  have hsf := hsafe _ hS
  obtain ⟨hfin, herr⟩ := ratM_spec one ps qs h1 hv1 hps hqs a ha h0 (hle.trans hXc) hsf
  refine ⟨hfin, herr.trans ?_⟩
  obtain ⟨-, -, hQm, -⟩ := hsf
  have hEQ0 := mEQ_nonneg (qs.map val) (sq_nonneg A)
  have hQ : 1 / 2 ≤ ratQ (qs.map val) (A ^ 2) := by unfold mQm at hQm; linarith only [hQm, hEQ0]
  have hQ0 : 0 < ratQ (qs.map val) (A ^ 2) := by linarith only [hQ]
  have hr := hround _ hS
  have hA : A * mrA (ps.map val) (qs.map val) (A ^ 2) ≤
      Kr * (A * ratP (ps.map val) (A ^ 2) / ratQ (qs.map val) (A ^ 2)) := by
    rw [show Kr * (A * ratP (ps.map val) (A ^ 2) / ratQ (qs.map val) (A ^ 2)) =
      A * (Kr * ratP (ps.map val) (A ^ 2) / ratQ (qs.map val) (A ^ 2)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [le_div_iff₀ hQ0]; exact hr
  have hB : mrB (qs.map val) (A ^ 2) ≤ 1 / 2 ^ 148 := by
    unfold mrB
    have hQm0 : 0 < mQm (qs.map val) (A ^ 2) := by linarith only [hQm]
    have : η * (u + 1) / mQm (qs.map val) (A ^ 2) ≤ η * (u + 1) * 2 := by
      rw [div_le_iff₀ hQm0]
      have : 0 ≤ η * (u + 1) := by unfold η u; positivity
      nlinarith only [this, hQm]
    have hη : η = 1 / 2 ^ 150 := by unfold η; norm_num
    have hu : u = 1 / 2 ^ 24 := by unfold u; norm_num
    rw [hη, hu] at this ⊢
    linarith only [this]
  linarith only [hA, hB]

/-- `s = a·a`, then `(a·P(s))/Q(s)` without FMA. -/
def ratMIR {Γ : List Ty} (ps qs : List Nat) : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "tanh a ~ a*P(s)/Q(s) with s = a*a, without FMA.") <| .let_ "s" (.mul (v# 0) (v# 0))
  (.div (.mul (v# 1) (hornerMIR 0x3f800000 ps)) (hornerMIR 0x3f800000 qs))

theorem ratMIR_eval {Γ : List Ty} (ps qs : List Nat) (a : Binary32) (ρ : Env Γ) :
    (ratMIR ps qs).eval (.cons a ρ) =
      ratM (ExecFloat.Binary.ofNatBits 0x3f800000) (ps.map ExecFloat.Binary.ofNatBits)
        (qs.map ExecFloat.Binary.ofNatBits) a := by
  unfold Exp.eval
  simp only [ratMIR, Exp.evalP, Env.get]
  rw [hornerMIR_eval, hornerMIR_eval]
  rfl

end Mathri.Sinh.NoFma
