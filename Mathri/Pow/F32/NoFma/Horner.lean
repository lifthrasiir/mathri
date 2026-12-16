/-
Horner's rule in binary32 without FMA, for the FMA-free binary32 powers within `2^N` ulp
(`Mathri.Pow.F32.P9.NoFma`, `Mathri.Pow.F32.P14.NoFma`): each step `fl(fl(s·q) + c)` (`hornerM`) on
an exact argument `s`, and its rounding error as an explicit real function of `S = val s`
(`hornerME`), which an instance checks with `interval` like `Mathri.Kernel.hornerE` of the FMA
programs.

The kernel `2^r ≈ 1 + r·(c1 + r·(c2 + …))` on `|r| ≤ 1/2` (`e2mK`, `Mathri.Exp2.e2pK` without FMA),
its program (`e2mKIR`) and its relative error from one inequality in `r` (`e2mKL_rel`).
-/
module

public import Mathri.Exp2.F32.P1.Poly
public import Mathri.IR
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

/-! ## Horner's rule with a product and a sum per step -/

/-- `c + s·(d + s·(…))`, coefficients from the lowest degree, each step a product and a sum. -/
def hornerM (s : Binary32) : Binary32 → List Binary32 → Binary32
  | c, [] => c
  | c, d :: ds => s * hornerM s d ds + c

/-- The error of the rounded product `fl(S·q)` against `S·Q`, for `q` within `E` of `Q`. -/
noncomputable def hmP (S Q E : ℝ) : ℝ := |S| * E + u * (|S * Q| + |S| * E) + η

/-- A bound on the error of `hornerM` on the exact argument `S`: the product's `hmP`, then the
sum's rounding. -/
noncomputable def hornerME (S : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    hmP S (hornerR S d ds) (hornerME S d ds) +
      u * (|S * hornerR S d ds + c| + hmP S (hornerR S d ds) (hornerME S d ds)) + η

/-- No step of `hornerM` overflows. -/
def hornerMSafe (S : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | c, d :: ds => hornerMSafe S d ds ∧
      |S * hornerR S d ds| + |S| * hornerME S d ds ≤ 2 ^ (127 : ℤ) ∧
      |S * hornerR S d ds + c| + hmP S (hornerR S d ds) (hornerME S d ds) ≤ 2 ^ (127 : ℤ)

theorem hornerME_nonneg (S : ℝ) : ∀ (c : ℝ) (cs : List ℝ), 0 ≤ hornerME S c cs
  | _, [] => le_refl _
  | c, d :: ds => by
    have := hornerME_nonneg S d ds
    unfold hornerME hmP
    positivity

/-- One step, on real numbers: `y = fl(m + c)` with `m = fl(S·q)`, `q` within `E` of `Q`. -/
private theorem step_real {S q Q E c m y U H : ℝ} (hU : 0 ≤ U) (he : |q - Q| ≤ E)
    (hm : |m - S * q| ≤ U * |S * q| + H) (hy : |y - (m + c)| ≤ U * |m + c| + H) :
    |S * q| ≤ |S * Q| + |S| * E ∧
      |m - S * Q| ≤ |S| * E + U * (|S * Q| + |S| * E) + H ∧
      |m + c| ≤ |S * Q + c| + (|S| * E + U * (|S * Q| + |S| * E) + H) ∧
      |y - (S * Q + c)| ≤ (|S| * E + U * (|S * Q| + |S| * E) + H) +
        U * (|S * Q + c| + (|S| * E + U * (|S * Q| + |S| * E) + H)) + H := by
  have hD : |S * q - S * Q| ≤ |S| * E := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hsq : |S * q| ≤ |S * Q| + |S| * E := by
    have := abs_sub_abs_le_abs_sub (S * q) (S * Q); linarith only [this, hD]
  have hm' : |m - S * Q| ≤ |S| * E + U * (|S * Q| + |S| * E) + H := by
    have h1 := abs_sub_le m (S * q) (S * Q)
    have h2 := mul_le_mul_of_nonneg_left hsq hU
    linarith only [h1, h2, hm, hD]
  have hmc : |m + c| ≤ |S * Q + c| + (|S| * E + U * (|S * Q| + |S| * E) + H) := by
    have := abs_sub_abs_le_abs_sub (m + c) (S * Q + c)
    rw [show m + c - (S * Q + c) = m - S * Q by ring] at this
    linarith only [this, hm']
  refine ⟨hsq, hm', hmc, ?_⟩
  have h3 := abs_sub_le y (m + c) (S * Q + c)
  rw [show m + c - (S * Q + c) = m - S * Q by ring] at h3
  have h4 := mul_le_mul_of_nonneg_left hmc hU
  linarith only [h3, h4, hy, hm']

/-- **Horner's rule with a product and a sum per step**: finite and within `hornerME` of its
exact value, when no step overflows. -/
theorem hornerM_spec (s : Binary32) (hs : Fin32 s) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → (∀ d ∈ cs, Fin32 d) →
      hornerMSafe (val s) (val c) (cs.map val) →
      Fin32 (hornerM s c cs) ∧
        |val (hornerM s c cs) - hornerR (val s) (val c) (cs.map val)| ≤
          hornerME (val s) (val c) (cs.map val)
  | c, [], hc, _, _ => ⟨hc, by simp [hornerM, hornerR, hornerME]⟩
  | c, d :: ds, hc, hcs, hsafe => by
    obtain ⟨hsafe', hp, hz⟩ := hsafe
    obtain ⟨hq, he⟩ := hornerM_spec s hs d ds (hcs d (by simp))
      (fun e he => hcs e (by simp [he])) hsafe'
    simp only [List.map_cons, hornerM, hornerR, hornerME, hmP] at hp hz ⊢
    generalize hornerM s d ds = q at hq he ⊢
    generalize hornerR (val s) (val d) (ds.map val) = Q at he hp hz ⊢
    generalize hornerME (val s) (val d) (ds.map val) = E at he hp hz ⊢
    have hu : (0 : ℝ) ≤ u := by positivity
    -- the product, then the sum
    have hD : |val s * val q - val s * Q| ≤ |val s| * E := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
    have hsq : |val s * val q| ≤ |val s * Q| + |val s| * E := by
      have := abs_sub_abs_le_abs_sub (val s * val q) (val s * Q); linarith only [this, hD]
    have fm := mul_fin hs hq (hsq.trans hp)
    have em := mul_err fm
    have hm : |val (s * q) - val s * Q| ≤ |val s| * E + u * (|val s * Q| + |val s| * E) + η := by
      have h1 := abs_sub_le (val (s * q)) (val s * val q) (val s * Q)
      have h2 := mul_le_mul_of_nonneg_left hsq hu
      linarith only [h1, h2, em, hD]
    have hmc : |val (s * q) + val c| ≤
        |val s * Q + val c| + (|val s| * E + u * (|val s * Q| + |val s| * E) + η) := by
      have := abs_sub_abs_le_abs_sub (val (s * q) + val c) (val s * Q + val c)
      rw [show val (s * q) + val c - (val s * Q + val c) = val (s * q) - val s * Q by ring] at this
      linarith only [this, hm]
    have fy := add_fin fm hc (hmc.trans hz)
    have ey : |val (s * q + c) - (val (s * q) + val c)| ≤ u * |val (s * q) + val c| + η := by
      rw [add_val fy]; exact round_err _
    exact ⟨fy, (step_real hu he em ey).2.2.2⟩

/-! ## The kernel of `2^r` -/

/-- `p ≈ 2^r`: `hornerM` on `1, c1, …` in `r`. -/
def e2mK (cs : List Binary32) (r : Binary32) : Binary32 := hornerM r Exp2.e2ONE cs

/-- On `|S| ≤ 1/2` with coefficients of magnitude at most `2`, Horner stays within `4` with an
error below `1`, and no step overflows. -/
theorem hornerM_le2 {S : ℝ} (hS : |S| ≤ 1 / 2) :
    ∀ (c : ℝ) (cs : List ℝ), |c| ≤ 2 → (∀ d ∈ cs, |d| ≤ 2) →
      |hornerR S c cs| ≤ 4 ∧ hornerME S c cs ≤ 1 ∧ hornerMSafe S c cs
  | c, [], hc, _ => ⟨by simp only [hornerR]; linarith only [hc], by simp [hornerME], trivial⟩
  | c, d :: ds, hc, hds => by
    obtain ⟨hR, hE, hsafe⟩ := hornerM_le2 hS d ds (hds d (by simp))
      (fun e he => hds e (by simp [he]))
    have hE0 := hornerME_nonneg S d ds
    simp only [hornerR, hornerME, hornerMSafe, hmP]
    generalize hornerR S d ds = R at hR ⊢
    generalize hornerME S d ds = E at hE hE0 ⊢
    have hu : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have hu0 : 0 ≤ u := by positivity
    have hη : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
    have hη0 : 0 ≤ η := by positivity
    generalize u = U at hu hu0 ⊢
    generalize η = H at hη hη0 ⊢
    have hSR : |S * R| ≤ 2 := by
      rw [abs_mul]
      have := mul_le_mul hS hR (abs_nonneg _) (by norm_num)
      linarith only [this]
    have hSRc : |S * R + c| ≤ 4 := (abs_add_le _ _).trans (by linarith only [hSR, hc])
    have hSE : |S| * E ≤ 1 / 2 := by
      have := mul_le_mul hS hE hE0 (by norm_num)
      linarith only [this]
    have hSE0 : 0 ≤ |S| * E := by positivity
    have hP1 : U * (|S * R| + |S| * E) ≤ 1 / 1000 * (5 / 2) :=
      mul_le_mul hu (by linarith only [hSR, hSE]) (by positivity) (by norm_num)
    have hP : |S| * E + U * (|S * R| + |S| * E) + H ≤ 51 / 100 := by
      linarith only [hSE, hP1, hη]
    have hP0 : 0 ≤ |S| * E + U * (|S * R| + |S| * E) + H := by positivity
    have hQ1 : U * (|S * R + c| + (|S| * E + U * (|S * R| + |S| * E) + H)) ≤ 1 / 1000 * 5 :=
      mul_le_mul hu (by linarith only [hSRc, hP]) (by positivity) (by norm_num)
    have h127 : (5 : ℝ) ≤ 2 ^ (127 : ℤ) := by rw [two_127]; norm_num
    generalize (2 : ℝ) ^ (127 : ℤ) = B at h127 ⊢
    refine ⟨hSRc, ?_, hsafe, ?_, ?_⟩
    · linarith only [hP, hQ1, hη]
    · linarith only [hSR, hSE, h127]
    · linarith only [hSRc, hP, h127]

/-- **The kernel's relative error** with coefficients up to `2`, from one inequality in `r` that
an instance checks with `interval`. -/
theorem e2mKL_rel {cs : List Binary32} (hcs : ∀ d ∈ cs, Fin32 d) (hc2 : ∀ d ∈ cs, |val d| ≤ 2)
    {ε : ℝ}
    (hnum : ∀ r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      hornerME r 1 (cs.map val) + (|hornerR r 1 (cs.map val) - Exp2.e2T 10 r| + 1 / 2 ^ 36) ≤
        ε * (2 : ℝ) ^ r)
    {r : Binary32} (hr : Fin32 r) (h : |val r| ≤ 1 / 2) :
    Fin32 (e2mK cs r) ∧ |val (e2mK cs r) - (2 : ℝ) ^ val r| ≤ ε * (2 : ℝ) ^ val r := by
  obtain ⟨hONE, hONEv⟩ := Exp2.e2ONE_dec
  have hsafe : hornerMSafe (val r) (val Exp2.e2ONE) (cs.map val) := by
    rw [hONEv]
    refine (hornerM_le2 h 1 _ (by norm_num) ?_).2.2
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact hc2 d' hd'
  obtain ⟨hfin, herr⟩ := hornerM_spec r hr Exp2.e2ONE cs hONE hcs hsafe
  rw [hONEv] at herr
  refine ⟨hfin, ?_⟩
  have hT := Exp2.e2T_near h
  have hn := hnum (val r) ⟨by linarith only [(abs_le.1 h).1], (abs_le.1 h).2⟩
  unfold e2mK
  calc |val (hornerM r Exp2.e2ONE cs) - (2 : ℝ) ^ val r|
      ≤ |val (hornerM r Exp2.e2ONE cs) - hornerR (val r) 1 (cs.map val)| +
          (|hornerR (val r) 1 (cs.map val) - Exp2.e2T 10 (val r)| +
            |(2 : ℝ) ^ val r - Exp2.e2T 10 (val r)|) := by
        refine (abs_sub_le _ (hornerR (val r) 1 (cs.map val)) _).trans (add_le_add le_rfl ?_)
        rw [abs_sub_comm ((2 : ℝ) ^ val r)]
        exact abs_sub_le _ _ _
    _ ≤ ε * (2 : ℝ) ^ val r := by linarith only [herr, hT, hn]

/-! ## The program -/

/-- The kernel by Horner's scheme on `r` (variable 0), `1 + r·(c1 + r·(c2 + …))` with the
coefficient words `[c1, …, cn]`, a product and a sum per step (`e2mK`). -/
def hornerMKIR {Γ : List Ty} : List Nat → Exp (.f32 :: Γ) .f32 → Exp (.f32 :: Γ) .f32
  | [], acc => acc
  | c :: cs, acc => .add (.mul (v# 0) (hornerMKIR cs (.f32 c))) acc

theorem hornerMKIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    ∀ (cs : List Nat) (acc : Exp (.f32 :: Γ) .f32),
      (hornerMKIR cs acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
        hornerM r (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ))
          (cs.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32))
  | [], _ => rfl
  | c :: cs, acc => by
    simp only [hornerMKIR, Exp.evalP, Env.get, List.map_cons, hornerM]
    rw [hornerMKIR_eval r ρ cs]
    rfl

/-- The kernel: `hornerMKIR` closed by the constant term `1`. -/
def e2mKIR {Γ : List Ty} (cs : List Nat) : Exp (.f32 :: Γ) .f32 := hornerMKIR cs (.f32 0x3f800000)

theorem e2mKIR_eval {Γ : List Ty} (r : Binary32) (ρ : Env Γ) (cs : List Nat) :
    (e2mKIR cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2mK (cs.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r := by
  rw [e2mKIR, hornerMKIR_eval]
  rfl

end Mathri.Pow
