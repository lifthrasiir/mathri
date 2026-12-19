/-
The binary32 `exp2m1f` tiers in binary32 arithmetic (`p3`, `p14`) and their promise: the program of
the `expm1f` tiers (`Mathri.Expm1.em1pIR`) with the reduction of `exp2f_p6`
(`Mathri.Exp2.e2pRedL_spec`) and the kernel `Mathri.Exp2m1.e2m1K` (`e2m1KN` without FMA). With
`ax = bits(x) & 0x7fffffff`:

    if ax - 1 < 0x42adffff (unsigned)       -- 0 < |x| < 87: not ±0, NaN or ±∞
      t = x + 1.5·2^23                      -- 1.5·2^23 + n, n = round(x)
      n = t - 1.5·2^23
      r = x - n                             -- exact, |r| ≤ 1/2, r = x at n = 0
      q = K(r)                              -- ≈ 2^r - 1
      s = ofBits((bits(t) + 127 - 0x4b400000) << 23)     -- 2^n
      fma(q, s, s - 1)                      -- with FMA; q·s + (s - 1) without
    else
      the program `slow` (`mathri_exp2m1f_p0`) on the same `x`

`2^x - 1 = 2^n·e^ρ - 1` with `ρ = r·log 2`, `|ρ| ≤ 0.347`, so the finish of `expm1f`
(`Mathri.Expm1.em1FinF`, `em1FinN`) applies as it is, with no reduction error. `e2m1pF_spec`:
within `2^N` ulp for a kernel within `εq·|2^r - 1| + 9η` of `2^r - 1` when
`εq·2^24 + 9/2 ≤ 2^N` (at `n = 0`, where the result is `q`) and
`Kfin εq (13η) + 2^-100 ≤ 2^(N-24)` (at `n ≠ 0`, where `|2^x - 1| ≥ 0.29`).
-/
module

public import Mathri.Expm1.F32.PnFn
public import Mathri.Exp2m1.F32.PnKer
public import Mathri.Exp2m1.Spec
public import Mathri.Exp2.F32.PnRed
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F32 Mathri.Expm1 FloatLib.Floats

/-! ## The reduction and the kernels -/

/-- `t = x + 1.5·2^23`. -/
noncomputable def e2m1T (x : Binary32) : Binary32 := x + Mathri.Pi.c15

/-- `r = x - n`. -/
noncomputable def e2m1R (n x : Binary32) : Binary32 := x - n

/-- `t` on `x`. -/
def e2m1TIR : Exp [.f32] .f32 := .add (v# 0) (.f32 0x4b400000)

/-- `r` in the context `[n, t, x]`. -/
def e2m1RIR : Exp [.f32, .f32, .f32] .f32 := .sub (v# 2) (v# 0)

theorem e2m1TIR_eval (x : Binary32) :
    e2m1TIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = e2m1T x := rfl

theorem e2m1RIR_eval (n t x : Binary32) :
    e2m1RIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons t (.cons x .nil))) =
      e2m1R n x := rfl

/-- `fma(r·r, P(r), r·C1)`, `P` by Horner's scheme with FMA on the words `c :: cs`. -/
def e2m1KIR (c1 c : Nat) (cs : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .fma (.mul (v# 0) (v# 0)) (Mathri.Exp2.hornerKIR cs (.f32 c)) (.mul (v# 0) (.f32 c1))

/-- `r·r·P(r) + r·C1`, `P` by Horner's scheme without FMA. -/
def e2m1KNIR (c1 c : Nat) (cs : List Nat) {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .add (.mul (.mul (v# 0) (v# 0)) (Mathri.Exp2.hornerNKIR cs (.f32 c))) (.mul (v# 0) (.f32 c1))

theorem e2m1KIR_eval (c1 c : Nat) (cs : List Nat) {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    (e2m1KIR c1 c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2m1K (ExecFloat.Binary.ofNatBits c1) (ExecFloat.Binary.ofNatBits c)
        (cs.map fun w => ExecFloat.Binary.ofNatBits w) r := by
  simp only [e2m1KIR, Exp.evalP, Env.get, Mathri.Exp2.hornerKIR_eval, e2m1K]

theorem e2m1KNIR_eval (c1 c : Nat) (cs : List Nat) {Γ : List Ty} (r : Binary32) (ρ : Env Γ) :
    (e2m1KNIR c1 c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      e2m1KN (ExecFloat.Binary.ofNatBits c1) (ExecFloat.Binary.ofNatBits c)
        (cs.map fun w => ExecFloat.Binary.ofNatBits w) r := by
  simp only [e2m1KNIR, Exp.evalP, Env.get, Mathri.Exp2.hornerNKIR_eval, e2m1KN]

/-! ## The promise -/

private theorem ulp_ge_min (v : ℝ) : 2 * η ≤ ulp v := by
  obtain ⟨c, hc, he, -⟩ := ulp_spec v
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
  rw [he, η_eq]; norm_num at this ⊢; linarith only [this]

private theorem not_cond_zero : ¬ em1pCond zero32 := by decide

private theorem not_cond_nzero : ¬ em1pCond nzero32 := by decide

/-- `|r| ≤ 1/2` gives `|r·log 2| ≤ 0.347`. -/
private theorem rho_le {R : ℝ} (h : |R| ≤ 1 / 2) : |R * Real.log 2| ≤ 347 / 1000 := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 6932 / 10000 := by
    have h := Mathri.Real.ln2_mem.2
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 6932 / 10000 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [h, this]
  rw [abs_mul, abs_of_pos hL0]
  calc |R| * Real.log 2 ≤ 1 / 2 * (6932 / 10000) := mul_le_mul h hL1 hL0.le (by norm_num)
    _ ≤ 347 / 1000 := by norm_num

/-- **The fast path** on `0 < |x| < 87`: within `2^N` ulp. -/
private theorem e2m1p_fast {fma : Bool} {K : Binary32 → Binary32} {εq : ℝ} {N : ℤ}
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - ((2 : ℝ) ^ val r - 1)| ≤ εq * |(2 : ℝ) ^ val r - 1| + 9 * η)
    (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 9 / 2 ≤ (2 : ℝ) ^ N)
    (hN1 : Kfin εq (13 * η) + 1 / 2 ^ 100 ≤ (2 : ℝ) ^ N * 2 ^ (-24 : ℤ))
    {x : Binary32} (hx : Fin32 x) (h87 : |val x| < 87) :
    Fin32 (em1pFast fma e2m1T e2m1R K x) ∧
      |val (em1pFast fma e2m1T e2m1R K x) - ((2 : ℝ) ^ val x - 1)| ≤
        2 ^ N * ulp ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨n, hn, htf, htv, hrf, hrv, hxk⟩ := Mathri.Exp2.e2pRedL_spec hx (by linarith only [h87])
  have hn126 : |n| ≤ 126 := hn.trans (by norm_num)
  obtain ⟨hsf, hsv⟩ := Mathri.Exp2.e2pScale_spec htf htv hn126
  set r := x - (x + Mathri.Pi.c15 - Mathri.Pi.c15) with hrdef
  obtain ⟨hqf, hq⟩ := hK r hrf (by rw [hrv]; exact hxk)
  rw [hrv] at hq
  set q := K r with hqdef
  have hη : (0 : ℝ) ≤ η := by positivity
  have hfast : em1pFast fma e2m1T e2m1R K x = if fma then
      ExecFloat.Binary.fma q (Mathri.Exp2.e2pScale (x + Mathri.Pi.c15))
        (Mathri.Exp2.e2pScale (x + Mathri.Pi.c15) - one32)
      else q * Mathri.Exp2.e2pScale (x + Mathri.Pi.c15) +
        (Mathri.Exp2.e2pScale (x + Mathri.Pi.c15) - one32) := rfl
  rw [hfast]
  set s := Mathri.Exp2.e2pScale (x + Mathri.Pi.c15)
  set R := val x - n with hRd
  have hρ : |R * Real.log 2| ≤ 347 / 1000 := rho_le hxk
  have hE : (2 : ℝ) ^ R = Real.exp (R * Real.log 2) := Mathri.Real.two_rpow_eq R
  obtain ⟨hE1, hE2⟩ := exp_rng hρ
  by_cases h0 : n = 0
  · -- `n = 0`: the result is `q`, `r = x`
    rw [h0, zpow_zero] at hsv
    have hRx : R = val x := by rw [hRd, h0, Int.cast_zero, sub_zero]
    have hq1 : |val q| ≤ 1 := by
      have h1 : |(2 : ℝ) ^ R - 1| ≤ 1 / 2 := by
        rw [hE, abs_le]; constructor <;> linarith only [hE1, hE2]
      have := abs_sub_abs_le_abs_sub (val q) ((2 : ℝ) ^ R - 1)
      have h2 := mul_le_mul hεq1 h1 (abs_nonneg _) (by norm_num)
      have : η ≤ 1 / 1000 := by rw [η_eq]; norm_num
      lin
    have hy : Fin32 (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) ∧
        val (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) =
          val q := by
      cases fma
      · exact em1Fin0N hsf hsv hqf hq1
      · exact em1Fin0F hsf hsv hqf hq1
    refine ⟨hy.1, ?_⟩
    rw [hy.2, ← hRx]
    have hu1 := ulp_ge ((2 : ℝ) ^ R - 1)
    have hu2 := ulp_ge_min ((2 : ℝ) ^ R - 1)
    generalize ulp ((2 : ℝ) ^ R - 1) = U at hu1 hu2 ⊢
    generalize |(2 : ℝ) ^ R - 1| = A at hq hu1
    have e1 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [e1] at hu1
    have h3 : εq * A ≤ εq * 2 ^ 24 * U := by
      have := mul_le_mul_of_nonneg_left hu1 hεq
      have e3 : εq * (1 / 2 ^ 24 * A) = εq * A / 2 ^ 24 := by ring
      rw [e3, div_le_iff₀ (by norm_num)] at this; linarith only [this]
    have hU0 : 0 ≤ U := le_trans (by positivity) hu2
    have h4 : 9 * η ≤ 9 / 2 * U := by lin
    have h5 : (εq * 2 ^ 24 + 9 / 2) * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right hN0 hU0
    lin
  · -- `n ≠ 0`
    set ρ := R * Real.log 2 with hρd
    have hqρ : |val q - (Real.exp ρ - 1)| ≤ εq * |Real.exp ρ - 1| + 13 * η * Real.exp ρ := by
      rw [← hE]
      have : 9 * η ≤ 13 * η * (2 : ℝ) ^ R := by rw [hE]; nlinarith only [hη, hE1]
      linarith only [hq, this]
    have hεa1 : 13 * η ≤ 1 / 16 := by rw [η_eq]; norm_num
    have hy : Fin32 (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) ∧
        |val (if fma then ExecFloat.Binary.fma q s (s - one32) else q * s + (s - one32)) -
          (2 ^ n * Real.exp ρ - 1)| ≤ Kfin εq (13 * η) * |2 ^ n * Real.exp ρ - 1| + 5 * η := by
      cases fma
      · exact em1FinN h0 hn126 hsf hsv hqf hρ hεq (hεq1.trans (by norm_num)) (by positivity)
          hεa1 hqρ
      · exact em1FinF h0 hn126 hsf hsv hqf hρ hεq (hεq1.trans (by norm_num)) (by positivity)
          hεa1 hqρ
    refine ⟨hy.1, ?_⟩
    have hx2 : (2 : ℝ) ^ val x = 2 ^ n * Real.exp ρ := by
      rw [hρd, ← hE, ← Mathri.Real.two_rpow_int, ← Mathri.Real.two_rpow_add, hRd]; ring_nf
    rw [hx2]
    obtain ⟨-, -, -, he29⟩ := em1_growth h0 hρ
    have hul := ulp_ge (2 ^ n * Real.exp ρ - 1)
    generalize |(2 : ℝ) ^ n * Real.exp ρ - 1| = A at he29 hul hy
    generalize ulp ((2 : ℝ) ^ n * Real.exp ρ - 1) = U at hul ⊢
    have h5 : 5 * η ≤ 1 / 2 ^ 100 * A := by
      have : 5 * η ≤ 1 / 2 ^ 100 * (29 / 100) := by rw [η_eq]; norm_num
      have h' : 1 / 2 ^ 100 * (29 / 100) ≤ 1 / 2 ^ 100 * A :=
        mul_le_mul_of_nonneg_left he29 (by norm_num)
      linarith only [this, h']
    have h6 : (Kfin εq (13 * η) + 1 / 2 ^ 100) * A ≤ 2 ^ N * 2 ^ (-24 : ℤ) * A :=
      mul_le_mul_of_nonneg_right hN1 (by linarith only [he29])
    have h7 : 2 ^ N * 2 ^ (-24 : ℤ) * A ≤ 2 ^ N * U := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hul (by positivity)
    have hK' : (Kfin εq (13 * η) + 1 / 2 ^ 100) * A =
        Kfin εq (13 * η) * A + 1 / 2 ^ 100 * A := by ring
    refine hy.2.trans ?_
    generalize (2 : ℝ) ^ N * 2 ^ (-24 : ℤ) * A = P at h6 h7
    generalize Kfin εq (13 * η) = Kf at h6 hK' ⊢
    generalize (2 : ℝ) ^ N * U = W at h7 ⊢
    generalize 1 / (2 : ℝ) ^ 100 * A = B at h5 hK'
    linarith only [h5, h6, h7, hK']

/-- **Within `2^N` ulp**, with no axiom. -/
theorem e2m1pF_spec {fma : Bool} {K : Binary32 → Binary32} {slow : Binary32 → Binary32} {εq : ℝ}
    {N : ℤ} (hslow : Exp2m1Spec32 slow 0)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - ((2 : ℝ) ^ val r - 1)| ≤ εq * |(2 : ℝ) ^ val r - 1| + 9 * η)
    (hN : 0 ≤ N) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 9 / 2 ≤ 2 ^ N)
    (hN1 : Kfin εq (13 * η) + 1 / 2 ^ 100 ≤ 2 ^ N * 2 ^ (-24 : ℤ)) :
    Exp2m1Spec32 (em1pF fma e2m1T e2m1R K slow) N := by
  obtain ⟨hp0, hhi, hnan, hinf, hninf, hz, hnz⟩ := hslow
  have hslowE : ∀ x : Binary32, ¬ em1pCond x → em1pF fma e2m1T e2m1R K slow x = slow x := by
    intro x hx; unfold em1pF; simp only [hx, ite_false]
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_zpow₀ (by norm_num) hN
  refine ⟨fun x hx hmax => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hc : em1pCond x
    · obtain ⟨hxf, h87, -⟩ := em1p_cond hc
      have hE : em1pF fma e2m1T e2m1R K slow x = em1pFast fma e2m1T e2m1R K x := by
        unfold em1pF; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
      rw [hE]
      exact e2m1p_fast hK hεq hεq1 hN0 hN1 hxf h87
    · rw [hslowE x hc]
      obtain ⟨hf, hb⟩ := hp0 x hx hmax
      refine ⟨hf, hb.trans ?_⟩
      rw [zpow_zero, one_mul]
      exact le_mul_of_one_le_left (le_trans (by positivity) (ulp_ge_min _)) h2N
  · rw [hslowE x (fun hc => by
      have := (abs_lt.1 (em1p_cond hc).2.1).2
      linarith)]
    exact hhi x hx h
  · rw [hslowE x (fun hc => nan_not_fin hx (em1p_cond hc).1)]
    exact hnan x hx
  · rw [hslowE inf32 (fun hc => absurd (em1p_cond hc).1 (by decide))]; exact hinf
  · rw [hslowE ninf32 (fun hc => absurd (em1p_cond hc).1 (by decide))]; exact hninf
  · rw [hslowE zero32 not_cond_zero]; exact hz
  · rw [hslowE nzero32 not_cond_nzero]; exact hnz

/-- **The promise of an instance**: `e2m1pF_spec` on the program. -/
theorem e2m1pFn_spec {fma : Bool} {ker : ∀ {Δ : List Ty}, Exp (.f32 :: Δ) .f32}
    {slow : Exp [.f32] .f32} {K : Binary32 → Binary32}
    (hker : ∀ {Δ : List Ty} (r : Binary32) (ρ : Env Δ),
      (ker (Δ := Δ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) = K r)
    (name : String) {εq : ℝ} {N : ℤ}
    (hslow : Exp2m1Spec32 (fun x => slow.eval (.cons x .nil)) 0)
    (hK : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
      Fin32 (K r) ∧ |val (K r) - ((2 : ℝ) ^ val r - 1)| ≤ εq * |(2 : ℝ) ^ val r - 1| + 9 * η)
    (hN : 0 ≤ N) (hεq : 0 ≤ εq) (hεq1 : εq ≤ 1 / 32)
    (hN0 : εq * 2 ^ 24 + 9 / 2 ≤ 2 ^ N)
    (hN1 : Kfin εq (13 * η) + 1 / 2 ^ 100 ≤ 2 ^ N * 2 ^ (-24 : ℤ)) :
    Exp2m1Spec32 (em1pFn fma e2m1TIR e2m1RIR ker slow name).run N := by
  rw [show (em1pFn fma e2m1TIR e2m1RIR ker slow name).run = _ from
    funext (em1pFn_run e2m1TIR_eval e2m1RIR_eval hker name)]
  exact e2m1pF_spec hslow hK hN hεq hεq1 hN0 hN1

end Mathri.Exp2m1
