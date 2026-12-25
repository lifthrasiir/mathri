/-
The cores of the binary64 `asinpi` and `acospi` tiers with FMA (`Mathri.Atanpi.asinpiArc`,
`acospiArc`) around a kernel (`Mathri.Atanpi.ArcKerOK ker δ₀ δ₁ ρ`): `asinpiArc_ok` and
`quickAcospi_spec`, within `2^p` ulp. For `f` the value of the function, the kernel is the rounding
of a `v` with, relative or absolute,

    asinpi, a < 1/2; acospi, x ≥ 1/2:   |v - f| ≤ (π·(δ₀ + δ₁) + ρ)·f          (|M| ≤ π·f)
    the others, f ≥ 1/6:                |v - f| ≤ δ₀ + ρ·f                     (|M| ≤ 1, or 1/2)

and `ArcFin δ₀ δ₁ ρ p` asks that such a `v` rounds within `2^p` ulp of `f`: `arcFin_faith` for
`p = 0`, `arcFin_of` for `p ≥ 1`.
-/
module

public import Mathri.Atanpi.F64.ArcKer
import Mathri.Atan.F64.CR.RowRed
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.P0.SqRed
import Mathri.Atan.F64.PnShell
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.P0.AcosSpec
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The last rounding -/

/-- What the last rounding needs of the bounds. -/
def ArcFin (δ0 δ1 ρ : ℝ) (p : ℤ) : Prop :=
  ∀ v f : ℝ, 1 / 2 ^ 84 ≤ f → f ≤ 1 →
    ((1 / 6 ≤ f ∧ |v - f| ≤ δ0 + 1 / 2 ^ 95 + ρ * f) ∨
      |v - f| ≤ (3142 / 1000 * (δ0 + δ1) + ρ + 1 / 2 ^ 95) * f) →
    |Model.roundAt fmt v - f| ≤ 2 ^ p * ulp f

private theorem ulp_low {f : ℝ} (h : 1 / 8 ≤ f) : 1 / 2 ^ 55 ≤ ulp f := by
  have := ulp_ge_pow (v := f) (E := -3) (by
    rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  refine le_trans (le_of_eq ?_) this
  norm_num

private theorem ulp_rel {f : ℝ} (h : 0 < f) : f / 2 ^ 53 ≤ ulp f := by
  have := ulp_ge f
  rw [abs_of_pos h, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

theorem arcFin_faith {δ0 δ1 : ℝ} (h0 : δ0 + 1 / 2 ^ 95 ≤ 1 / 2 ^ 56)
    (h1 : 3142 / 1000 * (δ0 + δ1) + 1 / 2 ^ 95 ≤ 1 / 2 ^ 54) : ArcFin δ0 δ1 0 0 := by
  intro v f hs hf1 h
  have hf : 0 < f := lt_of_lt_of_le (by positivity) hs
  rw [zpow_zero, one_mul]
  refine faithful ?_
  rcases h with ⟨h6, h⟩ | h
  · have := ulp_low (f := f) (by linarith only [h6])
    linarith only [this, h, h0]
  · have := ulp_rel hf
    have k := mul_le_mul_of_nonneg_right h1 hf.le
    linarith only [this, h, k]

theorem arcFin_of {δ0 δ1 ρ : ℝ} {p : ℤ} (hδ0 : 0 ≤ δ0) (hδ1 : 0 ≤ δ1) (hδ : δ0 + δ1 ≤ 1 / 2 ^ 14)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 20)
    (h0 : (δ0 + 1 / 2 ^ 95) * 2 ^ 55 + ρ * 2 ^ 53 + 1001 / 1000 ≤ 2 ^ p)
    (h1 : (3142 / 1000 * (δ0 + δ1) + ρ + 1 / 2 ^ 95) * 2 ^ 53 + 1001 / 1000 ≤ 2 ^ p) :
    ArcFin δ0 δ1 ρ p := by
  intro v f hs hf1 h
  have hf : 0 < f := lt_of_lt_of_le (by positivity) hs
  have hu := ulp_rel hf
  have hu0 : 0 ≤ ulp f := le_trans (by positivity) hu
  have hr := rn_err v
  have t := abs_sub_le (Model.roundAt fmt v) v f
  have hvf := abs_le_of_sub (x := v) (y := f) (le_refl _)
  rw [abs_of_pos hf] at hvf
  have k3 := mul_le_mul_of_nonneg_right hρ hf.le
  rcases h with ⟨h6, h⟩ | h
  · have h8 := ulp_low (f := f) (by linarith only [h6])
    have k1 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ (δ0 + 1 / 2 ^ 95) * 2 ^ 55)
    have k2 := mul_le_mul_of_nonneg_right h0 hu0
    have k4 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ρ * 2 ^ 53)
    linarith only [t, hr, h, k1, k2, k3, k4, hu, hvf, h6, hδ, hδ1]
  · have k2 := mul_le_mul_of_nonneg_right h1 hu0
    have hR : 0 ≤ 3142 / 1000 * (δ0 + δ1) + ρ + 1 / 2 ^ 95 := by positivity
    have k4 := mul_le_mul_of_nonneg_left hu (mul_nonneg hR (by positivity : (0 : ℝ) ≤ 2 ^ 53))
    have k5 := mul_le_mul_of_nonneg_right hδ hf.le
    linarith only [t, hr, h, k2, k3, k4, k5, hu, hvf, hs]

/-! ## The arms -/

private theorem le_asin {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : z ≤ Real.arcsin z := by
  have h2 := Real.arcsin_nonneg.2 h0
  have := Real.sin_le h2
  rwa [Real.sin_arcsin (by linarith only [h0]) h1] at this

theorem arc_asin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six]
  exact Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])

/-- `M·S(z)` is `arcsin(z)/π` times `M/z`. -/
private theorem mul_arcS {z c : ℝ} (hz : 0 < z) : c * z * arcS z = c * (Real.arcsin z / Real.pi) := by
  unfold arcS; field_simp

/-- `z ≤ 3.142·arcsin(z)/π`. -/
theorem arc_le_arc {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : z ≤ 3142 / 1000 * (Real.arcsin z / Real.pi) := by
  have hp := Real.pi_pos
  have k := le_asin h0 h1
  rw [mul_div_assoc', le_div_iff₀ hp]
  have := mul_le_mul k (Real.pi_lt_d4.le) hp.le (h0.trans k)
  linarith only [this, h0.trans k]

/-- `z = √((1 - a)/2)`, from `1/2` up. -/
theorem arc_hi_z {a : ℝ} (h0 : 1 / 2 ≤ a) (h1 : a < 1) :
    0 < √((1 - a) / 2) ∧ √((1 - a) / 2) ≤ 1 / 2 ∧
      √((1 - a) / 2) * √((1 - a) / 2) = (1 - a) * (1 / 2) ∧
      √(2 * (1 - a)) = 2 * √((1 - a) / 2) := by
  have hp : 0 < (1 - a) / 2 := by linarith only [h1]
  refine ⟨Real.sqrt_pos.2 hp, ?_, ?_, ?_⟩
  · rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [h0])
  · rw [Real.mul_self_sqrt hp.le]; ring
  · rw [show 2 * (1 - a) = 2 ^ 2 * ((1 - a) / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]

theorem arc_lo_iff {a : Binary64} (fa : Fin64 a) : rkLo a = true ↔ val a < 1 / 2 := by
  unfold rkLo
  rw [decide_eq_true_iff, lt_iff fa sq_half.1, sq_half.2]

/-- `w` below `1/2`. -/
private theorem near_lo {a : Binary64} (fa : Fin64 a) (h0 : 0 < val a) (h1 : val a < 1 / 2) :
    ArcNear (arcW a) (val a) 1 := by
  have hlo := (arc_lo_iff fa).2 h1
  obtain ⟨fw, w0, w1, ew, -⟩ := sq_wA fa h0.le h1
  have e : arcW a = a * a := by unfold arcW; rw [hlo]; rfl
  rw [e]
  refine ⟨fw, h0, h1.le, by norm_num, le_rfl, ew.trans ?_, w0, w1⟩
  have := mul_le_mul h1.le h1.le h0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [abs_of_nonneg (mul_self_nonneg _)]
  linarith only [this]

/-- `w` from `1/2` up: exact. -/
private theorem near_hi {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    ArcNear (arcW a) √((1 - val a) / 2) 0 := by
  have hlo : rkLo a = false := Bool.eq_false_iff.2 fun h => absurd ((arc_lo_iff fa).1 h) (not_lt.2 h0)
  obtain ⟨fw, ew, -⟩ := sq_wB fa h0 h1
  replace ew : val ((d64 wOne64 - a) * d64 wHalf64) = (1 - val a) / 2 := ew
  obtain ⟨z0, z1, zz, -⟩ := arc_hi_z h0 h1
  have e : arcW a = (d64 wOne64 - a) * d64 wHalf64 := by unfold arcW; rw [hlo]; rfl
  rw [e]
  refine ⟨fw, z0, z1, le_rfl, by norm_num, ?_, by rw [ew]; linarith only [h1], ?_⟩
  · rw [ew, zz]; norm_num [div_eq_mul_inv]
  · rw [ew]; linarith only [h0]

section
variable {ker : ArcKer} {ν δ0 δ1 ρ : ℝ} (hk : ArcKerOKv ν ker δ0 δ1 ρ) {p : ℤ} (hf : ArcFin δ0 δ1 ρ p)
include hk hf

/-- The arms with `C = 0`: `|M| ≤ 3.142·f`. -/
private theorem arm_rel {w m ml C : Binary64} {z ω M f : ℝ} (hδ0 : 0 ≤ δ0) (hδ1 : 0 ≤ δ1)
    (hw : ArcNear w z ω) (fm : Fin64 m) (fml : Fin64 ml) (fC : Fin64 C) (hM1 : |M| ≤ 1)
    (hm : |val m + val ml - M| ≤ |M| * ν + 1 / 2 ^ 190)
    (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) (hm0 : 1 / 2 ^ 60 ≤ |val m|) (vC : val C = 0)
    (hfe : M * arcS z = f) (h0 : 1 / 2 ^ 84 ≤ f) (h1 : f ≤ 1) (hMf : |M| ≤ 3142 / 1000 * f) :
    Fin64 (ker w m ml C) ∧ |val (ker w m ml C) - f| ≤ 2 ^ p * ulp f := by
  obtain ⟨fy, v, vy, hv⟩ := hk w m ml C z ω M hw fm fml fC hM1 hm hml hm0 (Or.inl vC)
  refine ⟨fy, ?_⟩
  rw [vy]
  refine hf v f h0 h1 (Or.inr ?_)
  have hf0 : 0 ≤ f := le_trans (by positivity) h0
  rw [vC, zero_add, hfe, abs_of_nonneg hf0, zero_div, add_zero] at hv
  have hω := mul_le_mul_of_nonneg_right hw.ω1 hδ1
  have hω0 := mul_nonneg hw.ω0 hδ1
  have k1 := mul_le_mul hMf (show δ0 + ω * δ1 ≤ δ0 + δ1 by linarith only [hω])
    (by linarith only [hδ0, hω0]) (by linarith only [hf0])
  linarith only [hv, k1, h0]

/-- The arms with `C ≥ 1/2`: `f ≥ 1/6`. -/
private theorem arm_abs {w m ml C : Binary64} {z ω M f : ℝ}
    (hw : ArcNear w z ω) (fm : Fin64 m) (fml : Fin64 ml) (fC : Fin64 C) (hM1 : |M| ≤ 1)
    (hm : |val m + val ml - M| ≤ |M| * ν + 1 / 2 ^ 190)
    (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) (hm0 : 1 / 2 ^ 60 ≤ |val m|)
    (hC : 1 / 2 ≤ val C ∧ val C ≤ 1)
    (hfe : val C + M * arcS z = f) (h0 : 1 / 6 ≤ f) (h1 : f ≤ 1)
    (hM : |M| * (δ0 + ω * δ1) ≤ δ0) :
    Fin64 (ker w m ml C) ∧ |val (ker w m ml C) - f| ≤ 2 ^ p * ulp f := by
  obtain ⟨fy, v, vy, hv⟩ := hk w m ml C z ω M hw fm fml fC hM1 hm hml hm0 (Or.inr hC)
  refine ⟨fy, ?_⟩
  rw [vy]
  refine hf v f (by linarith only [h0]) h1 (Or.inl ⟨h0, ?_⟩)
  rw [hfe, abs_of_nonneg (by linarith only [h0] : 0 ≤ f)] at hv
  linarith only [hv, hM, hC.2]

end

/-- What the programs need of the correction `mlF a` of the square root `rkM a`. -/
def SqOK (mlF : Binary64 → Binary64) (ν : ℝ) : Prop :=
  ∀ a : Binary64, Fin64 a → 1 / 2 ≤ val a → val a < 1 →
    Fin64 (rkM a) ∧ Fin64 (mlF a) ∧
      |val (rkM a) + val (mlF a) - √(2 * (1 - val a))| ≤ √(2 * (1 - val a)) * ν + 1 / 2 ^ 190 ∧
      |val (mlF a)| ≤ √(2 * (1 - val a)) * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190

theorem sqOK_fma : SqOK rkMl (1 / 2 ^ 100) := by
  intro a fa h0 h1
  obtain ⟨g1, g2, -, g4, g5⟩ := rr_sqrt fa h0 h1
  exact ⟨g1, g2, by rw [mul_one_div]; exact g4, g5⟩

/-- The square root and its correction against `M = ±2z`. -/
private theorem sqrt_M {mlF : Binary64 → Binary64} {ν : ℝ} (hq : SqOK mlF ν) (hν : ν ≤ 1 / 2 ^ 20) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) {σ : ℝ}
    (hσ : |σ| = 1) {m ml : Binary64} (vm : val m = σ * val (rkM a)) (vl : val ml = σ * val (mlF a)) :
    |σ * (2 * √((1 - val a) / 2))| ≤ 1 ∧
      |val m + val ml - σ * (2 * √((1 - val a) / 2))| ≤
        |σ * (2 * √((1 - val a) / 2))| * ν + 1 / 2 ^ 190 ∧
      |val ml| ≤ |σ * (2 * √((1 - val a) / 2))| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 ∧
      1 / 2 ^ 60 ≤ |val m| := by
  obtain ⟨z0, z1, -, z2⟩ := arc_hi_z h0 h1
  obtain ⟨-, -, g4, g5⟩ := hq a fa h0 h1
  rw [z2] at g4 g5
  have e : |σ * (2 * √((1 - val a) / 2))| = 2 * √((1 - val a) / 2) := by
    rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith only [z0])]
  rw [e, vm, vl]
  refine ⟨by linarith only [z1], ?_, ?_, ?_⟩
  · rw [show σ * val (rkM a) + σ * val (mlF a) - σ * (2 * √((1 - val a) / 2)) =
      σ * (val (rkM a) + val (mlF a) - 2 * √((1 - val a) / 2)) by ring, abs_mul, hσ, one_mul]
    exact g4
  · rw [abs_mul, hσ, one_mul]; exact g5
  · rw [abs_mul, hσ, one_mul]
    obtain ⟨-, -, h54⟩ := sq_wB fa h0 h1
    have hzl : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) := Real.le_sqrt_of_sq_le (le_trans (by norm_num) h54)
    have k1 := (abs_le.1 g4).1
    have k2 := (abs_le.1 g5).2
    have k3 := mul_le_mul_of_nonneg_left hν (show 0 ≤ 2 * √((1 - val a) / 2) by linarith only [z0])
    refine le_trans ?_ (le_abs_self _)
    linarith only [k1, k2, k3, hzl]

/-- `m = ±a`, without a correction. -/
private theorem lo_M {ν : ℝ} (hν : 0 ≤ ν) (m : Binary64) :
    |val m + val (d64 wZero64) - val m| ≤ |val m| * ν + 1 / 2 ^ 190 ∧
      |val (d64 wZero64)| ≤ |val m| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 := by
  rw [sp64_zero64.2, add_zero, sub_self, abs_zero]
  constructor <;> positivity

theorem arc_third {z : ℝ} (h1 : z ≤ 1 / 2) : Real.arcsin z / Real.pi ≤ 1 / 6 := by
  have : Real.arcsin z ≤ Real.pi / 6 := by rw [← arc_asin_half]; exact Real.monotone_arcsin h1
  rw [div_le_iff₀ Real.pi_pos]; linarith only [this]

theorem arc_nonneg {z : ℝ} (h0 : 0 ≤ z) : 0 ≤ Real.arcsin z / Real.pi :=
  div_nonneg (Real.arcsin_nonneg.2 h0) Real.pi_pos.le

/-- **`asinpi`** around a kernel, on `2^-26 ≤ a < 1`. -/
theorem asinpiArcW_ok {mlF : Binary64 → Binary64} {ν : ℝ} (hq : SqOK mlF ν) (hν0 : 0 ≤ ν)
    (hν : ν ≤ 1 / 2 ^ 20) {ker : ArcKer} {δ0 δ1 ρ : ℝ} (hk : ArcKerOKv ν ker δ0 δ1 ρ) {p : ℤ}
    (hf : ArcFin δ0 δ1 ρ p) (hδ0 : 0 ≤ δ0) (hδ1 : 0 ≤ δ1) :
    QuickCoreOK asinpiR 0x3e50000000000000#64 0x01a0000000000000#64 (asinpiArcW mlF ker) p := by
  intro a w fa ta h0 h1 va
  have h0' : 0x3e50000000000000 ≤ w := h0
  have h1' : w < 0x3ff0000000000000 := h1
  have ha0 : 1 / 2 ^ 26 ≤ val a := by
    rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) h0'
  have ha1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) h1'
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := sq_half
  unfold asinpiArcW
  by_cases hlo : val a < 1 / 2
  · rw [(arc_lo_iff fa).2 hlo]
    simp only [↓reduceIte]
    have hm1 : |val a| ≤ 1 := by rw [abs_of_pos hap]; exact ha1.le
    obtain ⟨m1, m2⟩ := lo_M hν0 a
    have hl := arc_le_arc hap.le ha1.le
    refine arm_rel hk hf hδ0 hδ1 (near_lo fa hap hlo) fa fz fz hm1 m1 m2
      (by rw [abs_of_pos hap]; linarith only [ha0]) vz (f := asinpiR (val a)) ?_
      ?_ ?_ (by rw [abs_of_pos hap]; exact hl)
    · have := mul_arcS (c := 1) hap; rw [one_mul, one_mul] at this; exact this
    · change _ ≤ Real.arcsin (val a) / Real.pi; linarith only [hl, ha0]
    · exact (arc_third hlo.le).trans (by norm_num)
  · have h12 := not_lt.1 hlo
    have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
    rw [hf']
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨g1, g2, -, -⟩ := hq a fa h12 ha1
    obtain ⟨z0, z1, -, -⟩ := arc_hi_z h12 ha1
    obtain ⟨M1, M2, M3, M4⟩ := sqrt_M hq hν fa h12 ha1 (σ := -1) (by norm_num)
      (m := -rkM a) (ml := -mlF a) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    have t := arc_third z1
    have t0 := arc_nonneg z0.le
    have e : val (d64 wHalf64) + -1 * (2 * √((1 - val a) / 2)) * arcS √((1 - val a) / 2) =
        asinpiR (val a) := by
      rw [show -1 * (2 * √((1 - val a) / 2)) = -2 * √((1 - val a) / 2) by ring, mul_arcS z0]
      unfold asinpiR
      rw [show val (d64 wHalf64) = 1 / 2 from vh, sq_halve h12 ha1.le]
      field_simp
      ring
    have ef : asinpiR (val a) = 1 / 2 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold asinpiR; rw [sq_halve h12 ha1.le]; field_simp
    refine arm_abs hk hf (near_hi fa h12 ha1) (neg_fin g1) (neg_fin g2) fh M1 M2 M3 M4
      (by rw [show val (d64 wHalf64) = 1 / 2 from vh]; norm_num) e (by rw [ef]; linarith only [t])
      (by rw [ef]; linarith only [t0]) ?_
    rw [zero_mul, add_zero]
    exact mul_le_of_le_one_left hδ0 M1

/-- `asinpiArcW_ok` for the correction with FMA. -/
theorem asinpiArc_ok {ker : ArcKer} {δ0 δ1 ρ : ℝ} (hk : ArcKerOK ker δ0 δ1 ρ) {p : ℤ}
    (hf : ArcFin δ0 δ1 ρ p) (hδ0 : 0 ≤ δ0) (hδ1 : 0 ≤ δ1) :
    QuickCoreOK asinpiR 0x3e50000000000000#64 0x01a0000000000000#64 (asinpiArc ker) p :=
  asinpiArcW_ok sqOK_fma (by positivity) (by norm_num) hk hf hδ0 hδ1

/-- **`acospi`** around a kernel on `2^-55 ≤ |x| < 1`. -/
theorem quickAcospiW_spec {mlF : Binary64 → Binary64} {ν : ℝ} (hq : SqOK mlF ν) (hν0 : 0 ≤ ν)
    (hν : ν ≤ 1 / 2 ^ 20) {ker : ArcKer} {δ0 δ1 ρ : ℝ} (hk : ArcKerOKv ν ker δ0 δ1 ρ) {p : ℤ}
    (hf : ArcFin δ0 δ1 ρ p) (hδ0 : 0 ≤ δ0) (hδ1 : 0 ≤ δ1) (h10 : δ1 ≤ δ0) (hp0 : 0 ≤ p) :
    AcospiSpec64 (quickAcospiF (acospiArcW mlF ker) (acp64F true)) p := by
  have hr : AcospiSpec64 (acp64F true) p := acospiSpec64_mono hp0 acp64F_faithful
  have hin : ∀ x : Binary64, (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat ↔
      0x3c80000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := fun x => by
    rw [BitVec.toNat_sub, sp64_absW]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  swap
  · unfold quickAcospiF
    rw [ite_eq_right (fun hc => hx (sp64_dom (by have := (hin x).1 hc; unfold wOne64; omega)))]
    exact hr.2 x hx
  unfold quickAcospiF
  by_cases hc : (absW x - 0x3c80000000000000#64).toNat < (0x0370000000000000#64).toNat
  swap
  · rw [ite_eq_right hc]; exact hr.1 x hx hx1
  rw [ite_eq_left hc]
  obtain ⟨h0', h1'⟩ := (hin x).1 hc
  obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx (by omega)
  rw [← va] at hxa
  have ha0 : 1 / 2 ^ 55 ≤ val (d64 (absW x).toNat) := by
    rw [va, ← sp64_wa_ac]; exact sp64_le (by norm_num) h0'
  have ha1 : val (d64 (absW x).toNat) < 1 := by
    rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) h1'
  generalize d64 (absW x).toNat = a at *
  have hap : 0 < val a := lt_of_lt_of_le (by positivity) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fo, vo⟩ := wOne64_spec
  have hh : val (d64 wHalf64) = 1 / 2 := vh
  unfold acospiArcW
  by_cases hlo : val a < 1 / 2
  · rw [(arc_lo_iff fa).2 hlo]
    simp only [↓reduceIte]
    have em : |val (-x)| = val a := by rw [val_neg hx, abs_neg, hxa]
    obtain ⟨m1, m2⟩ := lo_M hν0 (-x)
    have t := arc_third hlo.le
    have t0 := arc_nonneg hap.le
    have hodd : val (-x) * arcS (val a) = -(Real.arcsin (val x) / Real.pi) := by
      rw [val_neg hx]
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hxa
        rw [hxa, show -val a = -1 * val a by ring, mul_arcS hap]; ring
      · rw [h] at hxa
        rw [show val x = -val a by linarith only [hxa], neg_neg, Real.arcsin_neg]
        have := mul_arcS (c := 1) hap
        rw [one_mul, one_mul] at this
        rw [this]; ring
    have e : val (d64 wHalf64) + val (-x) * arcS (val a) = acospiR (val x) := by
      rw [hodd, hh]; unfold acospiR
      rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp; ring
    have hb : |Real.arcsin (val x) / Real.pi| ≤ 1 / 6 := by
      rcases abs_cases (val x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hxa; rw [hxa, abs_of_nonneg t0]; exact t
      · rw [h] at hxa
        rw [show val x = -val a by linarith only [hxa], Real.arcsin_neg, neg_div, abs_neg,
          abs_of_nonneg t0]; exact t
    have hb' := abs_le.1 hb
    refine arm_abs hk hf (near_lo fa hap hlo) (neg_fin hx) fz fh (by rw [em]; exact ha1.le) m1 m2
      (by rw [em]; linarith only [ha0])
      (by rw [hh]; norm_num) e (by rw [← e, hodd, hh]; linarith only [hb'.2])
      (by rw [← e, hodd, hh]; linarith only [hb'.1]) ?_
    rw [em, one_mul]
    have := mul_le_mul hlo.le (show δ0 + δ1 ≤ 2 * δ0 by linarith only [h10])
      (by linarith only [hδ0, hδ1]) (by norm_num)
    linarith only [this]
  have h12 := not_lt.1 hlo
  have hf' : rkLo a = false := Bool.eq_false_iff.2 fun h => hlo ((arc_lo_iff fa).1 h)
  rw [hf']
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨g1, g2, -, -⟩ := hq a fa h12 ha1
  obtain ⟨z0, z1, zz, -⟩ := arc_hi_z h12 ha1
  have t := arc_third z1
  have t0 := arc_nonneg z0.le
  have hneg : decide (x < d64 wZero64) = true ↔ val x < 0 := by
    rw [decide_eq_true_iff, lt_iff hx fz, vz]
  by_cases hs : val x < 0
  · rw [hneg.2 hs]
    simp only [↓reduceIte]
    have hxv : val x = -val a := by rw [abs_of_neg hs] at hxa; linarith only [hxa]
    obtain ⟨M1, M2, M3, M4⟩ := sqrt_M hq hν fa h12 ha1 (σ := -1) (by norm_num)
      (m := -rkM a) (ml := -mlF a) (by rw [val_neg g1]; ring) (by rw [val_neg g2]; ring)
    have ef : acospiR (val x) = 1 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 ha1.le]
      field_simp; ring
    refine arm_abs hk hf (near_hi fa h12 ha1) (neg_fin g1) (neg_fin g2) fo M1 M2 M3 M4
      (by rw [vo]; norm_num) (f := acospiR (val x)) ?_ (by rw [ef]; linarith only [t])
      (by rw [ef]; linarith only [t0]) ?_
    · rw [show -1 * (2 * √((1 - val a) / 2)) = -2 * √((1 - val a) / 2) by ring, mul_arcS z0, vo, ef]
      ring
    · rw [zero_mul, add_zero]; exact mul_le_of_le_one_left hδ0 M1
  · rw [Bool.eq_false_iff.2 fun h => hs (hneg.1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hxv : val x = val a := by rw [abs_of_nonneg (not_lt.1 hs)] at hxa; exact hxa
    obtain ⟨M1, M2, M3, M4⟩ := sqrt_M hq hν fa h12 ha1 (σ := 1) (by norm_num)
      (m := rkM a) (ml := mlF a) (one_mul _).symm (one_mul _).symm
    have ef : acospiR (val x) = 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold acospiR
      rw [hxv, Real.arccos_eq_pi_div_two_sub_arcsin, sq_halve h12 ha1.le]
      field_simp; ring
    obtain ⟨-, -, h54⟩ := sq_wB fa h12 ha1
    have hzl : 1 / 2 ^ 27 ≤ √((1 - val a) / 2) :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) h54)
    have hl := arc_le_arc z0.le (by linarith only [z1])
    refine arm_rel hk hf hδ0 hδ1 (near_hi fa h12 ha1) g1 g2 fz M1 M2 M3 M4 vz (f := acospiR (val x)) ?_
      (by rw [ef]; linarith only [hl, hzl]) (by rw [ef]; linarith only [t]) ?_
    · rw [one_mul, mul_arcS z0, ef]
    · rw [one_mul, abs_of_pos (by linarith only [z0]), ef]; linarith only [hl]

/-- `quickAcospiW_spec` for the correction with FMA. -/
theorem quickAcospi_spec {ker : ArcKer} {δ0 δ1 ρ : ℝ} (hk : ArcKerOK ker δ0 δ1 ρ) {p : ℤ}
    (hf : ArcFin δ0 δ1 ρ p) (hδ0 : 0 ≤ δ0) (hδ1 : 0 ≤ δ1) (h10 : δ1 ≤ δ0) (hp0 : 0 ≤ p) :
    AcospiSpec64 (quickAcospiF (acospiArc ker) (acp64F true)) p :=
  quickAcospiW_spec sqOK_fma (by positivity) (by norm_num) hk hf hδ0 hδ1 h10 hp0

end Mathri.Atanpi
