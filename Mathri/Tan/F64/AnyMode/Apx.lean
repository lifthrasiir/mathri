/-
The cheap approximations of `sin X` and `cos X` of the first stage of `tan` (`Mathri.Tan.F64.CR.QuickReal`)
with every operation in the rounding mode `m`: `tqApxM m S C r` is within `5·10^-11·|ρ| + 2^-44·|S|` of
`S·cos ρ + C·sin ρ` (`tqApxM_spec`), as in round-to-nearest, with twice its unit.
-/
module

public import Mathri.Tan.F64.CR.QuickKernel
public import Mathri.Sin.F64.AnyMode.Real
public import Mathri.F64.Mode
public import Mathri.Sin.F64.AnyMode.Kernel
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Poly
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.Core

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **An approximation of a row**: `C·v1 + (S·z·q1 + S)` against `Sr·cos ρ + Cr·sin ρ`. -/
theorem tq_apxM {ρ X r z r3 q1 v1 g b A S C Sr Cr : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hr : |r - ρ| ≤ 3 / 2 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 190)
    (ez : |z - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 4503599627370496 * |r * z| + 1 / 2 ^ 200)
    (eq1 : |q1 - (z * qkC4 + -1 / 2)| ≤ 1 / 4503599627370496 * |z * qkC4 + -1 / 2| + 1 / 2 ^ 200)
    (ev : |v1 - (r3 * tqA3 + r)| ≤ 1 / 4503599627370496 * |r3 * tqA3 + r| + 1 / 2 ^ 200)
    (eg : |g - S * z| ≤ 1 / 4503599627370496 * |S * z| + 1 / 2 ^ 200)
    (eb : |b - (g * q1 + S)| ≤ 1 / 4503599627370496 * |g * q1 + S| + 1 / 2 ^ 200)
    (eA : |A - (C * v1 + b)| ≤ 1 / 4503599627370496 * |C * v1 + b| + 1 / 2 ^ 200)
    (hC : |C| ≤ 1) (hSr : |S - Sr| ≤ 1 / 2 ^ 51 * |Sr|) (hCr : |C - Cr| ≤ 1 / 2 ^ 51) :
    |A - (Sr * Real.cos ρ + Cr * Real.sin ρ)| ≤ 5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |Sr| + 1 / 2 ^ 180 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hS0 := abs_nonneg S
  have hSr0 := abs_nonneg Sr
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  obtain ⟨hz, hzb, hrb⟩ := qkM_z hX h1 hr ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have hzX : |z - X| ≤ 1 / 2 ^ 61 := by linarith only [hz, h1]
  have a3 : |(tqA3 : ℝ)| ≤ 1 / 5 := by unfold tqA3; push_cast; norm_num [abs_le]
  have c4 : |(qkC4 : ℝ)| ≤ 1 / 23 := by unfold qkC4; push_cast; norm_num [abs_le]
  have d4 : |(1 / 24 - (qkC4 : ℝ))| ≤ 1 / 2 ^ 38 := by unfold qkC4; push_cast; norm_num [abs_le]
  have hsin := tq_sin hX h1
  have hcos := cos_taylor6 ρ
  have hSb : |S| ≤ (1 + 1 / 2 ^ 51) * |Sr| := by have := abs_le_of_sub hSr; linarith only [this]
  generalize (tqA3 : ℝ) = A3 at *
  generalize (qkC4 : ℝ) = C4 at *
  -- the sine part
  have hrz : |r * z - ρ * X| ≤ 1 / 2 ^ 60 * |ρ| + 1 / 2 ^ 187 := by
    have k := err_mul hr hzX (le_refl |ρ|) hzb'
    linarith only [k, hρ0]
  have hrzb : |r * z| ≤ 1 / 6000 * |ρ| + 1 / 2 ^ 186 := by
    have k := pm hrb hzb'; linarith only [k, hρ0]
  have hr3 : |r3 - ρ * X| ≤ 1 / 2 ^ 59 * |ρ| + 1 / 2 ^ 186 := by
    rw [show r3 - ρ * X = (r3 - r * z) + (r * z - ρ * X) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [e3, hrzb, hrz, hρ0]
  have hr3b : |r3| ≤ 1 / 5900 * |ρ| + 1 / 2 ^ 185 := by
    have := abs_le_of_sub e3; linarith only [this, hrzb, hρ0]
  have m1 : |r3 * A3 + r| ≤ 2 * |ρ| + 1 / 2 ^ 184 := by
    have k := pm hr3b a3
    refine (abs_add_le _ _).trans ?_; linarith only [k, hrb, hρ0]
  have hv : |v1 - Real.sin ρ| ≤ 41 / 10 ^ 12 * |ρ| + 1 / 2 ^ 184 := by
    have k := pm hr3 a3
    rw [show v1 - Real.sin ρ = (v1 - (r3 * A3 + r)) + (r3 - ρ * X) * A3 + (r - ρ) -
      (Real.sin ρ - (ρ * X * A3 + ρ)) by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_three _ _ _) le_rfl).trans ?_)
    linarith only [ev, m1, k, hr, hsin, hρ0]
  have hsρ : |Real.sin ρ| ≤ |ρ| := Real.abs_sin_le_abs
  have hvb : |v1| ≤ 2 * |ρ| + 1 / 2 ^ 184 := by
    have := abs_le_of_sub hv; linarith only [this, hsρ, hρ0]
  -- the cosine part
  have k1 := pm hzb' c4
  have m2 : |z * C4 + -1 / 2| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [k1]
  have bq : |q1| ≤ 2 := by have := abs_le_of_sub eq1; linarith only [this, m2]
  have dq : |q1 - (X * C4 + -1 / 2)| ≤ 1 / 2 ^ 51 := by
    have k := pm hzX c4
    rw [show q1 - (X * C4 + -1 / 2) = (q1 - (z * C4 + -1 / 2)) + (z - X) * C4 by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [eq1, m2, k]
  have dzq : |z * q1 - X * (X * C4 + -1 / 2)| ≤ 1 / 2 ^ 59 := by
    have := err_mul hzX dq (hXa.trans h1) bq; linarith only [this]
  have hXX : X * X ≤ 1 / 6561 * (1 / 6561) := mul_le_mul h1 h1 h0 (by norm_num)
  have hX3 : X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) := mul_le_mul hXX h1 h0 (by norm_num)
  have hX4 : X * X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) * (1 / 6561) :=
    mul_le_mul hX3 h1 h0 (by norm_num)
  have hc : |z * q1 + 1 - Real.cos ρ| ≤ 1 / 2 ^ 46 := by
    have h8 : |ρ| ^ 8 = X * X * X * X := by
      rw [hX, show |ρ| ^ 8 = (|ρ| * |ρ|) ^ 4 by ring, abs_mul_abs_self]; ring
    rw [h8] at hcos
    have k2 : |X * X * (1 / 24 - C4)| ≤ 1 / 6561 * (1 / 6561) * (1 / 2 ^ 38) :=
      pm (by rw [abs_of_nonneg (mul_nonneg h0 h0)]; exact hXX) d4
    have k3 : |X * X * X / 720| ≤ 1 / 2 ^ 47 := by
      rw [abs_of_nonneg (by positivity)]; linarith only [hX3]
    rw [show z * q1 + 1 - Real.cos ρ = (z * q1 - X * (X * C4 + -1 / 2)) -
      (Real.cos ρ - (1 - ρ ^ 2 / 2 + ρ ^ 4 / 24 - ρ ^ 6 / 720)) - X * X * (1 / 24 - C4) +
        X * X * X / 720 by rw [hX]; ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
    linarith only [dzq, hcos, k2, k3, hX4]
  -- `S·z·q1 + S`
  have k4 : |S * z| ≤ 1 / 6560 * |S| := by
    have := pm (le_refl |S|) hzb'; linarith only [this]
  have hg : |g| ≤ 1 / 6000 * |S| + 1 / 2 ^ 199 := by
    have := abs_le_of_sub eg; linarith only [this, k4, hS0]
  have k5 := pm hg bq
  have m3 : |g * q1 + S| ≤ 2 * |S| + 1 / 2 ^ 198 :=
    (abs_add_le _ _).trans (by linarith only [k5, hS0])
  have hb : |b - S * Real.cos ρ| ≤ 1 / 2 ^ 45 * |S| + 1 / 2 ^ 190 := by
    have k6 := pm (le_refl |S|) hc
    have k7 := pm eg bq
    have k8 : |(g - S * z) * q1| ≤ 1 / 2 ^ 59 * |S| + 1 / 2 ^ 198 := by
      refine k7.trans ?_; linarith only [k4, hS0]
    rw [show b - S * Real.cos ρ = (b - (g * q1 + S)) + (g - S * z) * q1 +
      S * (z * q1 + 1 - Real.cos ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [eb, m3, k6, k8, hS0]
  have hbb : |b| ≤ 3 * |S| + 1 / 2 ^ 189 := by
    have := abs_le_of_sub eb; linarith only [this, m3, hS0]
  -- the sum
  have hCv : |C * v1| ≤ |v1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hC
  have m4 : |C * v1 + b| ≤ 2 * |ρ| + 3 * |S| + 1 / 2 ^ 183 :=
    (abs_add_le _ _).trans (by linarith only [hCv, hvb, hbb])
  have t1 : |C * (v1 - Real.sin ρ)| ≤ 41 / 10 ^ 12 * |ρ| + 1 / 2 ^ 184 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hv
  have t2 := pm hCr hsρ
  have t3 : |(S - Sr) * Real.cos ρ| ≤ 1 / 2 ^ 51 * |Sr| := by
    have := pm hSr (Real.abs_cos_le_one ρ); linarith only [this]
  rw [show A - (Sr * Real.cos ρ + Cr * Real.sin ρ) = (A - (C * v1 + b)) + C * (v1 - Real.sin ρ) +
    (C - Cr) * Real.sin ρ + (b - S * Real.cos ρ) + (S - Sr) * Real.cos ρ by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add4 _ _ _ _) le_rfl).trans ?_)
  linarith only [eA, m4, t1, t2, hb, t3, hSb, hρ0, hSr0]

/-- One row in few operations, in the mode `m`: `C·sin ρ + S·cos ρ` to about `2^-34`. -/
def tqApxM (m : Mode) (S C r : Binary64) : Binary64 :=
  let z := ExecFloat.Binary.mul r r m
  let r3 := ExecFloat.Binary.mul r z m
  let q1 := ExecFloat.Binary.fma z (ExecFloat.Binary.ofNatBits wqC4) (ExecFloat.Binary.ofNatBits wNH) m
  let v1 := ExecFloat.Binary.fma r3 (ExecFloat.Binary.ofNatBits wtA3) r m
  ExecFloat.Binary.fma C v1 (ExecFloat.Binary.fma (ExecFloat.Binary.mul S z m) q1 S m) m

private theorem tqA3_val :
    Fin64 (ExecFloat.Binary.ofNatBits wtA3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wtA3 : Binary64) = (tqA3 : ℝ) :=
  of_decodes (by decide +kernel)

theorem tqApxM_spec (m : Mode) {S C r : Binary64} {Sr Cr ρ : ℝ} (fS : Fin64 S) (fC : Fin64 C) (fr : Fin64 r)
    (hS : |val S| ≤ 1) (hC : |val C| ≤ 1) (hSr : |val S - Sr| ≤ 1 / 2 ^ 51 * |Sr|)
    (hCr : |val C - Cr| ≤ 1 / 2 ^ 51) (hρ1 : |ρ| ≤ 1 / 81)
    (hr : |val r - ρ| ≤ 3 / 2 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 190) :
    Fin64 (tqApxM m S C r) ∧ |val (tqApxM m S C r) - (Sr * Real.cos ρ + Cr * Real.sin ρ)| ≤
      5 / 10 ^ 11 * |ρ| + 1 / 2 ^ 44 * |Sr| + 1 / 2 ^ 180 := by
  obtain ⟨fA, vA⟩ := tqA3_val
  obtain ⟨⟨fC4, vC4⟩, -⟩ := qk_coeffs
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have h1 : ρ * ρ ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have br : |val r| ≤ 1 := by have := abs_le_of_sub hr; linarith only [this, hρ1]
  have bA : |val (ExecFloat.Binary.ofNatBits wtA3 : Binary64)| ≤ 1 := by
    rw [vA]; unfold tqA3; push_cast; norm_num [abs_le]
  have b4 : |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1 := by
    rw [vC4]; unfold qkC4; push_cast; norm_num [abs_le]
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  obtain ⟨fz, ez, bz⟩ := rm_mul m fr fr br br (by norm_num)
  obtain ⟨f3, e3, g3⟩ := rm_mul m fr fz br bz (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rm_fma m fz fC4 fNH bz b4 bN (by norm_num)
  obtain ⟨fv, ev, bv⟩ := rm_fma m f3 fA fr g3 bA br (by norm_num)
  obtain ⟨fg, eg, bg⟩ := rm_mul m fS fz hS bz (by norm_num)
  obtain ⟨fb, eb, bb⟩ := rm_fma m fg fq1 fS bg bq1 hS (by norm_num)
  obtain ⟨fR, eR, -⟩ := rm_fma m fC fv fb hC bv bb (by norm_num)
  rw [vC4, vNH] at eq1; rw [vA] at ev
  exact ⟨fR, tq_apxM rfl h1 hr (weakenM ez) (weakenM e3) (weakenM eq1) (weakenM ev)
    (weakenM eg) (weakenM eb) (weakenM eR) hC hSr hCr⟩

end Mathri.Tan
