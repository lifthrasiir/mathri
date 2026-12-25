/-
The kernels of the binary64 `asinpi` and `acospi` tiers with FMA (`Mathri.Atanpi.ArcFn`): what they
promise (`ArcKerOK ker δ₀ δ₁ ρ`) and the proofs from the error of their polynomial (`ArcFOK`,
`ArcGOK`). With `S(z) = arcsin(z)/(π·z)`, on `w ≈ z²` (exact for `ω = 0`), `m + ml ≈ M` and `C`, the
kernel is the rounding of a `v` within `|M|·(δ₀ + ω·δ₁) + ρ·|f|` of `f = C + M·S(z)`, and a term far
below an ulp.
-/
module

public import Mathri.Atanpi.F64.ArcFn
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.CR.RowKerF
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `arcsin(z)/(π·z)`. -/
noncomputable def arcS (z : ℝ) : ℝ := 1 / Real.pi * (Real.arcsin z / z)

/-- `w` is a binary64 value of `[0, 1/4]` next to `z²`, `0 < z ≤ 1/2`: exact for `ω = 0`. -/
structure ArcNear (w : Binary64) (z ω : ℝ) : Prop where
  fw : Fin64 w
  z0 : 0 < z
  z1 : z ≤ 1 / 2
  ω0 : 0 ≤ ω
  ω1 : ω ≤ 1
  hw : |val w - z * z| ≤ ω * (1 / 2 ^ 55 + 1 / 2 ^ 200)
  w0 : 0 ≤ val w
  w1 : val w ≤ 1 / 4

/-- `fe w` is within `d₀ + ω·d₁` of `S(z)`. -/
def ArcFOK (fe : Binary64 → Binary64) (d0 d1 : ℝ) : Prop :=
  ∀ (w : Binary64) (z ω : ℝ), ArcNear w z ω →
    Fin64 (fe w) ∧ |val (fe w)| ≤ 1 / 2 ∧ |val (fe w) - arcS z| ≤ d0 + ω * d1

/-- `RN(1/π) + ge w` is within `d₀ + ω·d₁` of `S(z)`. -/
def ArcGOK (ge : Binary64 → Binary64) (d0 d1 : ℝ) : Prop :=
  ∀ (w : Binary64) (z ω : ℝ), ArcNear w z ω →
    Fin64 (ge w) ∧ |val (ge w)| ≤ 1 / 64 ∧ |val (d64 wIPh) + val (ge w) - arcS z| ≤ d0 + ω * d1

/-- The promise of a kernel, for `m + ml` within `ν` of `M`, relative. -/
def ArcKerOKv (ν : ℝ) (ker : ArcKer) (δ0 δ1 ρ : ℝ) : Prop :=
  ∀ (w m ml C : Binary64) (z ω M : ℝ), ArcNear w z ω → Fin64 m → Fin64 ml → Fin64 C → |M| ≤ 1 →
    |val m + val ml - M| ≤ |M| * ν + 1 / 2 ^ 190 →
    |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190 → 1 / 2 ^ 60 ≤ |val m| →
    (val C = 0 ∨ (1 / 2 ≤ val C ∧ val C ≤ 1)) →
    Fin64 (ker w m ml C) ∧ ∃ v : ℝ, val (ker w m ml C) = Model.roundAt fmt v ∧
      |v - (val C + M * arcS z)| ≤ |M| * (δ0 + ω * δ1) + ρ * |val C + M * arcS z| +
        val C / 2 ^ 97 + 1 / 2 ^ 180

/-- The promise of a kernel, for the square root corrected with FMA (`Mathri.Atan.rkMl`). -/
abbrev ArcKerOK (ker : ArcKer) (δ0 δ1 ρ : ℝ) : Prop := ArcKerOKv (1 / 2 ^ 100) ker δ0 δ1 ρ

private theorem arc_weak {x M : ℝ} (h : x ≤ |M| / 2 ^ 100 + 1 / 2 ^ 190) : x ≤ |M| / 2 ^ 73 + 1 / 2 ^ 190 := by
  linarith only [h, abs_nonneg M]

/-- The size of `m`, against `M`. -/
theorem arc_m {m ml M : ℝ} (h1 : |m + ml - M| ≤ |M| / 2 ^ 73 + 1 / 2 ^ 190)
    (h2 : |ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) :
    |m| ≤ |M| * (10001 / 10000) + 1 / 2 ^ 188 := by
  have k := abs_sub (m + ml - M) ml
  rw [show m + ml - M - ml = m - M by ring] at k
  have := abs_le_of_sub k
  linarith only [this, h1, h2, abs_nonneg M]

theorem arc_C_le {C : ℝ} (h : C = 0 ∨ (1 / 2 ≤ C ∧ C ≤ 1)) : 0 ≤ C ∧ C ≤ 1 := by
  rcases h with h | h <;> constructor <;> linarith only [h]

private theorem abs_C {C : ℝ} (h0 : 0 ≤ C) (h1 : C ≤ 1) : |C| ≤ 1 := by rwa [abs_of_nonneg h0]

/-- **One FMA**: `fma(m, F, C)`. -/
theorem akF_ok {fe : Binary64 → Binary64} {d0 d1 : ℝ} (hF : ArcFOK fe d0 d1) (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1) (hd : d0 + d1 ≤ 1 / 2 ^ 10) :
    ArcKerOK (akF fe) (1001 / 1000 * d0 + 51 / 100 / 2 ^ 53) (1001 / 1000 * d1) 0 := by
  intro w m ml C z ω M hw fm fml fC hM1 hm hml _ hC
  rw [mul_one_div] at hm
  obtain ⟨fF, bF, hE⟩ := hF w z ω hw
  have hma := arc_m (arc_weak hm) hml
  obtain ⟨hC0, hC1⟩ := arc_C_le hC
  have hω := mul_le_mul_of_nonneg_right hw.ω1 hd1
  have hω0 := mul_nonneg hw.ω0 hd1
  have bS : |arcS z| ≤ 502 / 1000 := by
    have := abs_le_of_sub (abs_sub_comm (val (fe w)) (arcS z) ▸ hE)
    linarith only [this, bF, hω, hd]
  have b1 : |val m| ≤ 2 := by linarith only [hma, hM1]
  obtain ⟨fy, -, -⟩ := rn_fma fm fF fC b1 bF (abs_C hC0 hC1) (by norm_num)
  refine ⟨fy, val m * val (fe w) + val C, fma_val fy, ?_⟩
  have e : val m * val (fe w) + val C - (val C + M * arcS z) = val m * (val (fe w) - arcS z) +
    (val m + val ml - M) * arcS z - val ml * arcS z := by ring
  rw [e]
  have k1 := pm hma hE
  have k2 := pm hm bS
  have k3 := pm hml bS
  have k4 := abs_sub (val m * (val (fe w) - arcS z) + (val m + val ml - M) * arcS z) (val ml * arcS z)
  have k5 := abs_add_le (val m * (val (fe w) - arcS z)) ((val m + val ml - M) * arcS z)
  have hM0 := abs_nonneg M
  have hX : 0 ≤ |M| * (d0 + ω * d1) := mul_nonneg hM0 (by linarith only [hd0, hω0])
  have hC' : 0 ≤ val C / 2 ^ 97 := by positivity
  have k6 : (|M| * (10001 / 10000) + 1 / 2 ^ 188) * (d0 + ω * d1) =
    10001 / 10000 * (|M| * (d0 + ω * d1)) + 1 / 2 ^ 188 * (d0 + ω * d1) := by ring
  have k7 : |M| * (1001 / 1000 * d0 + 51 / 100 / 2 ^ 53 + ω * (1001 / 1000 * d1)) =
    1001 / 1000 * (|M| * (d0 + ω * d1)) + 51 / 100 / 2 ^ 53 * |M| := by ring
  rw [k7]
  linarith only [k1, k2, k3, k4, k5, k6, hX, hω, hd, hM0, hC']

/-- `RN(1/π) ≤ 0.3184`. -/
private theorem K_abs : Fin64 (d64 wIPh) ∧ |val (d64 wIPh)| ≤ 3184 / 10000 := by
  obtain ⟨fK, vK⟩ := ipH_word
  refine ⟨fK, ?_⟩
  rw [vK, abs_of_pos (by norm_num)]; norm_num

/-- **Two FMAs**: `fma(m, g, fma(m, K, C))`. -/
theorem akH_ok {ge : Binary64 → Binary64} {d0 d1 : ℝ} (hG : ArcGOK ge d0 d1) (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1) (hd : d0 + d1 ≤ 1 / 2 ^ 20) :
    ArcKerOK (akH ge) (1001 / 1000 * d0 + 353 / 1000 / 2 ^ 53) (1001 / 1000 * d1)
      (1 / 2 ^ 53) := by
  intro w m ml C z ω M hw fm fml fC hM1 hm hml _ hC
  rw [mul_one_div] at hm
  obtain ⟨fg, bg, hE⟩ := hG w z ω hw
  obtain ⟨fK, bK⟩ := K_abs
  have hma := arc_m (arc_weak hm) hml
  obtain ⟨hC0, hC1⟩ := arc_C_le hC
  have hω := mul_le_mul_of_nonneg_right hw.ω1 hd1
  have hω0 := mul_nonneg hw.ω0 hd1
  have hKg := abs_add_le (val (d64 wIPh)) (val (ge w))
  have bS : |arcS z| ≤ 33405 / 100000 := by
    have := abs_le_of_sub (abs_sub_comm (val (d64 wIPh) + val (ge w)) (arcS z) ▸ hE)
    linarith only [this, hKg, bK, bg, hω, hd]
  have b1 : |val m| ≤ 2 := by linarith only [hma, hM1]
  have bC := abs_C hC0 hC1
  obtain ⟨ft, et, bt⟩ := rn_fma fm fK fC b1 bK bC (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_fma fm fg ft b1 bg bt (by norm_num)
  refine ⟨fy, _, fma_val fy, ?_⟩
  change |val m * val (ge w) + val (ExecFloat.Binary.fma m (d64 wIPh) C) - _| ≤ _
  replace et := weaken_η et
  generalize val (ExecFloat.Binary.fma m (d64 wIPh) C) = t at *
  generalize val (d64 wIPh) = K at *
  generalize val (ge w) = g at *
  have e0 : val m * K + val C - (val C + M * arcS z) = val m * (K + g - arcS z) +
    (val m + val ml - M) * arcS z - val ml * arcS z - val m * g := by ring
  have e : val m * g + t - (val C + M * arcS z) = (t - (val m * K + val C)) +
    (val m * (K + g - arcS z) + (val m + val ml - M) * arcS z - val ml * arcS z) := by ring
  have k1 := pm hma hE
  have k2 := pm hm bS
  have k3 := pm hml bS
  have k0 := pm hma bg
  have k4 := abs_sub (val m * (K + g - arcS z) + (val m + val ml - M) * arcS z) (val ml * arcS z)
  have k5 := abs_add_le (val m * (K + g - arcS z)) ((val m + val ml - M) * arcS z)
  have k8 := abs_sub (val m * (K + g - arcS z) + (val m + val ml - M) * arcS z - val ml * arcS z)
    (val m * g)
  rw [← e0] at k8
  have k9 := abs_le_of_sub k8
  have k10 := abs_add_le (t - (val m * K + val C))
    (val m * (K + g - arcS z) + (val m + val ml - M) * arcS z - val ml * arcS z)
  rw [e]
  have hM0 := abs_nonneg M
  have hX : 0 ≤ |M| * (d0 + ω * d1) := mul_nonneg hM0 (by linarith only [hd0, hω0])
  have hX1 : |M| * (d0 + ω * d1) ≤ |M| * (1 / 2 ^ 20) :=
    mul_le_mul_of_nonneg_left (by linarith only [hω, hd]) hM0
  have hC' : 0 ≤ val C / 2 ^ 97 := by positivity
  have k6 : (|M| * (10001 / 10000) + 1 / 2 ^ 188) * (d0 + ω * d1) =
    10001 / 10000 * (|M| * (d0 + ω * d1)) + 1 / 2 ^ 188 * (d0 + ω * d1) := by ring
  have k7 : |M| * (1001 / 1000 * d0 + 353 / 1000 / 2 ^ 53 + ω * (1001 / 1000 * d1)) =
    1001 / 1000 * (|M| * (d0 + ω * d1)) + 353 / 1000 / 2 ^ 53 * |M| := by ring
  rw [k7]
  linarith only [k0, k1, k2, k3, k4, k5, k6, k9, k10, et, hX, hX1, hω, hd, hM0, hC']

/-- **The exact head product**: the kernel of `_p0`. -/
theorem akG_ok {ge : Binary64 → Binary64} {d0 d1 : ℝ} (hG : ArcGOK ge d0 d1) (hd0 : 0 ≤ d0)
    (hd1 : 0 ≤ d1) (hd : d0 + d1 ≤ 1 / 2 ^ 20) :
    ArcKerOK (akG ge) (1001 / 1000 * d0 + 2003 / 1000 / 2 ^ 59) (1001 / 1000 * d1) 0 := by
  intro w m ml C z ω M hw fm fml fC hM1 hm hml _ hC
  rw [mul_one_div] at hm
  obtain ⟨fg, bg, hE⟩ := hG w z ω hw
  obtain ⟨fK, bK⟩ := K_abs
  have hma := arc_m (arc_weak hm) hml
  obtain ⟨hC0, hC1⟩ := arc_C_le hC
  have hω := mul_le_mul_of_nonneg_right hw.ω1 hd1
  have hω0 := mul_nonneg hw.ω0 hd1
  have hM0 := abs_nonneg M
  have hKg := abs_add_le (val (d64 wIPh)) (val (ge w))
  have bS : |arcS z| ≤ 33405 / 100000 := by
    have := abs_le_of_sub (abs_sub_comm (val (d64 wIPh) + val (ge w)) (arcS z) ▸ hE)
    linarith only [this, hKg, bK, bg, hω, hd]
  have b1 : |val m| ≤ 2 := by linarith only [hma, hM1]
  have b1' : |val m| ≤ 10002 / 10000 := by linarith only [hma, hM1]
  -- `p`, `pl`
  obtain ⟨fp, ep, bp⟩ := rn_mul fm fK b1 bK (by norm_num)
  have bnp : |val (-(m * d64 wIPh))| ≤ 4 := by
    rw [val_neg fp, abs_neg]; exact bp.trans (by norm_num)
  obtain ⟨fpl, epl, bpl⟩ := rn_fma fm fK (neg_fin fp) b1 bK bnp (by norm_num)
  rw [val_neg fp, ← sub_eq_add_neg] at epl
  replace ep := weaken_η ep; replace epl := weaken_η epl
  have q1 := pm hma bK
  have q1' := pm b1' bK
  have hp1 := abs_le_of_sub ep
  have hp2 : |val (m * d64 wIPh)| ≤ 1 / 2 := by linarith only [hp1, q1', ep]
  -- Fast2Sum
  obtain ⟨fs, fe, vse, be, be0⟩ := rk_f2s fC fp (by linarith only [hC1])
    (by linarith only [hp2]) (hC.imp id fun h => ⟨by linarith only [h.1], by linarith only [h.1, hp2]⟩)
  have be' : |val ((C - (C + m * d64 wIPh)) + m * d64 wIPh)| ≤ val C * (1 / 2 ^ 49) := by
    rcases hC with h | h
    · rw [be0 h, h]; norm_num
    · linarith only [be, h.1]
  -- the low sums
  obtain ⟨f1, e1, bb1⟩ := rn_add fpl fe bpl be (by norm_num)
  have bml : |val ml| ≤ 1 := by linarith only [hml, hM1]
  obtain ⟨f2, e2, bb2⟩ := rn_fma fml fK f1 bml bK bb1 (by norm_num)
  obtain ⟨f3, e3, bb3⟩ := rn_fma fm fg f2 b1 bg bb2 (by norm_num)
  replace e1 := weaken_η e1; replace e2 := weaken_η e2; replace e3 := weaken_η e3
  have bs : |val (C + m * d64 wIPh)| ≤ 4 := by
    have h1 := abs_add_le (val C) (val (m * d64 wIPh))
    have h2 := abs_sub (val C + val (m * d64 wIPh)) (val ((C - (C + m * d64 wIPh)) + m * d64 wIPh))
    rw [← vse, add_sub_cancel_right, vse] at h2
    rw [abs_of_nonneg hC0] at h1
    linarith only [h1, h2, hC1, hp2, be]
  have fy : Fin64 (akG ge w m ml C) := (rn_add fs f3 bs bb3 (by norm_num)).1
  refine ⟨fy, _, add_val fy, ?_⟩
  change |val (C + m * d64 wIPh) + val (ExecFloat.Binary.fma m (ge w) (ExecFloat.Binary.fma ml (d64 wIPh)
    (ExecFloat.Binary.fma m (d64 wIPh) (-(m * d64 wIPh)) + ((C - (C + m * d64 wIPh)) + m * d64 wIPh)))) -
      _| ≤ _
  generalize val (ExecFloat.Binary.fma m (ge w) (ExecFloat.Binary.fma ml (d64 wIPh)
    (ExecFloat.Binary.fma m (d64 wIPh) (-(m * d64 wIPh)) + ((C - (C + m * d64 wIPh)) + m * d64 wIPh)))) =
      r3 at *
  generalize val (ExecFloat.Binary.fma ml (d64 wIPh)
    (ExecFloat.Binary.fma m (d64 wIPh) (-(m * d64 wIPh)) + ((C - (C + m * d64 wIPh)) + m * d64 wIPh))) =
      r2 at *
  generalize val (ExecFloat.Binary.fma m (d64 wIPh) (-(m * d64 wIPh)) +
    ((C - (C + m * d64 wIPh)) + m * d64 wIPh)) = r1 at *
  generalize val (ExecFloat.Binary.fma m (d64 wIPh) (-(m * d64 wIPh))) = pl at *
  generalize val ((C - (C + m * d64 wIPh)) + m * d64 wIPh) = e at *
  generalize val (C + m * d64 wIPh) = s at *
  generalize val (m * d64 wIPh) = p at *
  generalize val (d64 wIPh) = K at *
  generalize val (ge w) = g at *
  -- sizes
  have hpp : |val m * K - p| ≤ |M| * (1 / 2 ^ 54) + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]; linarith only [ep, q1, hM0]
  have c1 : |pl| ≤ |M| * (1 / 2 ^ 53) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub epl; linarith only [this, hpp, hM0]
  have c2 := abs_add_le pl e
  have c3 : |r1| ≤ |M| * (1 / 2 ^ 52) + val C * (1 / 2 ^ 48) + 1 / 2 ^ 197 := by
    have := abs_le_of_sub e1; linarith only [this, c1, c2, be', hM0, hC0]
  have q2 := pm hml bK
  have c4 := abs_add_le (val ml * K) r1
  have c5 : |r2| ≤ |M| * (1 / 2 ^ 51) + val C * (1 / 2 ^ 47) + 1 / 2 ^ 188 := by
    have := abs_le_of_sub e2; linarith only [this, c3, c4, q2, hM0, hC0]
  have q3 := pm hma bg
  have c6 := abs_add_le (val m * g) r2
  have k1 := pm hma hE
  have k2 := pm hm bS
  have k3 := pm hml bg
  have k4 := pm hml hE
  have e' : s + r3 - (val C + M * arcS z) = ((r3 - (val m * g + r2)) + (r2 - (val ml * K + r1)) +
    (r1 - (pl + e)) + (pl - (val m * K - p))) + (val m * (K + g - arcS z) +
    (val m + val ml - M) * arcS z + val ml * (K + g - arcS z) - val ml * g) := by
    linear_combination vse
  rw [e']
  have t1 := abs_add4 (r3 - (val m * g + r2)) (r2 - (val ml * K + r1)) (r1 - (pl + e))
    (pl - (val m * K - p))
  have t2 := abs_sub (val m * (K + g - arcS z) + (val m + val ml - M) * arcS z +
    val ml * (K + g - arcS z)) (val ml * g)
  have t3 := abs_add_three (val m * (K + g - arcS z)) ((val m + val ml - M) * arcS z)
    (val ml * (K + g - arcS z))
  refine (abs_add_le _ _).trans ?_
  have hX : 0 ≤ |M| * (d0 + ω * d1) := mul_nonneg hM0 (by linarith only [hd0, hω0])
  have k6 : (|M| * (10001 / 10000) + 1 / 2 ^ 188) * (d0 + ω * d1) =
    10001 / 10000 * (|M| * (d0 + ω * d1)) + 1 / 2 ^ 188 * (d0 + ω * d1) := by ring
  have k6' : (|M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190) * (d0 + ω * d1) =
    1001 / 1000 / 2 ^ 53 * (|M| * (d0 + ω * d1)) + 1 / 2 ^ 190 * (d0 + ω * d1) := by ring
  have k7 : |M| * (1001 / 1000 * d0 + 2003 / 1000 / 2 ^ 59 + ω * (1001 / 1000 * d1)) =
    1001 / 1000 * (|M| * (d0 + ω * d1)) + 2003 / 1000 / 2 ^ 59 * |M| := by ring
  rw [k7]
  linarith only [t1, t2, t3, k1, k2, k3, k4, k6, k6', e1, e2, e3, epl, hpp, c1, c2, c3, c4, c5, c6, q2,
    q3, be', hX, hω, hd, hM0, hC0]

end Mathri.Atanpi
