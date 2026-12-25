/-
The tiers of `asinpif` and `acospif` in binary32 arithmetic (`Mathri.Atanpi.Arc32`) are within `2^3` ulp
(`asinK_ok`, `asinK_tiny`, `acosK_ok`, `acosK_tiny`). In units of `2^-24`, for `f = C ± M·S(z)`, `S(z) = arcsin(z)/(π·z)`, `z ≤ 1/2`:

* the polynomial: `0.61` from `S` (`Mathri.Atanpi.F32.ArcData`), `0.7` of rounding (`g4_err`);
* `m = ±M` within `M`, so `1.7·M` altogether before the last rounding (`arc_core`);
* the last rounding, `f`; and an ulp of `f` is at least `f`, `2^-2` where `f ≥ 1/6`.
  Either `M ≤ 3.142·f`, or `M ≤ 1` and `f ≥ 1/6`: within `8` ulp (`arc_fin`).
-/
module

public import Mathri.Atanpi.F32.ArcFn
public import Mathri.Atanpi.F32.ArcData
public import Mathri.Atanpi.Spec
import Mathri.Atan.F32.CR.Row.Spec
import Mathri.Atan.F32.Pn.Err
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atanpi.F64.ArcSpec
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Ops
import Mathri.Real.ArcsinTaylor
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Atanpi.Arc32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atanpi.F32.ArcData
open Mathri.Sinh (hb)
open Mathri.Atan (zev)

set_option exponentiation.threshold 2000

/-! ## Operations -/

theorem uu : (u : ℝ) = 1 / 2 ^ 24 := by norm_num
theorem ηη : (η : ℝ) ≤ 1 / 2 ^ 100 := by norm_num

theorem big {x : ℝ} (h : |x| ≤ 100) : |x| ≤ 2 ^ (127 : ℤ) := h.trans (by norm_num)

theorem pm {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem tri {x y e B : ℝ} (h : |x - y| ≤ e) (hy : |y| ≤ B) : |x| ≤ B + e := by
  have := abs_sub_abs_le_abs_sub x y; linarith only [this, h, hy]

/-- A rounded `a·b + c` near `X`. -/
theorem st_fma {a b c : Binary32} (fa : Fin32 a) (fb : Fin32 b) (fc : Fin32 c) {X e B : ℝ}
    (h : |val a * val b + val c - X| ≤ e) (hB : |X| ≤ B) (hs : B + e ≤ 100) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - X| ≤ e + (B + e) / 2 ^ 24 + 1 / 2 ^ 100 := by
  have h1 := tri h hB
  have f := fma_fin fa fb fc (big (h1.trans hs))
  refine ⟨f, ?_⟩
  have h2 := fma_err f
  rw [uu] at h2
  have h3 := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) X
  linarith only [h1, h2, h3, h, ηη]

/-- A rounded product. -/
theorem st_mul {a b : Binary32} (fa : Fin32 a) (fb : Fin32 b) {B : ℝ}
    (hB : |val a * val b| ≤ B) (hs : B ≤ 100) :
    Fin32 (a * b) ∧ |val (a * b) - val a * val b| ≤ |val a * val b| / 2 ^ 24 + 1 / 2 ^ 100 := by
  have f := mul_fin fa fb (big (hB.trans hs))
  refine ⟨f, ?_⟩
  have h2 := mul_err f
  rw [uu] at h2
  linarith only [h2, ηη]

/-! ## The polynomial -/

/-- `G`. -/
noncomputable def G (v : ℝ) : ℝ := q0 + v * (q1 + v * (q2 + v * (q3 + v * q4)))

/-- The program of `G`. -/
theorem g4_err {w : Binary32} (fw : Fin32 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4 + 1 / 2 ^ 20) :
    Fin32 (g4 w0 w1 w2 w3 w4 w) ∧ |val (g4 w0 w1 w2 w3 w4 w) - G (val w)| ≤ 7 / 10 / 2 ^ 24 := by
  obtain ⟨f0, v0⟩ := val0
  obtain ⟨f1, v1⟩ := val1
  obtain ⟨f2, v2⟩ := val2
  obtain ⟨f3, v3⟩ := val3
  obtain ⟨f4, v4⟩ := val4
  have b0 : |(q0 : ℝ)| ≤ 3184 / 10000 := by norm_num [q0, abs_le]
  have b1 : |(q1 : ℝ)| ≤ 531 / 10000 := by norm_num [q1, abs_le]
  have b2 : |(q2 : ℝ)| ≤ 241 / 10000 := by norm_num [q2, abs_le]
  have b3 : |(q3 : ℝ)| ≤ 127 / 10000 := by norm_num [q3, abs_le]
  have b4 : |(q4 : ℝ)| ≤ 162 / 10000 := by norm_num [q4, abs_le]
  unfold G
  dsimp only [g4, c32]
  generalize (ExecFloat.Binary.ofNatBits w0 : Binary32) = c0 at *
  generalize (ExecFloat.Binary.ofNatBits w1 : Binary32) = c1 at *
  generalize (ExecFloat.Binary.ofNatBits w2 : Binary32) = c2 at *
  generalize (ExecFloat.Binary.ofNatBits w3 : Binary32) = c3 at *
  generalize (ExecFloat.Binary.ofNatBits w4 : Binary32) = c4 at *
  generalize (q0 : ℝ) = p0 at *
  generalize (q1 : ℝ) = p1 at *
  generalize (q2 : ℝ) = p2 at *
  generalize (q3 : ℝ) = p3 at *
  generalize (q4 : ℝ) = p4 at *
  have hv : |val w| ≤ 251 / 1000 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have hvv : |val w * val w| ≤ 64 / 1000 := (pm hv hv).trans (by norm_num)
  obtain ⟨fs, es⟩ := st_mul fw fw hvv (by norm_num)
  replace es : |val (w * w) - val w * val w| ≤ 65 / 1000 / 2 ^ 24 := by linarith only [es, hvv]
  have bs := tri es hvv
  have bX1 : |val w * p1 + p0| ≤ 332 / 1000 := by
    have := abs_add_le (val w * p1) p0
    linarith only [this, pm hv b1, b0]
  have bX2 : |val w * p3 + p2| ≤ 274 / 10000 := by
    have := abs_add_le (val w * p3) p2
    linarith only [this, pm hv b3, b2]
  obtain ⟨fA, eA⟩ := st_fma fw f1 f0 (X := val w * p1 + p0) (e := 0)
    (by rw [v1, v0, sub_self, abs_zero]) bX1 (by norm_num)
  obtain ⟨fB, eB⟩ := st_fma fw f3 f2 (X := val w * p3 + p2) (e := 0)
    (by rw [v3, v2, sub_self, abs_zero]) bX2 (by norm_num)
  generalize ExecFloat.Binary.fma w c1 c0 = A at *
  generalize ExecFloat.Binary.fma w c3 c2 = P2 at *
  generalize eX1 : val w * p1 + p0 = X1 at *
  have bX3 : |val w * val w * p4 + (val w * p3 + p2)| ≤ 285 / 10000 := by
    have := abs_add_le (val w * val w * p4) (val w * p3 + p2)
    linarith only [this, pm hvv b4, bX2]
  obtain ⟨fQ, eQ⟩ := st_fma fs f4 fB (X := val w * val w * p4 + (val w * p3 + p2)) (e := 29 / 1000 / 2 ^ 24) (by
    rw [v4, show val (w * w) * p4 + val P2 - (val w * val w * p4 + (val w * p3 + p2)) =
      (val (w * w) - val w * val w) * p4 + (val P2 - (val w * p3 + p2)) by ring]
    have := abs_add_le ((val (w * w) - val w * val w) * p4) (val P2 - (val w * p3 + p2))
    linarith only [this, pm es b4, eB]) bX3 (by norm_num)
  replace eQ : |val (ExecFloat.Binary.fma (w * w) c4 P2) - (val w * val w * p4 + (val w * p3 + p2))| ≤
    58 / 1000 / 2 ^ 24 := by linarith only [eQ]
  generalize ExecFloat.Binary.fma (w * w) c4 P2 = Q at *
  generalize eX : val w * val w * p4 + (val w * p3 + p2) = X3 at *
  obtain ⟨fR, eR⟩ := st_fma fs fQ fA (X := val w * val w * X3 + X1) (e := 338 / 1000 / 2 ^ 24)
    (B := 334 / 1000) (by
    rw [show val (w * w) * val Q + val A - (val w * val w * X3 + X1) =
      val (w * w) * (val Q - X3) + (val (w * w) - val w * val w) * X3 + (val A - X1) by ring]
    have := abs_add_le (val (w * w) * (val Q - X3) + (val (w * w) - val w * val w) * X3) (val A - X1)
    have t := abs_add_le (val (w * w) * (val Q - X3)) ((val (w * w) - val w * val w) * X3)
    linarith only [this, t, pm bs eQ, pm es bX3, eA]) (by
    have := abs_add_le (val w * val w * X3) X1
    linarith only [this, pm hvv bX3, bX1]) (by norm_num)
  refine ⟨fR, ?_⟩
  rw [show p0 + val w * (p1 + val w * (p2 + val w * (p3 + val w * p4))) =
    val w * val w * (val w * val w * p4 + (val w * p3 + p2)) + (val w * p1 + p0) by ring, eX, eX1]
  linarith only [eR]

/-- `G` is `7/100`-Lipschitz, and small. -/
private theorem G_lip {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 251 / 1000) (hy0 : 0 ≤ y) (hy1 : y ≤ 251 / 1000) :
    |G x - G y| ≤ 7 / 100 * |x - y| := by
  have e : G x - G y = (x - y) * (q1 + q2 * (x + y) + q3 * (x * x + x * y + y * y) +
      q4 * ((x + y) * (x * x + y * y))) := by unfold G; ring
  have hxx := mul_le_mul hx1 hx1 hx0 (by norm_num)
  have hyy := mul_le_mul hy1 hy1 hy0 (by norm_num)
  have hxy := mul_le_mul hx1 hy1 hy0 (by norm_num)
  have h3 := mul_le_mul (add_le_add hx1 hy1) (add_le_add hxx hyy) (by positivity) (by norm_num)
  have p1 := mul_nonneg hx0 hx0
  have p2 := mul_nonneg hy0 hy0
  have p3 := mul_nonneg hx0 hy0
  have p4 := mul_nonneg (add_nonneg hx0 hy0) (add_nonneg p1 p2)
  rw [e, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by simp only [q1, q2, q3, q4]; push_cast; positivity)]
  simp only [q1, q2, q3, q4]; push_cast
  norm_num at hxx hyy hxy h3 ⊢
  linarith only [hx1, hy1, hxx, hyy, hxy, h3]

private theorem G_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) : |G x| ≤ 336 / 1000 := by
  have h := G_lip hx0 (by linarith only [hx1]) le_rfl (by norm_num : (0 : ℝ) ≤ 251 / 1000)
  have h0 : |G 0| ≤ 3184 / 10000 := by unfold G; norm_num [q0, abs_le]
  rw [sub_zero, abs_of_nonneg hx0] at h
  have := abs_sub_abs_le_abs_sub (G x) (G 0)
  linarith only [this, h, h0, hx1]

/-- `G` and the verified polynomial. -/
private theorem G_dist {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) :
    |G v - piQ * (1 + v * hb Atan.F64.P0.SqData.sqP v)| ≤ E := by
  refine Atan.Pn.abs_le_of_zboxes (f := fun v => G v - piQ * (1 + v * hb Atan.F64.P0.SqData.sqP v))
    (s := 2 ^ 200) (by positivity) (by norm_num) dA_ok dB_ok ?_ ?_ h0 (h1.trans (by norm_num))
  · intro v
    simp only [dA, zev, G, hb, Atan.F64.P0.SqData.sqP, Atan.F64.P0.SqData.sqT, E, q0, q1, q2, q3, q4, piQ]
    push_cast; ring
  · intro v
    simp only [dB, zev, G, hb, Atan.F64.P0.SqData.sqP, Atan.F64.P0.SqData.sqT, E, q0, q1, q2, q3, q4, piQ]
    push_cast; ring

private theorem le_asin {z : ℝ} (h1 : z ≤ 1 / 2) : Real.arcsin z ≤ 1 := by
  have h := Real.arcsin_le_arcsin h1
  rw [arc_asin_half] at h
  linarith only [h, Real.pi_le_four]

/-- **`z·G(z²)` is near `arcsin(z)/π`.** -/
private theorem G_arc {z : ℝ} (h0 : 1 / 2 ^ 30 ≤ z) (h1 : z ≤ 1 / 2) :
    |z * G (z * z) - Real.arcsin z / Real.pi| ≤ z * (61 / 100 / 2 ^ 24) := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) h0
  have hzz : z * z ≤ 1 / 4 := (mul_le_mul h1 h1 z0.le (by norm_num)).trans (by norm_num)
  have d := G_dist (mul_self_nonneg z) hzz
  have a := Atan.sq_approx (z := z) (by rw [abs_of_pos z0]; exact h1)
  rw [abs_of_pos z0, show z + z ^ 3 * hb Atan.F64.P0.SqData.sqP (z ^ 2) =
    z * (1 + z * z * hb Atan.F64.P0.SqData.sqP (z * z)) by rw [pow_two]; ring] at a
  generalize 1 + z * z * hb Atan.F64.P0.SqData.sqP (z * z) = R at *
  generalize G (z * z) = g at *
  have hE : (E : ℝ) ≤ 603 / 1000 / 2 ^ 24 := by norm_num [E]
  have hA := le_asin h1
  have hA0 := Real.arcsin_nonneg.2 z0.le
  obtain ⟨-, i0, i1⟩ := ip_close
  have hq := piQ_near
  have hAa : |Real.arcsin z| ≤ 1 := by rw [abs_of_nonneg hA0]; exact hA
  have hi : |(1 : ℝ) / Real.pi| ≤ 319 / 1000 := by rw [abs_of_nonneg (by linarith only [i0])]; exact i1
  have hR : |z * R| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (z * R) (Real.arcsin z)
    rw [abs_sub_comm] at a
    linarith only [this, a, hAa, h1]
  have e : z * g - Real.arcsin z / Real.pi =
      z * (g - piQ * R) + (piQ - 1 / Real.pi) * (z * R) - 1 / Real.pi * (Real.arcsin z - z * R) := by ring
  have t1 := abs_sub (z * (g - piQ * R) + (piQ - 1 / Real.pi) * (z * R)) (1 / Real.pi * (Real.arcsin z - z * R))
  have t2 := abs_add_le (z * (g - piQ * R)) ((piQ - 1 / Real.pi) * (z * R))
  have t3 : |z * (g - piQ * R)| ≤ z * (603 / 1000 / 2 ^ 24) := by
    rw [abs_mul, abs_of_pos z0]; exact mul_le_mul_of_nonneg_left (d.trans hE) z0.le
  rw [e]
  linarith only [t1, t2, t3, pm hq hR, pm hi a, h0]

/-! ## The arcs -/

/-- **The value before the last rounding**: `C + σ·s·arcsin(z)/π` within `1.7·s·z·2^-24`. -/
private theorem arc_core {m g f z s σ c : ℝ} (h0 : 1 / 2 ^ 30 ≤ z) (h1 : z ≤ 1 / 2) (hs : 1 ≤ s)
    (hσ : |σ| = 1) (hm : |m - σ * (s * z)| ≤ s * z / 2 ^ 24 + 1 / 2 ^ 100)
    (hg : |g - G (z * z)| ≤ 72 / 100 / 2 ^ 24)
    (hf : f = c + σ * (s * (Real.arcsin z / Real.pi))) :
    |m * g + c - f| ≤ 17 / 10 / 2 ^ 24 * (s * z) := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) h0
  have s0 : 0 < s := by linarith only [hs]
  have hsz : z ≤ s * z := le_mul_of_one_le_left z0.le hs
  have hG := G_arc h0 h1
  have hGl := G_le (mul_self_nonneg z) ((mul_le_mul h1 h1 z0.le (by norm_num)).trans (by norm_num))
  have hgl := tri hg hGl
  have e : m * g + c - f = (m - σ * (s * z)) * g + σ * ((s * z) * (g - G (z * z))) +
      σ * (s * (z * G (z * z) - Real.arcsin z / Real.pi)) := by rw [hf]; ring
  have t1 := abs_add_le ((m - σ * (s * z)) * g + σ * ((s * z) * (g - G (z * z))))
    (σ * (s * (z * G (z * z) - Real.arcsin z / Real.pi)))
  have t2 := abs_add_le ((m - σ * (s * z)) * g) (σ * ((s * z) * (g - G (z * z))))
  have t3 : |σ * ((s * z) * (g - G (z * z)))| ≤ s * z * (72 / 100 / 2 ^ 24) := by
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos (mul_pos s0 z0)]
    exact mul_le_mul_of_nonneg_left hg (mul_pos s0 z0).le
  have t4 : |σ * (s * (z * G (z * z) - Real.arcsin z / Real.pi))| ≤ s * (z * (61 / 100 / 2 ^ 24)) := by
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos s0]
    exact mul_le_mul_of_nonneg_left hG s0.le
  have t5 := pm hm hgl
  rw [e]
  linarith only [t1, t2, t3, t4, t5, hsz, h0]

/-- **The last rounding.** -/
private theorem arc_fin {a b c : Binary32} (fa : Fin32 a) (fb : Fin32 b) (fc : Fin32 c) {f M : ℝ}
    (hM0 : 1 / 2 ^ 30 ≤ M) (hM1 : M ≤ 1) (hf0 : 0 < f) (hf1 : f ≤ 1)
    (h : |val a * val b + val c - f| ≤ 17 / 10 / 2 ^ 24 * M)
    (hr : M ≤ 3142 / 1000 * f ∨ 1 / 6 ≤ f) :
    Fin32 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - f| ≤ 2 ^ (3 : ℤ) * ulp f := by
  have hfa : |f| = f := abs_of_pos hf0
  have ht := tri h (le_of_eq hfa)
  have g := fma_fin fa fb fc (big (ht.trans (by linarith only [hf1, hM1])))
  refine ⟨g, ?_⟩
  have h2 := fma_err g
  rw [uu] at h2
  have h3 := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) f
  have h4 : |val (ExecFloat.Binary.fma a b c) - f| ≤ 174 / 100 / 2 ^ 24 * M + f / 2 ^ 24 := by
    have := ηη
    linarith only [h2, h3, h, ht, this, hM0, hM1]
  refine h4.trans ?_
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  have hu := ulp_ge f
  rw [hfa, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rcases hr with hr | hr
  · linarith only [hr, hu, hf0]
  · obtain ⟨n, -, hn, -, hE⟩ := ulp_spec f
    rw [hfa] at hE
    by_cases h5 : 1 / 4 ≤ f
    · have := hE (-2) (by norm_num; linarith only [h5])
      have h6 : (2 : ℝ) ^ (-25 : ℤ) ≤ ulp f := by
        rw [hn]; exact zpow_le_zpow_right₀ (by norm_num) (by linarith only [this])
      norm_num at h6 ⊢
      linarith only [h6, hM1, hf1]
    · have := hE (-3) (by norm_num; linarith only [hr])
      have h6 : (2 : ℝ) ^ (-26 : ℤ) ≤ ulp f := by
        rw [hn]; exact zpow_le_zpow_right₀ (by norm_num) (by linarith only [this])
      norm_num at h6 ⊢
      linarith only [h6, hM1, not_le.1 h5]

/-! ## The arguments -/

theorem k0 : Fin32 (c32 0) ∧ val (c32 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this
theorem kh : Fin32 (c32 0x3f000000) ∧ val (c32 0x3f000000) = 1 / 2 := by
  have := of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this
theorem k1 : Fin32 (c32 0x3f800000) ∧ val (c32 0x3f800000) = 1 := by
  have := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem k2 : Fin32 (c32 0x40000000) ∧ val (c32 0x40000000) = 2 := by
  have := of_decodes (w := 0x40000000) (q := 2) (by decide +kernel); push_cast at this; exact this

/-- Below `1/2`: `G` at `a²`. -/
private theorem lo_g {a : Binary32} (fa : Fin32 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 2) :
    Fin32 (g4 w0 w1 w2 w3 w4 (argW true false a)) ∧
      |val (g4 w0 w1 w2 w3 w4 (argW true false a)) - G (val a * val a)| ≤ 72 / 100 / 2 ^ 24 := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have hq : val a * val a ≤ 1 / 4 := (mul_le_mul h1.le h1.le a0.le (by norm_num)).trans (by norm_num)
  have hq0 := mul_self_nonneg (val a)
  have hql : 1 / 2 ^ 54 ≤ val a * val a :=
    le_trans (by norm_num) (mul_le_mul h0 h0 (by positivity) a0.le)
  obtain ⟨fw, ew⟩ := st_mul fa fa (B := 1 / 4) (by rw [abs_of_nonneg hq0]; exact hq) (by norm_num)
  rw [abs_of_nonneg hq0] at ew
  have ew' := abs_le.1 ew
  simp only [argW, Bool.false_eq_true, ↓reduceIte]
  have w0 : 0 ≤ val (a * a) := by linarith only [ew'.1, hql]
  have w1 : val (a * a) ≤ 1 / 4 + 1 / 2 ^ 20 := by linarith only [ew'.2, hq]
  obtain ⟨fg, eg⟩ := g4_err fw w0 w1
  refine ⟨fg, ?_⟩
  have hl := G_lip w0 (by linarith only [w1]) hq0 (by linarith only [hq])
  have t := abs_sub_le (val (g4 F32.ArcData.w0 F32.ArcData.w1 w2 w3 w4 (a * a))) (G (val (a * a))) (G (val a * val a))
  linarith only [eg, hl, t, ew, hq]

/-- From `1/2` up: `w = z²` exactly, and `m ≈ 2z`, `z = √((1 - a)/2)`. -/
private theorem hi_g (tiny : Bool) {a : Binary32} (fa : Fin32 a) (h0 : 1 / 2 ≤ val a) (h1 : val a < 1) :
    (Fin32 (g4 w0 w1 w2 w3 w4 (argW false tiny a)) ∧
      |val (g4 w0 w1 w2 w3 w4 (argW false tiny a)) - G (√((1 - val a) / 2) * √((1 - val a) / 2))| ≤
        72 / 100 / 2 ^ 24) ∧
    Fin32 (root a) ∧ |val (root a) - 2 * √((1 - val a) / 2)| ≤ 2 * √((1 - val a) / 2) / 2 ^ 24 + 1 / 2 ^ 100 ∧
    1 / 2 ^ 30 ≤ √((1 - val a) / 2) := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) (-1) (by
    rw [abs_of_nonneg (by linarith only [h0])]; norm_num; linarith only [h0])
  rw [show (-1 : ℤ) - 23 = -24 by norm_num] at hn
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  have n0 : (2 : ℤ) ^ 23 ≤ n := by
    have : ((2 ^ 23 : ℤ) : ℝ) ≤ n := by rw [hn, e24] at h0; push_cast; linarith only [h0]
    exact_mod_cast this
  have n1 : n < 2 ^ 24 := by
    have : (n : ℝ) < ((2 ^ 24 : ℤ) : ℝ) := by rw [hn, e24] at h1; push_cast; linarith only [h1]
    exact_mod_cast this
  obtain ⟨fh, vh⟩ := kh
  obtain ⟨f2, v2'⟩ := k2
  have a1 : |val a| ≤ 1 := abs_le.2 ⟨by linarith only [h0], h1.le⟩
  -- `a/2` and `2a`
  have fm1 : Fin32 (c32 0x3f000000 * a) := mul_fin fh fa (big (by
    rw [vh]; exact (pm (by norm_num : |(1 / 2 : ℝ)| ≤ 1) a1).trans (by norm_num)))
  have vm1 : val (c32 0x3f000000 * a) = 1 / 2 * val a := by
    rw [mul_val fm1, vh]
    refine roundAt_of_onGrid ?_
    rw [hn, show (1 / 2 : ℝ) * (n * 2 ^ (-24 : ℤ)) = n * 2 ^ (-25 : ℤ) by norm_num; ring]
    exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by omega)]; exact n1) (by norm_num)
  have fm2 : Fin32 (c32 0x40000000 * a) := mul_fin f2 fa (big (by
    rw [v2']; exact (pm (by norm_num : |(2 : ℝ)| ≤ 2) a1).trans (by norm_num)))
  have vm2 : val (c32 0x40000000 * a) = 2 * val a := by
    rw [mul_val fm2, v2']
    refine roundAt_of_onGrid ?_
    rw [hn, show (2 : ℝ) * (n * 2 ^ (-24 : ℤ)) = n * 2 ^ (-23 : ℤ) by norm_num; ring]
    exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by omega)]; exact n1) (by norm_num)
  -- the differences
  have fw : Fin32 (c32 0x3f000000 - c32 0x3f000000 * a) := sub_fin fh fm1 (big (by
    rw [vh, vm1, abs_le]; constructor <;> linarith only [h0, h1]))
  have vw : val (c32 0x3f000000 - c32 0x3f000000 * a) = (1 - val a) * (1 / 2) := by
    rw [sub_exact fw, vh, vm1]
    · ring
    · rw [vh, vm1, hn, show (1 / 2 : ℝ) - 1 / 2 * (n * 2 ^ (-24 : ℤ)) = ((2 ^ 24 - n : ℤ) : ℝ) * 2 ^ (-25 : ℤ) by
        push_cast; norm_num; ring]
      exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num)
  have fr : Fin32 (c32 0x40000000 - c32 0x40000000 * a) := sub_fin f2 fm2 (big (by
    rw [v2', vm2, abs_le]; constructor <;> linarith only [h0, h1]))
  have vr : val (c32 0x40000000 - c32 0x40000000 * a) = 2 * (1 - val a) := by
    rw [sub_exact fr, v2', vm2]
    · ring
    · rw [v2', vm2, hn, show (2 : ℝ) - 2 * (n * 2 ^ (-24 : ℤ)) = ((2 ^ 24 - n : ℤ) : ℝ) * 2 ^ (-23 : ℤ) by
        push_cast; norm_num; ring]
      exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num)
  obtain ⟨z0, z1, z2, z3⟩ := arc_hi_z h0 h1
  have hal : 1 / 2 ^ 24 ≤ 1 - val a := by
    have : (n : ℝ) ≤ ((2 ^ 24 - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 ^ 24 - 1)
    rw [hn, e24]; push_cast at this; linarith only [this]
  refine ⟨?_, sqrt_fin fr (by rw [vr]; linarith only [h1]), ?_, ?_⟩
  · simp only [argW, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fg, eg⟩ := g4_err fw (by rw [vw]; linarith only [h1]) (by rw [vw]; linarith only [h0])
    refine ⟨fg, ?_⟩
    rw [z2, ← vw]
    exact eg.trans (by norm_num)
  · have := round_err √(2 * (1 - val a))
    unfold root
    rw [sqrt_val fr (by rw [vr]; linarith only [h1]), vr]
    rw [z3, uu, abs_of_pos (by linarith only [z0] : 0 < 2 * √((1 - val a) / 2))] at this
    rw [z3]
    linarith only [this, ηη]
  · refine Real.le_sqrt_of_sq_le ?_
    norm_num at hal ⊢; linarith only [hal]

/-! ## The kernels -/

/-- **`asinpi a`**, `2^-27 ≤ a < 1`. -/
theorem asinK_ok {a : Binary32} (fa : Fin32 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1) {lo tiny : Bool}
    (hlo : lo = true ↔ val a < 1 / 2) (ht : lo = true → tiny = false) :
    Fin32 (asinK (g4 w0 w1 w2 w3 w4) a lo tiny) ∧
      |val (asinK (g4 w0 w1 w2 w3 w4) a lo tiny) - asinpiR (val a)| ≤ 2 ^ (3 : ℤ) * ulp (asinpiR (val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have ha30 : 1 / 2 ^ 30 ≤ val a := le_trans (by norm_num) h0
  cases lo with
  | true =>
    obtain rfl := ht rfl
    have h2 := hlo.1 rfl
    obtain ⟨fg, eg⟩ := lo_g fa h0 h2
    obtain ⟨fz, vz⟩ := k0
    have hl := arc_le_arc a0.le h1.le
    have ht := arc_third h2.le
    simp only [asinK, ↓reduceIte]
    refine arc_fin fa fg fz ha30 h1.le (by change 0 < Real.arcsin (val a) / Real.pi; linarith only [hl, a0])
      (by change Real.arcsin (val a) / Real.pi ≤ 1; linarith only [ht]) ?_ (.inl hl)
    have := arc_core (m := val a) (s := 1) (σ := 1) (c := val (c32 0)) (f := asinpiR (val a)) ha30 h2.le le_rfl
      (abs_one) (by rw [one_mul, one_mul, sub_self, abs_zero]; positivity) eg (by rw [vz]; unfold asinpiR; ring)
    rwa [one_mul] at this
  | false =>
    have h2 : 1 / 2 ≤ val a := not_lt.1 fun h => Bool.false_ne_true (hlo.2 h)
    obtain ⟨⟨fg, eg⟩, fr, er, z30⟩ := hi_g tiny fa h2 h1
    obtain ⟨z0, z1, -, -⟩ := arc_hi_z h2 h1
    obtain ⟨fz, vz⟩ := kh
    have ef : asinpiR (val a) = 1 / 2 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      unfold asinpiR; rw [Atan.sq_halve h2 h1.le]; field_simp
    have t := arc_third z1
    have t0 := arc_nonneg z0.le
    simp only [asinK, Bool.false_eq_true, ↓reduceIte]
    refine arc_fin (neg_fin fr) fg fz (M := 2 * √((1 - val a) / 2)) (by linarith only [z30, z0])
      (by linarith only [z1]) (by rw [ef]; linarith only [t]) (by rw [ef]; linarith only [t0]) ?_
      (.inr (by rw [ef]; linarith only [t]))
    exact arc_core (s := 2) (σ := -1) z30 z1 (by norm_num) (by norm_num) (by
      rw [val_neg fr, show -val (root a) - -1 * (2 * √((1 - val a) / 2)) = -(val (root a) - 2 * √((1 - val a) / 2)) by ring,
        abs_neg]; exact er) eg (by rw [ef, vz]; ring)

/-- **`acospi x`**, `x = ±a`. -/
theorem acosK_ok {a x : Binary32} (fa : Fin32 a) (fx : Fin32 x) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1)
    {lo tiny neg : Bool} (hlo : lo = true ↔ val a < 1 / 2) (ht : lo = true → tiny = false)
    (hx : val x = if neg then -val a else val a) :
    Fin32 (acosK (g4 w0 w1 w2 w3 w4) a x lo tiny neg) ∧
      |val (acosK (g4 w0 w1 w2 w3 w4) a x lo tiny neg) - acospiR (val x)| ≤ 2 ^ (3 : ℤ) * ulp (acospiR (val x)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have ha30 : 1 / 2 ^ 30 ≤ val a := le_trans (by norm_num) h0
  have ef : ∀ t : ℝ, acospiR t = 1 / 2 - Real.arcsin t / Real.pi := fun t => by
    unfold acospiR; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp
  cases lo with
  | true =>
    obtain rfl := ht rfl
    have h2 := hlo.1 rfl
    obtain ⟨fg, eg⟩ := lo_g fa h0 h2
    obtain ⟨fz, vz⟩ := kh
    have t := arc_third h2.le
    have t0 := arc_nonneg a0.le
    simp only [acosK, ↓reduceIte]
    cases neg with
    | true =>
      simp only [↓reduceIte] at hx
      have e : acospiR (val x) = 1 / 2 + Real.arcsin (val a) / Real.pi := by
        rw [ef, hx, Real.arcsin_neg]; ring
      refine arc_fin (neg_fin fx) fg fz ha30 h1.le (by rw [e]; linarith only [t0]) (by rw [e]; linarith only [t]) ?_
        (.inr (by rw [e]; linarith only [t0]))
      have := arc_core (m := val (-x)) (s := 1) (σ := 1) (c := val (c32 0x3f000000)) (f := acospiR (val x)) ha30 h2.le
        le_rfl abs_one (by rw [val_neg fx, hx, show - -val a - 1 * (1 * val a) = 0 by ring, abs_zero]; positivity) eg
        (by rw [vz, e]; ring)
      rwa [one_mul] at this
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      have e : acospiR (val x) = 1 / 2 - Real.arcsin (val a) / Real.pi := by rw [ef, hx]
      refine arc_fin (neg_fin fx) fg fz ha30 h1.le (by rw [e]; linarith only [t]) (by rw [e]; linarith only [t0]) ?_
        (.inr (by rw [e]; linarith only [t]))
      have := arc_core (m := val (-x)) (s := 1) (σ := -1) (c := val (c32 0x3f000000)) (f := acospiR (val x)) ha30 h2.le
        le_rfl (by norm_num) (by rw [val_neg fx, hx, show -val a - -1 * (1 * val a) = 0 by ring, abs_zero]; positivity) eg
        (by rw [vz, e]; ring)
      rwa [one_mul] at this
  | false =>
    have h2 : 1 / 2 ≤ val a := not_lt.1 fun h => Bool.false_ne_true (hlo.2 h)
    obtain ⟨⟨fg, eg⟩, fr, er, z30⟩ := hi_g tiny fa h2 h1
    obtain ⟨z0, z1, -, -⟩ := arc_hi_z h2 h1
    have t := arc_third z1
    have t0 := arc_nonneg z0.le
    have ea : Real.arcsin (val a) / Real.pi = 1 / 2 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
      rw [Atan.sq_halve h2 h1.le]; field_simp
    simp only [acosK, Bool.false_eq_true, ↓reduceIte]
    cases neg with
    | true =>
      obtain ⟨fz, vz⟩ := k1
      simp only [↓reduceIte] at hx ⊢
      have e : acospiR (val x) = 1 - 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by
        rw [ef, hx, Real.arcsin_neg, neg_div, ea]; ring
      refine arc_fin (neg_fin fr) fg fz (M := 2 * √((1 - val a) / 2)) (by linarith only [z30, z0])
        (by linarith only [z1]) (by rw [e]; linarith only [t]) (by rw [e]; linarith only [t0]) ?_
        (.inr (by rw [e]; linarith only [t]))
      exact arc_core (s := 2) (σ := -1) z30 z1 (by norm_num) (by norm_num) (by
        rw [val_neg fr, show -val (root a) - -1 * (2 * √((1 - val a) / 2)) = -(val (root a) - 2 * √((1 - val a) / 2)) by ring,
          abs_neg]; exact er) eg (by rw [e, vz]; ring)
    | false =>
      obtain ⟨fz, vz⟩ := k0
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      have e : acospiR (val x) = 2 * (Real.arcsin √((1 - val a) / 2) / Real.pi) := by rw [ef, hx, ea]; ring
      have hl := arc_le_arc z0.le (by linarith only [z1])
      refine arc_fin fr fg fz (M := 2 * √((1 - val a) / 2)) (by linarith only [z30, z0])
        (by linarith only [z1]) (by rw [e]; linarith only [hl, z0]) (by rw [e]; linarith only [t]) ?_
        (.inl (by rw [e]; linarith only [hl]))
      exact arc_core (s := 2) (σ := 1) z30 z1 (by norm_num) abs_one (by rw [one_mul]; exact er) eg (by rw [e, vz]; ring)

/-! ## Tiny arguments -/

/-- `G(0)` against `1/π`. -/
private theorem g0 {a : Binary32} : Fin32 (g4 w0 w1 w2 w3 w4 (argW true true a)) ∧
    |val (g4 w0 w1 w2 w3 w4 (argW true true a)) - 1 / Real.pi| ≤ 14 / 10 / 2 ^ 24 := by
  obtain ⟨fz, vz⟩ := k0
  have fw : Fin32 (c32 0 * c32 0) := mul_fin fz fz (big (by rw [vz]; norm_num))
  have vw : val (c32 0 * c32 0) = 0 := by
    rw [mul_val fw, vz, mul_zero]
    exact roundAt_of_onGrid (by rw [← vz]; exact onGrid_val fz)
  simp only [argW, ↓reduceIte]
  obtain ⟨fg, eg⟩ := g4_err fw (by rw [vw]) (by rw [vw]; norm_num)
  refine ⟨fg, ?_⟩
  have hq := piQ_near
  have h1 : |G 0 - piQ| ≤ 61 / 100 / 2 ^ 24 := by
    have := G_dist (le_refl 0) (by norm_num)
    rw [zero_mul, add_zero, mul_one] at this
    exact this.trans (by norm_num [E])
  rw [vw] at eg
  have t1 := abs_sub_le (val (g4 w0 w1 w2 w3 w4 (c32 0 * c32 0))) (G 0) (1 / Real.pi)
  have t2 := abs_sub_le (G 0) (piQ : ℝ) (1 / Real.pi)
  linarith only [t1, t2, eg, h1, hq]

/-- `arcsin(a)/π` against `a/π`. -/
private theorem arc_tiny {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 27) :
    |a * (1 / Real.pi) - asinpiR a| ≤ a / 2 ^ 50 ∧ a * (3 / 10) ≤ asinpiR a ∧ asinpiR a ≤ a := by
  obtain ⟨-, i0, i1⟩ := ip_close
  rcases h0.eq_or_lt with rfl | h0
  · unfold asinpiR; norm_num
  obtain ⟨l, r⟩ := Mathri.Real.arcsin_taylor3 h0 (h1.trans (by norm_num))
  have a2 : a ^ 2 ≤ 1 / 2 ^ 54 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have a3 : a ^ 3 ≤ a * (1 / 2 ^ 54) := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left a2 h0.le
  have a5 : a ^ 5 ≤ a * (1 / 2 ^ 54) := by
    rw [show a ^ 5 = a * (a ^ 2) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sq_nonneg a) a2 2).trans (by norm_num)) h0.le
  have p3 : 0 ≤ a ^ 3 := by positivity
  have hs : |Real.arcsin a - a| ≤ a / 2 ^ 51 := by
    rw [abs_of_nonneg (by linarith only [l, p3])]; linarith only [r, a3, a5, h0]
  have e : asinpiR a = 1 / Real.pi * a + 1 / Real.pi * (Real.arcsin a - a) := by unfold asinpiR; ring
  have t := pm (show |1 / Real.pi| ≤ 319 / 1000 by
    rw [abs_of_nonneg (by linarith only [i0])]; exact i1) hs
  have t' := abs_le.1 t
  have k0 := mul_le_mul_of_nonneg_right i0 h0.le
  have k1 := mul_le_mul_of_nonneg_right i1 h0.le
  refine ⟨?_, by rw [e]; linarith only [t'.1, k0, h0], by rw [e]; linarith only [t'.2, k1, h0]⟩
  rw [show a * (1 / Real.pi) - asinpiR a = -(1 / Real.pi * (Real.arcsin a - a)) by rw [e]; ring, abs_neg]
  linarith only [t, h0]

/-- The errors of `RN(a·g)`, `g ≈ 1/π`. -/
private theorem tiny_fin {a p y k d1 d2 : ℝ} (h0 : 0 ≤ a) (e1 : d1 ≤ a * (1 / 10 / 2 ^ 24))
    (e2 : a * (3 / 10) ≤ asinpiR a) (hr : |y - p| ≤ 1 / 2 ^ 24 * |p| + η)
    (k2 : |p| ≤ a * (319 / 1000 + 14 / 10 / 2 ^ 24)) (k1 : k ≤ a * (14 / 10 / 2 ^ 24))
    (t1 : |y - asinpiR a| ≤ |y - p| + d2) (t2 : d2 ≤ k + d1) :
    |y - asinpiR a| ≤ 2 ^ (3 : ℤ) * ulp (asinpiR a) := by
  have hf0 : 0 ≤ asinpiR a := by linarith only [e2, h0]
  have hu := ulp_ge (asinpiR a)
  rw [abs_of_nonneg hf0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  obtain ⟨n, hn1, hn, -, -⟩ := ulp_spec (asinpiR a)
  have hη : (η : ℝ) ≤ ulp (asinpiR a) := by
    rw [hn]; exact le_trans (by norm_num [η]) (zpow_le_zpow_right₀ (by norm_num) hn1)
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  replace hr : |y - p| ≤ 1 / 2 ^ 24 * (a * (319 / 1000 + 14 / 10 / 2 ^ 24)) + ulp (asinpiR a) :=
    hr.trans (add_le_add (mul_le_mul_of_nonneg_left k2 (by norm_num)) hη)
  linarith only [t1, t2, k1, hr, e1, e2, hu, h0]

/-- **`asinpi a`**, `0 ≤ a < 2^-27`: `RN(a·G(0))`. -/
theorem asinK_tiny {a : Binary32} (fa : Fin32 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1 / 2 ^ 27) :
    Fin32 (asinK (g4 w0 w1 w2 w3 w4) a true true) ∧
      |val (asinK (g4 w0 w1 w2 w3 w4) a true true) - asinpiR (val a)| ≤
        2 ^ (3 : ℤ) * ulp (asinpiR (val a)) := by
  obtain ⟨fg, eg⟩ := g0 (a := a)
  obtain ⟨fz, vz⟩ := k0
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨e1, e2, e3⟩ := arc_tiny h0 h1
  simp only [asinK, ↓reduceIte]
  generalize g4 w0 w1 w2 w3 w4 (argW true true a) = g at *
  have hga := tri eg (show |1 / Real.pi| ≤ 319 / 1000 by
    rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
  have haa : |val a| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num)
  have fy : Fin32 (ExecFloat.Binary.fma a g (c32 0)) := fma_fin fa fg fz (big (by
    rw [vz, add_zero]; exact (pm haa hga).trans (by norm_num)))
  refine ⟨fy, ?_⟩
  have hr := fma_err fy
  rw [vz, add_zero, uu] at hr
  have k1 : |val a * (val g - 1 / Real.pi)| ≤ val a * (14 / 10 / 2 ^ 24) :=
    pm (abs_of_nonneg h0).le eg
  have t1 := abs_sub_le (val (ExecFloat.Binary.fma a g (c32 0))) (val a * val g) (asinpiR (val a))
  have t2 := abs_add_le (val a * (val g - 1 / Real.pi)) (val a * (1 / Real.pi) - asinpiR (val a))
  rw [show val a * (val g - 1 / Real.pi) + (val a * (1 / Real.pi) - asinpiR (val a)) =
    val a * val g - asinpiR (val a) by ring] at t2
  exact tiny_fin h0 (e1.trans (by linarith only [h0])) e2 hr (pm (abs_of_nonneg h0).le hga) k1 t1 t2

/-- `arc_tiny` up to `2^-12`. -/
private theorem arc_small {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 12) :
    |a * (1 / Real.pi) - asinpiR a| ≤ a * (1 / 10 / 2 ^ 24) ∧ a * (3 / 10) ≤ asinpiR a := by
  obtain ⟨-, i0, i1⟩ := ip_close
  rcases h0.eq_or_lt with rfl | h0
  · unfold asinpiR; norm_num
  obtain ⟨l, r⟩ := Mathri.Real.arcsin_taylor3 h0 (h1.trans (by norm_num))
  have a2 : a ^ 2 ≤ 1 / 2 ^ 24 := (pow_le_pow_left₀ h0.le h1 2).trans (by norm_num)
  have a3 : a ^ 3 ≤ a * (1 / 2 ^ 24) := by
    rw [show a ^ 3 = a * a ^ 2 by ring]; exact mul_le_mul_of_nonneg_left a2 h0.le
  have a5 : a ^ 5 ≤ a * (1 / 2 ^ 48) := by
    rw [show a ^ 5 = a * (a ^ 2) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sq_nonneg a) a2 2).trans (by norm_num)) h0.le
  have p3 : 0 ≤ a ^ 3 := by positivity
  have hs : |Real.arcsin a - a| ≤ a * (17 / 100 / 2 ^ 24) := by
    rw [abs_of_nonneg (by linarith only [l, p3])]; linarith only [r, a3, a5, h0]
  have e : asinpiR a = 1 / Real.pi * a + 1 / Real.pi * (Real.arcsin a - a) := by unfold asinpiR; ring
  have t := pm (show |1 / Real.pi| ≤ 319 / 1000 by
    rw [abs_of_nonneg (by linarith only [i0])]; exact i1) hs
  have t' := abs_le.1 t
  have k0 := mul_le_mul_of_nonneg_right i0 h0.le
  refine ⟨?_, by rw [e]; linarith only [t'.1, k0, h0]⟩
  rw [show a * (1 / Real.pi) - asinpiR a = -(1 / Real.pi * (Real.arcsin a - a)) by rw [e]; ring, abs_neg]
  linarith only [t, h0]

/-- The same without the polynomial: `RN(a·c0)`. -/
theorem mul_tiny {a : Binary32} (fa : Fin32 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1 / 2 ^ 12) :
    Fin32 (a * c32 w0) ∧ |val (a * c32 w0) - asinpiR (val a)| ≤ 2 ^ (3 : ℤ) * ulp (asinpiR (val a)) := by
  obtain ⟨fg, vg⟩ : Fin32 (c32 w0) ∧ val (c32 w0) = q0 := val0
  have eg : |val (c32 w0) - 1 / Real.pi| ≤ 14 / 10 / 2 ^ 24 := by
    have hq := piQ_near
    have h1 : |(q0 : ℝ) - piQ| ≤ 61 / 100 / 2 ^ 24 := by
      have := G_dist (le_refl 0) (by norm_num)
      unfold G at this
      rw [zero_mul, zero_mul, add_zero, add_zero, mul_one] at this
      exact this.trans (by norm_num [E])
    rw [vg]
    have t2 := abs_sub_le (q0 : ℝ) (piQ : ℝ) (1 / Real.pi)
    linarith only [t2, h1, hq]
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨e1, e2⟩ := arc_small h0 h1
  generalize c32 w0 = g at *
  have hga := tri eg (show |1 / Real.pi| ≤ 319 / 1000 by
    rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
  have haa : |val a| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num)
  have fy : Fin32 (a * g) := mul_fin fa fg (big ((pm haa hga).trans (by norm_num)))
  refine ⟨fy, ?_⟩
  have hr := mul_err fy
  rw [uu] at hr
  have k1 : |val a * (val g - 1 / Real.pi)| ≤ val a * (14 / 10 / 2 ^ 24) :=
    pm (abs_of_nonneg h0).le eg
  have t1 := abs_sub_le (val (a * g)) (val a * val g) (asinpiR (val a))
  have t2 := abs_add_le (val a * (val g - 1 / Real.pi)) (val a * (1 / Real.pi) - asinpiR (val a))
  rw [show val a * (val g - 1 / Real.pi) + (val a * (1 / Real.pi) - asinpiR (val a)) =
    val a * val g - asinpiR (val a) by ring] at t2
  exact tiny_fin h0 e1 e2 hr (pm (abs_of_nonneg h0).le hga) k1 t1 t2

/-- `acospi` next to `1/2`. -/
private theorem acos_near {x : ℝ} (h1 : |x| ≤ 1 / 2 ^ 24) :
    acospiR x = 1 / 2 - Real.arcsin x / Real.pi ∧ |Real.arcsin x / Real.pi| ≤ |x| ∧
      (2 : ℝ) ^ (-25 : ℤ) ≤ ulp (acospiR x) := by
  have hb : |Real.arcsin x / Real.pi| ≤ |x| := by
    have h2 : |Real.arcsin x| ≤ |x| * 2 := by
      have hs : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 ^ 24 → Real.arcsin y ≤ y * 2 := fun y y0 y1 => by
        rcases y0.eq_or_lt with rfl | y0
        · norm_num
        have := (Mathri.Real.arcsin_taylor3 y0 (y1.trans (by norm_num))).2
        have y3 : y ^ 3 ≤ y * 1 := by
          rw [show y ^ 3 = y * y ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ y0.le (y1.trans (by norm_num))) y0.le
        have y5 : y ^ 5 ≤ y * 1 := by
          rw [show y ^ 5 = y * y ^ 4 by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ y0.le (y1.trans (by norm_num))) y0.le
        linarith only [this, y3, y5, y0]
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at h1 ⊢
        rw [abs_of_nonneg (Real.arcsin_nonneg.2 h)]; exact hs x h h1
      · rw [abs_of_nonpos h] at h1 ⊢
        rw [← abs_neg, ← Real.arcsin_neg, abs_of_nonneg (Real.arcsin_nonneg.2 (neg_nonneg.2 h))]
        exact hs _ (neg_nonneg.2 h) h1
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    linarith only [Real.pi_gt_three]
  have ef : acospiR x = 1 / 2 - Real.arcsin x / Real.pi := by
    unfold acospiR; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp
  have hb' := abs_le.1 (hb.trans h1)
  obtain ⟨n, -, hn, -, hE⟩ := ulp_spec (acospiR x)
  refine ⟨ef, hb, ?_⟩
  have := hE (-2) (by
    rw [ef, abs_of_pos (by linarith only [hb'.2])]; norm_num at hb' ⊢; linarith only [hb'.2])
  rw [hn]; exact zpow_le_zpow_right₀ (by norm_num) (by linarith only [this])

/-- **`acospi x`**, `|x| < 2^-27`: `RN(1/2 - x·G(0))`. -/
theorem acosK_tiny {a x : Binary32} (fx : Fin32 x) (h1 : |val x| ≤ 1 / 2 ^ 27) (neg : Bool) :
    Fin32 (acosK (g4 w0 w1 w2 w3 w4) a x true true neg) ∧
      |val (acosK (g4 w0 w1 w2 w3 w4) a x true true neg) - acospiR (val x)| ≤
        2 ^ (3 : ℤ) * ulp (acospiR (val x)) := by
  obtain ⟨fg, eg⟩ := g0 (a := a)
  obtain ⟨fz, vz⟩ := kh
  obtain ⟨-, i0, i1⟩ := ip_close
  simp only [acosK, ↓reduceIte]
  generalize g4 w0 w1 w2 w3 w4 (argW true true a) = g at *
  have hga := tri eg (show |1 / Real.pi| ≤ 319 / 1000 by
    rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
  have vn := val_neg fx
  have hxn : |val (-x)| ≤ 1 / 2 ^ 27 := by rw [vn, abs_neg]; exact h1
  have k2 := pm hxn hga
  have hs : |val (-x) * val g + 1 / 2| ≤ 6 / 10 := by
    have := abs_add_le (val (-x) * val g) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith only [this, k2]
  have fy : Fin32 (ExecFloat.Binary.fma (-x) g (c32 0x3f000000)) :=
    fma_fin (neg_fin fx) fg fz (big (by rw [vz]; exact hs.trans (by norm_num)))
  refine ⟨fy, ?_⟩
  have hr := fma_err fy
  rw [vz, uu] at hr
  obtain ⟨ef, hb, h6⟩ := acos_near (h1.trans (by norm_num))
  replace hb := hb.trans h1
  have t1 := abs_sub_le (val (ExecFloat.Binary.fma (-x) g (c32 0x3f000000))) (val (-x) * val g + 1 / 2)
    (acospiR (val x))
  have t2 := abs_add_le (val (-x) * val g) (Real.arcsin (val x) / Real.pi)
  rw [show val (-x) * val g + Real.arcsin (val x) / Real.pi =
    val (-x) * val g + 1 / 2 - acospiR (val x) by rw [ef]; ring] at t2
  have := ηη
  norm_num at h6 ⊢
  norm_num at hr hs k2 hb t2 this t1
  linarith only [t1, t2, k2, hb, hr, hs, h6, this]

/-- The same without the polynomial: `1/2`. -/
theorem half_tiny {x : ℝ} (h1 : |x| ≤ 1 / 2 ^ 24) :
    Fin32 (c32 0x3f000000) ∧ |val (c32 0x3f000000) - acospiR x| ≤ 2 ^ (3 : ℤ) * ulp (acospiR x) := by
  obtain ⟨fz, vz⟩ := kh
  refine ⟨fz, ?_⟩
  obtain ⟨ef, hb, h6⟩ := acos_near h1
  replace hb := hb.trans h1
  rw [vz, ef, show 1 / 2 - (1 / 2 - Real.arcsin x / Real.pi) = Real.arcsin x / Real.pi by ring, ← ef]
  norm_num at h6 hb ⊢
  linarith only [h6, hb]

end Mathri.Atanpi.Arc32
