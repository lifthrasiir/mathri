/-
The polynomial of the every-mode kernel `Mathri.Atan2.Row.KerM`: that of `Mathri.Atan2.F64.P0.RowEnd` evaluated in
the mode (`kcW_polyM`), and its term of the sum on real numbers (`kmp_real`).
-/
module

public import Mathri.Atan2.Row.KerM
public import Mathri.Atan2.F64.P0.RowEnd
import Mathri.Atan2.F64.P0.RowReal
import Mathri.Atan2.Row.Poly
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.Err
import all Mathri.Atan2.F64.P0.RowEnd

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- What the kernels need of `q`: `h³·q(h²)` near `arctan h - h`, for `h²` rounded in the mode. -/
def KmPoly (W : KcW) : Prop :=
  ∀ (m : Mode) (h : Binary64), Fin64 h → |val h| ≤ 0.0387 + 1 / 2 ^ 40 →
    Fin64 (kmQ W m (ExecFloat.Binary.mul h h m)) ∧ |val (kmQ W m (ExecFloat.Binary.mul h h m))| ≤ 0.35 ∧
    |val h * (val h * val h) * val (kmQ W m (ExecFloat.Binary.mul h h m)) -
      (Real.arctan (val h) - val h)| ≤ 0.066 / 2 ^ 53 * |val h|

/-- The polynomial's term on real numbers. -/
theorem kmp_real {κ F z ph S T P : ℝ} (hκ : 0 ≤ κ) (hF : 1 / 2 ^ 61 ≤ F) (hz : |z| ≤ 0.0388)
    (hzF : κ * |z| ≤ 1.0011 * F) (hph : |ph - κ * z| ≤ 1.01 / 2 ^ 52 * (κ * |z|) + 1 / 2 ^ 190)
    (eS : |S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000) (eT : |T - ph * S| ≤ |ph * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hP : |P| ≤ 0.35) (eP : |z * (z * z) * P - (Real.arctan z - z)| ≤ 0.066 / 2 ^ 53 * |z|) :
    |T * P - κ * (Real.arctan z - z)| ≤ 0.072 / 2 ^ 53 * F ∧ |T * P| ≤ 0.002 * F ∧ |T| ≤ 0.01 * F := by
  have hκz : 0 ≤ κ * |z| := mul_nonneg hκ (abs_nonneg z)
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have hs : |z * z| ≤ 0.00151 := (pm hz hz).trans (by norm_num)
  have hS : |S| ≤ 0.00152 := by
    have := abs_le_of_sub eS
    have t : (0.00151 : ℝ) / 2 ^ 52 + 1 / 2 ^ 200 ≤ 0.00001 := by norm_num
    linarith only [this, hs, t, t1]
  have hpa : |ph| ≤ 1.001 * (κ * |z|) + 1 / 2 ^ 190 := by
    have := abs_le_of_sub hph
    rw [abs_mul, abs_of_nonneg hκ] at this
    linarith only [this, hκz]
  have h1 : |T - κ * z * (z * z)| ≤ 0.0047 / 2 ^ 52 * (κ * |z|) + 1 / 2 ^ 185 := by
    have e : T - κ * z * (z * z) = (T - ph * S) + (ph - κ * z) * S + κ * z * (S - z * z) := by ring
    rw [e]
    have k1 := abs_add_three (T - ph * S) ((ph - κ * z) * S) (κ * z * (S - z * z))
    have k2 := pm hpa hS
    have k3 := pm hph hS
    have k4 : |κ * z * (S - z * z)| ≤ κ * |z| * (0.00151 / 2 ^ 52 + 1 / 2 ^ 200) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left (eS.trans (by linarith only [hs, t1])) hκz
    linarith only [k1, k2, k3, k4, eT, hκz, t1]
  have h2 : |(T - κ * z * (z * z)) * P| ≤ 0.00165 / 2 ^ 52 * (κ * |z|) + 1 / 2 ^ 184 := by
    have := pm h1 hP; linarith only [this, hκz]
  have h3 : |κ * (z * (z * z) * P - (Real.arctan z - z))| ≤ 0.066 / 2 ^ 53 * (κ * |z|) := by
    rw [abs_mul, abs_of_nonneg hκ]
    have := mul_le_mul_of_nonneg_left eP hκ; linarith only [this]
  have h4 : |T * P - κ * (Real.arctan z - z)| ≤ 0.072 / 2 ^ 53 * F := by
    rw [show T * P - κ * (Real.arctan z - z) = (T - κ * z * (z * z)) * P +
      κ * (z * (z * z) * P - (Real.arctan z - z)) by ring]
    have := abs_add_le ((T - κ * z * (z * z)) * P) (κ * (z * (z * z) * P - (Real.arctan z - z)))
    linarith only [this, h2, h3, hzF, hF]
  refine ⟨h4, ?_, ?_⟩
  · have h5 := abs_le_of_sub h4
    have h6 : |κ * (Real.arctan z - z)| ≤ κ * |z| * 0.0017 := by
      rw [abs_mul, abs_of_nonneg hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (kc_atan (hz.trans (by norm_num))) hκ
    linarith only [h5, h6, hzF, hF]
  · have h5 := abs_le_of_sub h1
    have h6 : |κ * z * (z * z)| ≤ κ * |z| * 0.00151 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ]; exact mul_le_mul_of_nonneg_left hs hκz
    linarith only [h5, h6, hzF, hF, hκz]

/-- The evaluation on real numbers, `k i` the coefficients. -/
private theorem kmq_eval {z S u v w P k0 k1 k2 k3 : ℝ} (hz : z * z ≤ 0.0015) (b0 : |k0| ≤ 0.334) (b1 : |k1| ≤ 0.21)
    (b2 : |k2| ≤ 0.15) (b3 : |k3| ≤ 0.12) (eS : |S - z * z| ≤ |z * z| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eu : |u - (S * k3 + k2)| ≤ |S * k3 + k2| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ev : |v - (S * k1 + k0)| ≤ |S * k1 + k0| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ew : |w - S * S| ≤ |S * S| / 2 ^ 52 + 1 / 2 ^ 1000)
    (eP : |P - (w * u + v)| ≤ |w * u + v| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |P - (k0 + z * z * (k1 + z * z * (k2 + z * z * k3)))| ≤ 0.68 / 2 ^ 52 ∧ |P| ≤ 0.35 := by
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 200 ≤ 0.0001 / 2 ^ 52 := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 52 ≤ 0.00001 := by norm_num
  have s0 : |z * z| ≤ 0.0015 := by rw [abs_of_nonneg (mul_self_nonneg z)]; exact hz
  generalize z * z = x at *
  have dS : |S - x| ≤ 0.0016 / 2 ^ 52 := by linarith only [eS, s0, t1, t2]
  have bS : |S| ≤ 0.00151 := by have := abs_le_of_sub dS; linarith only [this, s0, t3]
  have bu0 : |S * k3 + k2| ≤ 0.151 := by
    have h1 := abs_add_le (S * k3) k2; have h2 := pm bS b3; linarith only [h1, h2, b2]
  have bu : |u| ≤ 0.152 := by have := abs_le_of_sub eu; linarith only [this, bu0, t1, t2, t3]
  have bv0 : |S * k1 + k0| ≤ 0.3344 := by
    have h1 := abs_add_le (S * k1) k0; have h2 := pm bS b1; linarith only [h1, h2, b0]
  have bS2 : |S * S| ≤ 0.0000023 := (pm bS bS).trans (by norm_num)
  have bw : |w| ≤ 0.0000024 := by have := abs_le_of_sub ew; linarith only [this, bS2, t1, t2, t3]
  have bwu : |w * u| ≤ 0.000001 := (pm bw bu).trans (by norm_num)
  have bv : |v| ≤ 0.3345 := by have := abs_le_of_sub ev; linarith only [this, bv0, t1, t2, t3]
  have bP0 : |w * u + v| ≤ 0.3346 := by have := abs_add_le (w * u) v; linarith only [this, bwu, bv]
  refine ⟨?_, by have := abs_le_of_sub eP; linarith only [this, bP0, t1, t2, t3]⟩
  rw [show P - (k0 + x * (k1 + x * (k2 + x * k3))) = (P - (w * u + v)) + (v - (S * k1 + k0)) +
    (S - x) * k1 + ((w - S * S) * u + S * S * (u - (S * k3 + k2)) +
      ((S - x) * (S + x) * k2 + (S - x) * (S * S + S * x + x * x) * k3)) by ring]
  have a1 := abs_add4 (P - (w * u + v)) (v - (S * k1 + k0)) ((S - x) * k1)
    ((w - S * S) * u + S * S * (u - (S * k3 + k2)) +
      ((S - x) * (S + x) * k2 + (S - x) * (S * S + S * x + x * x) * k3))
  have a2 := abs_add_three ((w - S * S) * u) (S * S * (u - (S * k3 + k2)))
    ((S - x) * (S + x) * k2 + (S - x) * (S * S + S * x + x * x) * k3)
  have a3 := abs_add_le ((S - x) * (S + x) * k2) ((S - x) * (S * S + S * x + x * x) * k3)
  have p1 := pm dS b1
  have p2 := pm (ew.trans (show _ ≤ (0.0001 : ℝ) / 2 ^ 52 + 0.0001 / 2 ^ 52 by linarith only [bS2, t1, t2])) bu
  have p3 := pm bS2 (eu.trans (show _ ≤ (0.2 : ℝ) / 2 ^ 52 by linarith only [bu0, t1, t2]))
  have sx : |S + x| ≤ 0.0031 := by have := abs_add_le S x; linarith only [this, bS, s0]
  have p4 := pm (pm dS sx) b2
  have sq : |S * S + S * x + x * x| ≤ 0.00001 := by
    have h := abs_add_three (S * S) (S * x) (x * x)
    have h2 := pm bS s0
    have h3 := pm s0 s0
    linarith only [h, h2, h3, bS2]
  have p5 := pm (pm dS sq) b3
  linarith only [a1, a2, a3, p1, p2, p3, p4, p5, eP, ev, bP0, bv0, t1, t2]

/-- **The polynomial in the mode.** -/
theorem kcW_polyM : KmPoly kcW := by
  intro m h fh hh
  obtain ⟨f0, v0⟩ := of_decodes (w := kcW.p0) (q := (-422550200076071940109692305408 : ℤ) / 2 ^ 100) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := kcW.p1) (q := (253530119949100892155008778240 : ℤ) / 2 ^ 100) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := kcW.p2) (q := (-181092620507855330463818186752 : ℤ) / 2 ^ 100) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := kcW.p3) (q := (140505476788978337772726124544 : ℤ) / 2 ^ 100) (by decide +kernel)
  push_cast at v0 v1 v2 v3
  have b0 : |val (d64 kcW.p0)| ≤ 0.334 := by rw [v0]; norm_num [abs_div]
  have b1 : |val (d64 kcW.p1)| ≤ 0.21 := by rw [v1]; norm_num [abs_div]
  have b2 : |val (d64 kcW.p2)| ≤ 0.15 := by rw [v2]; norm_num [abs_div]
  have b3 : |val (d64 kcW.p3)| ≤ 0.12 := by rw [v3]; norm_num [abs_div]
  have hh1 : |val h| ≤ 1 := hh.trans (by norm_num)
  have hs : val h * val h ≤ 0.0015 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have g := polyG_atan (κ := 1) (by norm_num) (by norm_num) kc_chk (h := val h) (by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have k0 : |val (d64 kcW.p0)| ≤ 1 := b0.trans (by norm_num)
  have k1 : |val (d64 kcW.p1)| ≤ 1 := b1.trans (by norm_num)
  have k2 : |val (d64 kcW.p2)| ≤ 1 := b2.trans (by norm_num)
  have k3 : |val (d64 kcW.p3)| ≤ 1 := b3.trans (by norm_num)
  unfold kmQ
  obtain ⟨fS, eS, bS⟩ := am_mulM m fh fh hh1 hh1 (by norm_num)
  generalize ExecFloat.Binary.mul h h m = S at *
  obtain ⟨fw, ew, bw⟩ := am_mulM m fS fS bS bS (by norm_num)
  obtain ⟨fu, eu, bu⟩ := am_fmaM m fS f3 f2 bS k3 k2 (by norm_num)
  obtain ⟨fv, ev, bv⟩ := am_fmaM m fS f1 f0 bS k1 k0 (by norm_num)
  obtain ⟨fP, eP, -⟩ := am_fmaM m fw fu fv bw bu bv (by norm_num)
  obtain ⟨r1, r2⟩ := kmq_eval hs b0 b1 b2 b3 eS eu ev ew eP
  refine ⟨fP, r2, ?_⟩
  generalize val (ExecFloat.Binary.fma _ _ _ m) = P at r1 r2 ⊢
  have h0 := abs_nonneg (val h)
  have hE : evS [-422550200076071940109692305408, 253530119949100892155008778240,
      -181092620507855330463818186752, 140505476788978337772726124544] (val h * val h) / 2 ^ 100 =
      val (d64 kcW.p0) + val h * val h * (val (d64 kcW.p1) + val h * val h * (val (d64 kcW.p2) +
        val h * val h * val (d64 kcW.p3))) := by
    rw [v0, v1, v2, v3]; simp only [evS]; push_cast; ring
  rw [← hE] at r1
  rw [evS] at g
  generalize evS [-422550200076071940109692305408, 253530119949100892155008778240,
    -181092620507855330463818186752, 140505476788978337772726124544] (val h * val h) = E at r1 g
  push_cast at g
  have q1 : |val h * (val h * val h) * (P - E / 2 ^ 100)| ≤ |val h| * (0.0015 * (0.68 / 2 ^ 52)) := by
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h0
    exact mul_le_mul (by rw [abs_of_nonneg (mul_self_nonneg _)]; exact hs) r1 (abs_nonneg _) (by norm_num)
  rw [show val h * (val h * val h) * P - (Real.arctan (val h) - val h) =
    val h * (val h * val h) * (P - E / 2 ^ 100) +
      (val h * ((1267650600228229401496703205376 + val h * val h * E) / 2 ^ 100) - 1 * Real.arctan (val h)) by
    ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [q1, g, h0]

end Mathri.Atan2.Row
