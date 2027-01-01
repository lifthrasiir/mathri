/-
The far path of the binary64 Bessel functions: `y = 1/B` and its error `e` (`far_y`), the scaled `Y` of the phase (`far_Y`), and the
amplitude `C·(1 + β)` as a pair (`ampC_spec`). Here `a = B·2^(2k)`, `1 ≤ B < 4`, and `t = 2^s/a`.
-/
module

public import Mathri.Special.BesselJ.F32.FarErr
public import Mathri.Special.BesselI.F64.Root
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathri.F64.Ops
import Mathri.F64.TwoSum
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.Special.F64.ScaleBack

@[expose] public section

namespace Mathri.Special.BesselJ.F64

open Mathri.F64 Mathri.Special.F64 Mathri.Special.Beta.F64 Mathri.Special.BesselI.F64 Mathri.Special.BesselI.F32 Mathri.Special.RiemannZeta
  Mathri.Special.BesselJ.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/B` and `1 - B·y`. -/
theorem far_y (b : Bool) {B : Binary64} (fB : Fin64 B) (h1 : 1 ≤ val B) (h4 : val B < 4) :
    Fin64 (d64 0x3ff0000000000000 / B) ∧ |val (d64 0x3ff0000000000000 / B) - 1 / val B| ≤ 9 / 16 / 2 ^ 52 * (1 / val B) ∧
      Fin64 (rsE b B (d64 0x3ff0000000000000 / B) (d64 0x3ff0000000000000)) ∧ |val (rsE b B (d64 0x3ff0000000000000 / B) (d64 0x3ff0000000000000))| ≤ 1 / 2 ^ 51 ∧
      |val (rsE b B (d64 0x3ff0000000000000 / B) (d64 0x3ff0000000000000)) - (1 - val B * val (d64 0x3ff0000000000000 / B))| ≤ 1 / 2 ^ 96 := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [show d64 0x3ff0000000000000 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl, v]; norm_num⟩
  have B0 : 0 < val B := by linarith only [h1]
  have r0 : 1 / 4 ≤ 1 / val B := one_div_le_one_div_of_le B0 h4.le
  have r1 : 1 / val B ≤ 1 := by rw [div_le_one B0]; exact h1
  have T : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have fy := div_fin f1 fB B0.ne' (by rw [v1, abs_of_pos (by linarith only [r0])]; exact r1.trans T)
  have vy := div_val fB fy
  rw [v1] at vy
  set y := d64 0x3ff0000000000000 / B
  have ey : |val y - 1 / val B| ≤ 9 / 16 / 2 ^ 52 * (1 / val B) := by
    have e := rerr (1 / val B)
    have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
    rw [← vy, abs_of_pos (by linarith only [r0] : 0 < 1 / val B)] at e
    norm_num at e z r0 ⊢; linarith only [e, z, r0]
  have E := abs_le.1 ey
  have p : |1 - val B * val y| ≤ 9 / 16 / 2 ^ 52 := by
    rw [show 1 - val B * val y = -(val B * (val y - 1 / val B)) by field_simp; ring, abs_neg, abs_mul, abs_of_pos B0]
    refine (mul_le_mul_of_nonneg_left ey B0.le).trans (le_of_eq ?_)
    field_simp
  obtain ⟨g1, g2⟩ := rsE_spec b fB fy f1 (by rw [abs_of_pos B0]; exact le_trans (by norm_num) h1) (by rw [abs_of_pos B0]; exact h4.le.trans (by norm_num))
    (by rw [abs_of_pos (by linarith only [E.1, r0])]; refine le_trans (show _ ≤ (1 : ℝ) / 8 by norm_num) (by linarith only [E.1, r0]))
    (by rw [abs_of_pos (by linarith only [E.1, r0])]; refine le_trans (by linarith only [E.2, r1] : val y ≤ 2) (by norm_num))
    (by rw [v1]; norm_num) (by rw [v1]; norm_num) (by rw [v1]; exact p.trans (by norm_num))
  rw [v1, one_div] at g2
  refine ⟨fy, ey, g1, ?_, by rw [one_div]; exact g2⟩
  have t := abs_add_le (val (rsE b B y (d64 0x3ff0000000000000)) - (1 - val B * val y)) (1 - val B * val y)
  rw [sub_add_cancel] at t
  norm_num at g2 p ⊢; linarith only [t, g2, p]

/-- `y·2^(s - 2k)` is exact, `t` to first order. -/
theorem far_Y {y P : Binary64} {β : ℝ} {s k : ℕ} (fy : Fin64 y) (fP : Fin64 P) (hs0 : 3 ≤ s) (hs : s ≤ 10) (hk : k ≤ 511) (vP : val P = 2 ^ (s : ℤ) * 2 ^ (-(2 * k : ℕ) : ℤ))
    (h1 : 1 ≤ β) (h4 : β < 4) (hy : |val y - 1 / β| ≤ 1 / 2 ^ 52 * (1 / β)) :
    Fin64 (y * P) ∧ val (y * P) = val y * (2 ^ (s : ℤ) * 2 ^ (-(2 * k : ℕ) : ℤ)) := by
  have B0 : 0 < β := by linarith only [h1]
  have r0 : 1 / 4 ≤ 1 / β := one_div_le_one_div_of_le B0 h4.le
  have r1 : 1 / β ≤ 1 := by rw [div_le_one B0]; exact h1
  have E := abs_le.1 hy
  have y0 : 1 / 8 ≤ val y := by linarith only [E.1, r0]
  have y1 : val y ≤ 2 := by linarith only [E.2, r1]
  have e : val y * val P = val y * 2 ^ ((s : ℤ) - (2 * k : ℕ)) := by rw [vP, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
  set n : ℤ := (s : ℤ) - (2 * k : ℕ) with hn
  have p := two_zpow_pos n
  have hi : (2 : ℝ) ^ n ≤ 2 ^ (10 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have lo : (2 : ℝ) ^ (-1019 : ℤ) ≤ 2 ^ n := by
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have lo' : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 * 2 ^ n := by
    have : (2 : ℝ) ^ (-1019 : ℤ) = 2 ^ (-1022 : ℤ) * 8 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    rw [this] at lo; generalize (2 : ℝ) ^ (-1022 : ℤ) = a at lo ⊢; linarith only [lo]
  have pr0 := mul_le_mul_of_nonneg_right y0 p.le
  have T : (2 : ℝ) ^ 11 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pr1 : |val y * val P| ≤ 2 ^ 1000 := by
    rw [e, abs_of_pos (by linarith only [pr0, p])]
    refine le_trans ((mul_le_mul y1 hi p.le (by norm_num)).trans (le_of_eq ?_)) T; norm_num
  obtain ⟨f, v, -⟩ := op_mul fy fP pr1
  refine ⟨f, ?_⟩
  rw [← vP, v, e]
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| := by
    rw [abs_of_pos (by linarith only [y0])]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -3)) (le_trans (by norm_num) y0)
  rw [roundAt_mul_two_zpow n h1 (by rw [abs_of_pos (by linarith only [pr0, p])]; exact lo'.trans pr0), roundAt_of_onGrid (onGrid_val fy)]

/-- The low part of the amplitude: `C·β + (C - c)`, `β = T·p(T)`. -/
def ampC (b : Bool) (c cl : Binary64) (ws : List ℕ) (T : Binary64) : Binary64 := ma b c (T * est .nearest b (pw3 T) 3 (fls ws)) cl

/-- **The amplitude as a pair**, for `T` about `h`. -/
theorem ampC_spec (b : Bool) {c cl T : Binary64} {ws : List ℕ} {C h A : ℝ} (fc : Fin64 c) (fl : Fin64 cl) (fT : Fin64 T) (hC0 : 1 / 4 ≤ C) (hC1 : C ≤ 1)
    (hc : |val c + val cl - C| ≤ 1 / 2 ^ 90) (hl : |val cl| ≤ 1 / 2 ^ 54) (h0 : 0 ≤ h) (h1 : h ≤ 9 / 16) (hT : |val T - h| ≤ 1 / 2 ^ 52)
    (n : ws.length ≤ 8) (fw : ∀ c ∈ fls ws, Fin64 c) (hA : absF (fls ws) ≤ A) (hA1 : A ≤ 1 / 2 ^ 11) (hA2 : h * A ≤ 1 / 2 ^ 13) :
    Pr c (ampC b c cl ws T) (C * (1 + h * pvF (fls ws) h)) (1 / 2 ^ 59) (1 / 2 ^ 12) ∧ |h * pvF (fls ws) h| ≤ 1 / 2 ^ 13 := by
  have t := abs_le.1 hT
  have T0 : |val T| ≤ 5 / 8 := by rw [abs_le]; constructor <;> linarith only [t.1, t.2, h0, h1]
  have ha : |h| ≤ 1 := by rw [abs_of_nonneg h0]; linarith only [h1]
  have A0 : 0 ≤ A := by
    refine le_trans ?_ hA
    exact (abs_nonneg _).trans (abs_pvF_le (h := 0) (by norm_num) (fls ws))
  obtain ⟨fe, ee⟩ := est_ok_nearest b fT (T0.trans (by norm_num)) ha hT (k := 3) le_rfl n fw hA (hA1.trans (by norm_num))
  have Q := (abs_pvF_le ha (fls ws)).trans hA
  have z : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have z' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have z'' : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 200 := one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)
  have ee := ee.trans (add_le_add le_rfl z)
  unfold ampC
  set g := est .nearest b (pw3 T) 3 (fls ws)
  set q := pvF (fls ws) h
  have hQ : |h * q| ≤ 1 / 2 ^ 13 := by rw [abs_mul, abs_of_nonneg h0]; exact (mul_le_mul_of_nonneg_left Q h0).trans hA2
  -- `T·g`
  have e1 : |val T * val g - h * q| ≤ 53 / 2 ^ 65 := by
    rw [show val T * val g - h * q = (val T - h) * (val g - q) + (val T - h) * q + h * (val g - q) by ring]
    have a1 := mul_le_mul hT ee (abs_nonneg _) (by norm_num)
    have a2 := mul_le_mul hT Q (abs_nonneg _) (by norm_num)
    have a3 := mul_le_mul_of_nonneg_left ee h0
    rw [← abs_mul] at a1 a2
    rw [← abs_of_nonneg h0, ← abs_mul, abs_of_nonneg h0] at a3
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    linarith only [a1, a2, a3, hA1, hA2, h1, A0]
  have b1 : |val T * val g| ≤ 5 / 4 / 2 ^ 13 := by
    have := abs_add_le (val T * val g - h * q) (h * q)
    rw [sub_add_cancel] at this
    linarith only [this, e1, hQ]
  obtain ⟨fm, -, em⟩ := op_mul fT fe (b1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
  have em := em.trans (add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num)) z')
  have e2 : |val (T * g) - h * q| ≤ 54 / 2 ^ 65 := by
    have := abs_add_le (val (T * g) - val T * val g) (val T * val g - h * q)
    rw [sub_add_sub_cancel] at this
    linarith only [this, e1, em]
  have b2 : |val (T * g)| ≤ 5 / 4 / 2 ^ 13 := by
    have := abs_add_le (val (T * g) - h * q) (h * q)
    rw [sub_add_cancel] at this
    linarith only [this, e2, hQ]
  have hc' := abs_le.1 hc
  have hl' := abs_le.1 hl
  have c0 : |val c| ≤ 9 / 8 := by norm_num at hc' hl'; rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, hl'.1, hl'.2, hC0, hC1]
  have cC : |val c - C| ≤ 1 / 2 ^ 53 := by norm_num at hc' hl' ⊢; rw [abs_le]; constructor <;> linarith only [hc'.1, hc'.2, hl'.1, hl'.2]
  have b3 : |val c * val (T * g)| ≤ |val c| * (5 / 4 / 2 ^ 13) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
  have T9 : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
  obtain ⟨fl', el⟩ := ma_wide b fc fm fl ((show _ ≤ (1 : ℝ) by linarith only [b3, c0]).trans T9) ((show _ ≤ (1 : ℝ) by linarith only [hl]).trans T9)
  have s := abs_add_le (val c * val (T * g)) (val cl)
  have el := el.trans (add_le_add le_rfl z'')
  have cC' : |val c| ≤ C + 1 / 2 ^ 53 := by have := abs_sub_abs_le_abs_sub (val c) C; rw [abs_of_pos (by linarith only [hC0] : 0 < C)] at this; linarith only [this, cC]
  -- the sums
  have V0 : C * (1 - 1 / 2 ^ 13) ≤ C * (1 + h * q) := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 hQ).1]) (by linarith only [hC0])
  have a4 : |val c * (val (T * g) - h * q)| ≤ (C + 1 / 2 ^ 53) * (54 / 2 ^ 65) := by
    rw [abs_mul]; exact mul_le_mul cC' e2 (abs_nonneg _) (by norm_num; linarith only [hC0])
  have a5 : |(val c - C) * (h * q)| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 13) := by rw [abs_mul]; exact mul_le_mul cC hQ (abs_nonneg _) (by norm_num)
  refine ⟨⟨fc, fl', ?_, ?_⟩, hQ⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left V0 (by norm_num))
    rw [show val c + val (ma b c (T * g) cl) - C * (1 + h * q) = (val c + val cl - C) + (val (ma b c (T * g) cl) - (val c * val (T * g) + val cl)) +
      val c * (val (T * g) - h * q) + (val c - C) * (h * q) by ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    linarith only [hc, el, s, b3, hl, a4, a5, cC', hC0]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left V0 (by norm_num))
    have := abs_add_le (val (ma b c (T * g) cl) - (val c * val (T * g) + val cl)) (val c * val (T * g) + val cl)
    rw [sub_add_cancel] at this
    linarith only [this, el, s, b3, hl, cC', hC0]

end Mathri.Special.BesselJ.F64
