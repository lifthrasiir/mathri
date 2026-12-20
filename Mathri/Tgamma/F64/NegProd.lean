/-
The reflection's numerator in binary64 (`Mathri.Tgamma.tgP`): the cells at `t` and `-t`, normalized,
and their double-double product, within `2^-56 + 2^-90` of `Γ(1 + t)·Γ(1 - t)`, relative
(`tgP_spec`).
-/
module

public import Mathri.Tgamma.F64.NegFn
public import Mathri.Tgamma.F64.Chain
import Mathri.Tgamma.F64.MidNorm
import Mathri.Tgamma.F64.MidRed
import Mathri.Tgamma.F64.DD
import Mathri.Tgamma.F64.StirErr

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP)

set_option exponentiation.threshold 2000

/-- The double-double product of two normalized cells. -/
theorem tgP_mul (nf : Bool) {gh gl gh' gl' : Binary64} {G1 G2 : ℝ}
    (d1 : DDR gh gl G1 (1 / 2 ^ 57) (1 / 2 ^ 52)) (d2 : DDR gh' gl' G2 (1 / 2 ^ 57) (1 / 2 ^ 52))
    (a1 : 3 / 8 ≤ |val gh|) (b1 : |val gh| ≤ 6) (a2 : 3 / 8 ≤ |val gh'|) (b2 : |val gh'| ≤ 6)
    (hG1 : 0 < G1) (hG2 : 0 < G2) :
    Fin64 (gh * gh') ∧ Fin64 (pdTP nf gh gh' (gh * gh') + (gh * gl' + gl * gh')) ∧
      |val (gh * gh') + val (pdTP nf gh gh' (gh * gh') + (gh * gl' + gl * gh')) - G1 * G2| ≤
        (1 / 2 ^ 56 + 1 / 2 ^ 90) * (G1 * G2) ∧
      |val (pdTP nf gh gh' (gh * gh') + (gh * gl' + gl * gh'))| ≤ 1 / 2 ^ 49 * |val (gh * gh')| ∧
      1 / 16 ≤ |val (gh * gh')| ∧ |val (gh * gh')| ≤ 37 := by
  obtain ⟨fgh, fgl, e1, c1⟩ := d1
  obtain ⟨fgh', fgl', e2, c2⟩ := d2
  rw [abs_of_pos hG1] at e1
  rw [abs_of_pos hG2] at e2
  obtain ⟨fph, fTP, vTP⟩ := tg_tp nf fgh fgh' (by linarith only [a1]) (by linarith only [b1])
    (by linarith only [a2]) (by linarith only [b2])
  set ph := gh * gh' with hphd
  set P0 := |val gh * val gh'| with hP0d
  have hP0 : P0 = |val gh| * |val gh'| := abs_mul _ _
  have P1 : 9 / 64 ≤ P0 := by rw [hP0]; nlinarith only [a1, a2]
  have P2 : P0 ≤ 36 := by rw [hP0]; nlinarith only [b1, b2, a1, a2]
  have hph := rerr (val gh * val gh')
  rw [← mul_val fph, ← hP0d] at hph
  have hTP : |val (pdTP nf gh gh' ph)| ≤ 1 / 2 ^ 53 * P0 + 1 / 2 ^ 1000 := by
    rw [vTP, abs_sub_comm]; exact hph
  -- the cross terms
  obtain ⟨fx1, ex1, bx1⟩ := mul_e fgh fgl' le_rfl c2 (by nlinarith only [b1, b2, a1, a2])
  obtain ⟨fx2, ex2, bx2⟩ := mul_e fgl fgh' c1 le_rfl (by nlinarith only [b1, b2, a1, a2])
  have k1 : |val gh| * (1 / 2 ^ 52 * |val gh'|) = 1 / 2 ^ 52 * P0 := by rw [hP0]; ring
  have k2 : 1 / 2 ^ 52 * |val gh| * |val gh'| = 1 / 2 ^ 52 * P0 := by rw [hP0]; ring
  rw [k1] at ex1 bx1
  rw [k2] at ex2 bx2
  replace bx1 : |val (gh * gl')| ≤ 1 / 2 ^ 52 * P0 + 1 / 2 ^ 98 := by
    linarith only [bx1, P2]
  replace bx2 : |val (gl * gh')| ≤ 1 / 2 ^ 52 * P0 + 1 / 2 ^ 98 := by
    linarith only [bx2, P2]
  obtain ⟨fs, es, bs⟩ := add_e fx1 fx2 bx1 bx2 (by linarith only [P2])
  replace bs : |val (gh * gl' + gl * gh')| ≤ 1 / 2 ^ 51 * P0 + 1 / 2 ^ 96 := by
    linarith only [bs, P2]
  obtain ⟨fpl, epl, bpl⟩ := add_e fTP fs hTP bs (by linarith only [P2])
  have hph' := abs_le.1 hph
  have hph1 : P0 / 2 ≤ |val ph| := by
    have := abs_sub_abs_le_abs_sub (val gh * val gh') (val ph)
    rw [abs_sub_comm] at this; linarith only [this, hph, P1]
  have hph2 : |val ph| ≤ 37 := by
    have := abs_le_of_sub hph; linarith only [this, P2]
  refine ⟨fph, fpl, ?_, ?_, ?_, hph2⟩
  · -- the error
    have hS1 := abs_le_of_sub e1
    have hS2 := abs_le_of_sub e2
    rw [abs_of_pos hG1] at hS1
    rw [abs_of_pos hG2] at hS2
    have hS1' : |val gh + val gl| ≤ (1 + 1 / 2 ^ 57) * G1 := by linarith only [hS1]
    have hS2' : |val gh' + val gl'| ≤ (1 + 1 / 2 ^ 57) * G2 := by linarith only [hS2]
    -- (gh + gl)(gh' + gl') - G1 G2
    have hpp : |(val gh + val gl) * (val gh' + val gl') - G1 * G2| ≤
        (1 / 2 ^ 56 + 1 / 2 ^ 114) * (G1 * G2) := by
      have e : (val gh + val gl) * (val gh' + val gl') - G1 * G2 =
          (val gh + val gl - G1) * (val gh' + val gl') + G1 * (val gh' + val gl' - G2) := by ring
      rw [e]
      have t1 : |(val gh + val gl - G1) * (val gh' + val gl')| ≤
          1 / 2 ^ 57 * G1 * ((1 + 1 / 2 ^ 57) * G2) := by
        rw [abs_mul]; exact mul_le_mul e1 hS2' (abs_nonneg _) (by positivity)
      have t2 : |G1 * (val gh' + val gl' - G2)| ≤ G1 * (1 / 2 ^ 57 * G2) := by
        rw [abs_mul, abs_of_pos hG1]; exact mul_le_mul_of_nonneg_left e2 hG1.le
      have := abs_add_le ((val gh + val gl - G1) * (val gh' + val gl')) (G1 * (val gh' + val gl' - G2))
      have k3 : 1 / 2 ^ 57 * G1 * ((1 + 1 / 2 ^ 57) * G2) = (1 / 2 ^ 57 + 1 / 2 ^ 114) * (G1 * G2) := by
        ring
      have k4 : G1 * (1 / 2 ^ 57 * G2) = 1 / 2 ^ 57 * (G1 * G2) := by ring
      linarith only [this, t1, t2, k3, k4]
    -- P0 ≤ (1 + 2^-50)·G1·G2
    have hP0G : P0 ≤ (1 + 1 / 2 ^ 49) * (G1 * G2) := by
      have g1 : |val gh| ≤ (1 + 1 / 2 ^ 51) * G1 := by
        have := abs_add_le (val gh + val gl) (-val gl)
        rw [show val gh + val gl + -val gl = val gh by ring, abs_neg] at this
        have : |val gh| * (1 - 1 / 2 ^ 52) ≤ (1 + 1 / 2 ^ 57) * G1 := by
          linarith only [this, hS1', c1]
        nlinarith only [this, hG1]
      have g2 : |val gh'| ≤ (1 + 1 / 2 ^ 51) * G2 := by
        have := abs_add_le (val gh' + val gl') (-val gl')
        rw [show val gh' + val gl' + -val gl' = val gh' by ring, abs_neg] at this
        have : |val gh'| * (1 - 1 / 2 ^ 52) ≤ (1 + 1 / 2 ^ 57) * G2 := by
          linarith only [this, hS2', c2]
        nlinarith only [this, hG2]
      rw [hP0]
      have := mul_le_mul g1 g2 (abs_nonneg _) (by positivity)
      have k5 : (1 + 1 / 2 ^ 51) * G1 * ((1 + 1 / 2 ^ 51) * G2) =
          (1 + 1 / 2 ^ 50 + 1 / 2 ^ 102) * (G1 * G2) := by ring
      have k6 := mul_le_mul_of_nonneg_right (show (1 + 1 / 2 ^ 50 + 1 / 2 ^ 102 : ℝ) ≤ 1 + 1 / 2 ^ 49
        by norm_num) (mul_pos hG1 hG2).le
      linarith only [this, k5, k6]
    have hll : |val gl * val gl'| ≤ 1 / 2 ^ 104 * P0 := by
      rw [abs_mul, hP0]
      have := mul_le_mul c1 c2 (abs_nonneg _) (by positivity)
      linarith only [this]
    have hGG : 1 / 40 ≤ G1 * G2 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_left hc (show (0 : ℝ) < 1 + 1 / 2 ^ 49 by norm_num)
      linarith only [this, hP0G, P1]
    have hid : (val gh + val gl) * (val gh' + val gl') =
        val gh * val gh' + val gh * val gl' + val gl * val gh' + val gl * val gl' := by ring
    have r1 := abs_le.1 ex1
    have r2 := abs_le.1 ex2
    have r3 := abs_le.1 es
    have r4 := abs_le.1 epl
    have r5 := abs_le.1 hpp
    have r6 := abs_le.1 hll
    rw [abs_le]
    constructor <;>
    linarith only [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, r4.1, r4.2, r5.1, r5.2, r6.1, r6.2, vTP,
      hP0G, P2, hGG, hid]
  · have hpl := abs_le_of_sub epl
    have h3 := abs_add_le (val (pdTP nf gh gh' ph)) (val (gh * gl' + gl * gh'))
    linarith only [hpl, h3, hTP, bs, hph1, P1, P2]
  · linarith only [hph1, P1]

/-- **The numerator**: within `2^-56 + 2^-90` of `Γ(1 + t)·Γ(1 - t)`, relative. -/
theorem tgP_spec (nf : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 2) {N : ℤ}
    (hN : val t = N * 2 ^ (-108 : ℤ)) :
    Fin64 (tgP nf t).1 ∧ Fin64 (tgP nf t).2 ∧
      |val (tgP nf t).1 + val (tgP nf t).2 -
          Real.Gamma (1 + val t) * Real.Gamma (1 - val t)| ≤
        (1 / 2 ^ 56 + 1 / 2 ^ 90) * (Real.Gamma (1 + val t) * Real.Gamma (1 - val t)) ∧
      |val (tgP nf t).2| ≤ 1 / 2 ^ 49 * |val (tgP nf t).1| ∧
      1 / 16 ≤ |val (tgP nf t).1| ∧ |val (tgP nf t).1| ≤ 37 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tgGc_spec ft ht hN
  have fn := neg_fin ft
  have vn := val_neg ft
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := tgGc_spec fn (by rw [vn, abs_neg]; exact ht) (N := -N)
    (by rw [vn, hN]; push_cast; ring)
  rw [vn, ← sub_eq_add_neg] at b3 b5
  obtain ⟨d1, l1, u1, -⟩ := tg_norm a1 a2 a3 a4 a5 a6
  obtain ⟨d2, l2, u2, -⟩ := tg_norm b1 b2 b3 b4 b5 b6
  unfold tgP
  dsimp only
  exact tgP_mul nf d1 d2 l1 u1 l2 u2 (by linarith only [a5]) (by linarith only [b5])

end Mathri.Tgamma
