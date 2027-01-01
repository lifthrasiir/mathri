/-
**The kernel of the binary64 `atan2pi` of the directed modes** (`Mathri.Atanpi.F64.AnyMode.kmPiF`) is faithful
(`kmPiF_close`), on the arguments `RowArg` of a row with an exact constant.
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2RowFn
public import Mathri.Atan2.Row.Arg
public import Mathri.Atan2.Row.KerMPoly
import Mathri.Atan2.Row.KerMQuot
import Mathri.Atan2.Row.KerMFront
import Mathri.Atan2.Row.KerMEnd
import Mathri.Atan2.F64.P0.RowRed
import Mathri.Atan2.F64.P0.RowSpec
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.Mul
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.F64 Mathri.Atan Mathri.Atan2 Mathri.Atan2.Row FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The small terms on real numbers: `G = g·H`, `T = f0 - fh`. -/
private theorem kmPi_x1 {κ F G a z K Kl R r RK k ph pe pl l y x1 T : ℝ} (κ0 : 0.317 ≤ κ) (κ1 : κ ≤ 1)
    (hF : 1 / 2 ^ 61 ≤ F) (haF : a ≤ 7 * F) (hzF : |z| ≤ 4 * F) (hr : |r| ≤ 1) (hRr : |R * r| ≤ a / 2 ^ 47)
    (hzz : |z + R * r - G| ≤ a / 2 ^ 95) (bK : |K| ≤ 1 / 3) (bKl : |Kl| ≤ 1 / 2 ^ 54)
    (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100) (el : |l - T| ≤ 1.01 / 2 ^ 59 * |F|) (bl : |l| ≤ F / 2 ^ 48)
    (tη : 1 / 2 ^ 1000 ≤ 0.001 / 2 ^ 104 * F)
    (eh : |ph - z * K| ≤ |z * K| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ee : |pe - (z * K + -ph)| ≤ |z * K + -ph| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ep : |pl - (z * Kl + pe)| ≤ |z * Kl + pe| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ey : |y - (pl + l)| ≤ |pl + l| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ek : |RK - R * K| ≤ |R * K| / 2 ^ 52 + 1 / 2 ^ 1000)
    (ex : |x1 - (RK * r + y)| ≤ |RK * r + y| / 2 ^ 52 + 1 / 2 ^ 1000) (hk : k = κ) :
    |x1 - (T + k * G - ph)| ≤ F / 2 ^ 58 ∧ |x1| ≤ F / 2 ^ 40 := by
  subst hk
  have F0 : 0 < F := lt_of_lt_of_le (by positivity) hF
  rw [abs_of_pos F0] at el
  have zK := pm hzF bK
  have d1 : |z * K + -ph| ≤ 1.34 / 2 ^ 52 * F := by
    rw [show z * K + -ph = -(ph - z * K) by ring, abs_neg]; linarith only [eh, zK, tη, F0]
  have zKl := pm hzF bKl
  have b1 : |pe| ≤ 1.35 / 2 ^ 52 * F := by have := abs_le_of_sub ee; linarith only [this, d1, tη, F0]
  have b2 : |z * Kl + pe| ≤ 2.4 / 2 ^ 52 * F := by have := abs_add_le (z * Kl) pe; linarith only [this, zKl, b1, F0]
  have b3 : |pl| ≤ 2.5 / 2 ^ 52 * F := by have := abs_le_of_sub ep; linarith only [this, b2, tη, F0]
  have b4 : |pl + l| ≤ 1.2 / 2 ^ 48 * F := by have := abs_add_le pl l; linarith only [this, b3, bl, F0]
  have b5 : |y| ≤ 1.3 / 2 ^ 48 * F := by have := abs_le_of_sub ey; linarith only [this, b4, tη, F0]
  have c1 : |R * r| ≤ 7 / 2 ^ 47 * F := by linarith only [hRr, haF, F0]
  have c2 : |(RK - R * K) * r| ≤ 2.4 / 2 ^ 99 * F + 1 / 2 ^ 1000 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right ek (abs_nonneg r)
    have h2 : |R * K| * |r| ≤ 7 / 2 ^ 47 * F * (1 / 3) := by
      rw [← abs_mul, show R * K * r = R * r * K by ring]; exact pm c1 bK
    have h3 := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 1 / 2 ^ 1000 by positivity)
    linarith only [h1, h2, h3, F0]
  have c3 : |R * K * r| ≤ 2.4 / 2 ^ 47 * F := by
    rw [show R * K * r = R * r * K by ring]; have := pm c1 bK; linarith only [this, F0]
  have c4 : |RK * r| ≤ 2.5 / 2 ^ 47 * F := by
    rw [show RK * r = (RK - R * K) * r + R * K * r by ring]
    have := abs_add_le ((RK - R * K) * r) (R * K * r); linarith only [this, c2, c3, tη, F0]
  have c5 : |RK * r + y| ≤ 3.5 / 2 ^ 47 * F := by have := abs_add_le (RK * r) y; linarith only [this, c4, b5, F0]
  refine ⟨?_, by have := abs_le_of_sub ex; linarith only [this, c5, tη, F0]⟩
  rw [show x1 - (T + k * G - ph) = (x1 - (RK * r + y)) + (y - (pl + l)) + (pl - (z * Kl + pe)) +
    (pe - (z * K + -ph)) + ((RK - R * K) * r + (-(R * r * Kl)) + (z + R * r) * (K + Kl - k) +
      (k * (z + R * r - G) + (l - T))) by ring]
  have k1 := abs_add4 (x1 - (RK * r + y)) (y - (pl + l)) (pl - (z * Kl + pe)) (pe - (z * K + -ph))
  have k2 := abs_add4 ((RK - R * K) * r) (-(R * r * Kl)) ((z + R * r) * (K + Kl - k)) (k * (z + R * r - G) + (l - T))
  have k3 := abs_add_le (k * (z + R * r - G)) (l - T)
  have k4 := pm (show |k| ≤ 1 by rw [abs_of_nonneg (by linarith only [κ0])]; exact κ1) hzz
  have k5 := pm c1 bKl
  have k6 := pm ((abs_add_le z (R * r)).trans (add_le_add hzF c1)) hK
  rw [abs_neg] at k2
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, k2, k3, k4, k5, k6, ex, ey, ep, ee, c2, c5, b4, b2, d1, el, haF, tη, F0]

/-- **The kernel of `atan2pi`** is faithful in a directed mode. -/
theorem kmPiF_close {F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg (1 / Real.pi) F H A₀ C₀ a b c t C g)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (hq : 1 / 2 ^ 58 ≤ val a / val b)
    (hb1 : 1 / 2 ≤ val b) (hb2 : val b ≤ 1) {W : KcW} (hW : KmPoly W) (hC : val C = C₀) :
    Fin64 (kmPiF W m a b c t C g) ∧ |val (kmPiF W m a b c t C g) - F| ≤ ulp F := by
  have hF := A.F61 hq
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) hF
  have hF7 := A.F4
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  have κ0' : 0.318 ≤ 1 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d4]
  have κ0 : 0.317 ≤ 1 / Real.pi := by linarith only [κ0']
  have κ1 := A.κ1
  obtain ⟨fz, fR, fr, k1, k2, k3, bR, br⟩ := km_quot A m hq hb1 hb2
  obtain ⟨ffh, fl, p1, p2, hf7, hfF, hS, hord⟩ := km_front A m hF
  have hHF := A.HF
  have hH0 := A.H0
  have q0 : 0 < val a / val b := lt_of_lt_of_le (by positivity) hq
  have hb : 0 < val b := by linarith only [hb1]
  have hq2 := A.q2 q0
  have a0 : 0 ≤ val a := A.a0
  have a1 : val a ≤ 1 := A.ab.trans hb2
  have aκ : 1 / Real.pi * val a ≤ 2 * |F| := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [κ0])) hq2
    rw [le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_left hb2 a0; linarith only [this]
  have aF : val a ≤ 7 * |F| := by
    have := mul_le_mul_of_nonneg_right κ0 a0; linarith only [this, aκ, hF0]
  have HF : |H| ≤ 3.2 * |F| := by
    have := mul_le_mul_of_nonneg_right κ0 (abs_nonneg H); linarith only [this, hHF, hF0]
  have tη : 1 / 2 ^ 1000 ≤ 0.001 / 2 ^ 104 * |F| := by
    have h1 := div_le_div_of_nonneg_right hF (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    have h2 : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 104 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 hF0.le
    have h4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 61 / 2 ^ 400 := by norm_num
    linarith only [h1, h3, h4]
  have aH : |val g * H| = |H| := by rw [abs_mul, A.g1, one_mul]
  unfold kmPiF
  dsimp only
  generalize (kmQuot m a b c g).1 = z at *
  generalize (kmQuot m a b c g).2.1 = R at *
  generalize (kmQuot m a b c g).2.2 = r at *
  generalize (kmFront m t C g).1 = fh at *
  generalize (kmFront m t C g).2 = l at *
  have bz := abs_le_of_sub k2
  rw [aH] at bz
  have bz1 : |val z| ≤ 1 := by
    have t : (4.3 : ℝ) / 2 ^ 52 * 0.0387 + 3 / 2 ^ 52 ≤ 0.1 := by norm_num
    linarith only [bz, hH0, a1, t]
  have zF : |val z| ≤ 4 * |F| := by linarith only [bz, HF, aF, hF0]
  have hz8 : |val z - val g * H| ≤ 8 / 2 ^ 52 := by linarith only [k2, hH0, a1]
  have bl : |val l| ≤ 1 := by linarith only [p2, hF7]
  have bK1 : |val (d64 wIPh)| ≤ 1 := bK.trans (by norm_num)
  have bKl1 : |val (d64 wIPl)| ≤ 1 := bKl.trans (by norm_num)
  obtain ⟨fph, eh, bph⟩ := am_mulM m fz fK bz1 bK1 (by norm_num)
  generalize ExecFloat.Binary.mul z (d64 wIPh) m = ph at *
  have bnp : |val (-ph)| ≤ 3 := by rw [val_neg fph, abs_neg]; exact bph.trans (by norm_num)
  obtain ⟨fpe, ee, bpe⟩ := am_fmaM m fz fK (neg_fin fph) bz1 bK1 bnp (by norm_num)
  rw [val_neg fph] at ee
  generalize ExecFloat.Binary.fma z (d64 wIPh) (-ph) m = pe at *
  obtain ⟨fpl, ep, bpl⟩ := am_fmaM m fz fKl fpe bz1 bKl1 bpe (by norm_num)
  generalize ExecFloat.Binary.fma z (d64 wIPl) pe m = pl at *
  obtain ⟨fy, ey, by'⟩ := am_addM m fpl fl bpl bl (by norm_num)
  generalize ExecFloat.Binary.add pl l m = y at *
  obtain ⟨fk, ek, bk⟩ := am_mulM m fR fK bR bK1 (by norm_num)
  generalize ExecFloat.Binary.mul R (d64 wIPh) m = RK at *
  obtain ⟨fx, ex, -⟩ := am_fmaM m fk fr fy bk br by' (by norm_num)
  have el : |val l - (C₀ + val g * (1 / Real.pi * A₀) - val fh)| ≤ 1.01 / 2 ^ 59 * |(|F|)| := by
    rw [abs_abs, show val l - (C₀ + val g * (1 / Real.pi * A₀) - val fh) =
      (val fh + val l - (val g * val t + val C)) + val g * (val t - 1 / Real.pi * A₀) by rw [← hC]; ring]
    have h1 := abs_add_le (val fh + val l - (val g * val t + val C)) (val g * (val t - 1 / Real.pi * A₀))
    have h2 : |val g * (val t - 1 / Real.pi * A₀)| ≤ val t / 2 ^ 60 := by
      rw [abs_mul, A.g1, one_mul]; exact A.et60
    linarith only [h1, h2, p1, hS, A.t0, abs_nonneg C₀, hF0]
  obtain ⟨r1, r2⟩ := kmPi_x1 (G := val g * H) κ0 κ1 hF aF zF br k3 k1 bK bKl hK el p2 tη eh ee ep ey ek ex rfl
  have zK : |val z * val (d64 wIPh)| ≤ |val z| * 0.3184 := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [ipH_word.2, abs_le]; constructor <;> norm_num
  have zκ := mul_le_mul_of_nonneg_right κ0' (abs_nonneg (val z))
  refine km_end A hF hW hm ffh fz fph fx hf7 hfF hord hz8 ?_ ?_ r1 r2
  · have h1 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 1 / Real.pi by linarith only [κ0])
    linarith only [h1, hHF, aκ, hF0]
  · rw [show val ph - 1 / Real.pi * val z = (val ph - val z * val (d64 wIPh)) +
      val z * (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) + -(val z * val (d64 wIPl)) by ring]
    have h1 := abs_add_three (val ph - val z * val (d64 wIPh))
      (val z * (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi)) (-(val z * val (d64 wIPl)))
    rw [abs_neg, abs_mul (val z) (_ - _), abs_mul (val z) (val (d64 wIPl))] at h1
    have h2 := mul_le_mul_of_nonneg_left hK (abs_nonneg (val z))
    have h3 : |val z| * |val (d64 wIPl)| ≤ |val z| * (0.36 / 2 ^ 54 * 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [ipL_word.2, abs_le]; constructor <;> norm_num
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 190 := by norm_num
    linarith only [h1, h2, h3, eh, zK, zκ, t, abs_nonneg (val z)]

end Mathri.Atanpi.F64.AnyMode
