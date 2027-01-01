/-
The sum of the every-mode kernel `Mathri.Atan2.Row.KerM` is faithful (`km_end`), for `atan2` and `atan2pi`.
-/
module

public import Mathri.Atan2.Row.KerM
public import Mathri.Atan2.Row.KerMPoly
public import Mathri.Atan2.Row.Arg
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.Atan2.F64.P0.RowReal
import Mathri.Atan2.F64.P0.RowSpec
import Mathri.F64.ModeDD
import Mathri.F64.NudgeOut
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- **The sum is faithful**: `ph` near `κ·z`, `x1` the small terms. -/
theorem km_end {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hF : 1 / 2 ^ 61 ≤ |F|) {W : KcW} (hW : KmPoly W) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {fh z ph x1 : Binary64}
    (ffh : Fin64 fh) (fz : Fin64 z) (fph : Fin64 ph) (fx : Fin64 x1) (hf7 : |val fh| ≤ 7)
    (hfF : |val fh| ≤ 5 * |F|)
    (hord : val fh = 0 ∨ (1 / 2 ^ 100 ≤ |val fh| ∧ κ * |H| ≤ 0.99 * |val fh| ∧ |F| ≤ 1.2 * |val fh|))
    (hz : |val z - val g * H| ≤ 8 / 2 ^ 52) (hzκ : κ * |val z - val g * H| ≤ 10.4 / 2 ^ 52 * |F|)
    (hph : |val ph - κ * val z| ≤ 1.01 / 2 ^ 52 * (κ * |val z|) + 1 / 2 ^ 190)
    (hx : |val x1 - (C₀ + val g * (κ * A₀) - val fh + κ * (val g * H) - val ph)| ≤ |F| / 2 ^ 58)
    (hxs : |val x1| ≤ |F| / 2 ^ 40) :
    Fin64 (kmEnd W m fh ph z x1) ∧ |val (kmEnd W m fh ph z x1) - F| ≤ ulp F := by
  have hκ0 : 0 < κ := by linarith only [A.κ0]
  have hκ1 := A.κ1
  have hF7 := A.F4
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) hF
  have hHF := A.HF
  have hH0 := A.H0
  have hHa := abs_nonneg H
  have aH : |val g * H| = |H| := by rw [abs_mul, A.g1, one_mul]
  have tη : 1 / 2 ^ 1000 ≤ |F| / 2 ^ 400 := by
    have := div_le_div_of_nonneg_right hF (show (0 : ℝ) ≤ 2 ^ 400 by positivity)
    exact le_trans (by norm_num) this
  have ta : |F| / 2 ^ 400 ≤ 0.001 / 2 ^ 104 * |F| := by
    have : (1 : ℝ) / 2 ^ 400 ≤ 0.001 / 2 ^ 104 := by norm_num
    have := mul_le_mul_of_nonneg_right this hF0.le; linarith only [this]
  have t190 : (1 : ℝ) / 2 ^ 190 ≤ |F| / 2 ^ 120 := by
    have := div_le_div_of_nonneg_right hF (show (0 : ℝ) ≤ 2 ^ 120 by positivity)
    exact le_trans (by norm_num) this
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hzb := abs_le_of_sub hz
  rw [aH] at hzb
  have hz2 : |val z| ≤ 0.0388 := by
    have t : (8 : ℝ) / 2 ^ 52 ≤ 0.0001 := by norm_num
    linarith only [hzb, hH0, t]
  have hκz : κ * |val z| ≤ κ * |H| + 10.4 / 2 ^ 52 * |F| := by
    have k0 := abs_le_of_sub (le_refl |val z - val g * H|)
    rw [aH] at k0
    have := mul_le_mul_of_nonneg_left k0 hκ0.le
    linarith only [this, hzκ]
  have hκz0 := mul_nonneg hκ0.le (abs_nonneg (val z))
  have hzF : κ * |val z| ≤ 1.0011 * |F| := by linarith only [hκz, hHF, hF0]
  have hpb : |val ph| ≤ κ * |val z| * (1 + 1.01 / 2 ^ 52) + 1 / 2 ^ 190 := by
    have := abs_le_of_sub hph
    rw [abs_mul, abs_of_pos hκ0] at this; linarith only [this]
  have hpF : |val ph| ≤ 1.0012 * |F| := by linarith only [hpb, hzF, t190, hF0]
  have hp1 : |val ph| ≤ 1 / 20 := by
    have k1 := mul_le_mul hκ1 hz2 (abs_nonneg _) (by norm_num)
    have t : (0.0388 : ℝ) * (1 + 1.01 / 2 ^ 52) + 1 / 2 ^ 190 ≤ 1 / 20 := by norm_num
    have k2 := mul_le_mul_of_nonneg_right k1 (show (0 : ℝ) ≤ 1 + 1.01 / 2 ^ 52 by positivity)
    linarith only [hpb, k2, t]
  -- the leading sum
  obtain ⟨fs, es, -⟩ := am_addM m ffh fph hf7 hp1 (by norm_num)
  have vs := (addM_spec m ffh fph (((abs_add_le _ _).trans (add_le_add hf7 hp1)).trans
    (le_trans (by norm_num) big))).2
  have gfs : OnGrid (val fh - val (ExecFloat.Binary.add fh ph m)) := by
    rw [vs]
    rcases hord with h | ⟨h1, h2, h3⟩
    · rw [h, zero_add, roundAtM_of_onGrid m (onGrid_val fph), zero_sub]; exact onGrid_neg (onGrid_val fph)
    · refine f2s_first_onGrid m (onGrid_val ffh) (onGrid_val fph) ?_ (le_trans (by norm_num) h1)
      have t : (1 : ℝ) / 2 ^ 190 ≤ 0.001 * (1 / 2 ^ 100) := by norm_num
      linarith only [t, h1, h2, h3, hpb, hκz, hHF, hF0, abs_nonneg (val fh)]
  have hS := abs_add_le (val fh) (val ph)
  have hSF : |val fh + val ph| ≤ 6.1 * |F| := by linarith only [hS, hfF, hpF, hF0]
  unfold kmEnd
  dsimp only
  generalize ExecFloat.Binary.add fh ph m = s at *
  have bs : |val s| ≤ 8 := by
    have := abs_le_of_sub es
    have t : (7.05 : ℝ) / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 0.5 := by norm_num
    linarith only [this, hS, hf7, hp1, t]
  have ds : |val fh + val ph - val s| ≤ 6.2 / 2 ^ 52 * |F| := by
    rw [abs_sub_comm]; linarith only [es, hSF, tη, ta, hF0]
  have bd : |val fh - val s| ≤ 15 := by have := abs_sub (val fh) (val s); linarith only [this, hf7, bs]
  obtain ⟨fd, vd⟩ := subM_exact m ffh fs (bd.trans (le_trans (by norm_num) big)) gfs
  have bd' : |val (ExecFloat.Binary.sub fh s m)| ≤ 15 := by rw [vd]; exact bd
  obtain ⟨fB, eB, bB⟩ := am_addM m fd fph bd' hp1 (by norm_num)
  rw [vd, show val fh - val s + val ph = val fh + val ph - val s by ring] at eB
  generalize ExecFloat.Binary.add (ExecFloat.Binary.sub fh s m) ph m = B at *
  have hB : |val B| ≤ 6.3 / 2 ^ 52 * |F| := by
    have := abs_le_of_sub eB; linarith only [this, ds, tη, ta, hF0]
  -- the polynomial
  obtain ⟨fS, eS, bS⟩ := am_mulM m fz fz hz2 hz2 (by norm_num)
  obtain ⟨fT, eT, bT⟩ := am_mulM m fph fS hp1 bS (by norm_num)
  obtain ⟨fP, bP, eP⟩ := hW m z fz (by
    have t : (8 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [hzb, hH0, t])
  obtain ⟨hc, hcb, hTF⟩ := kmp_real hκ0.le hF hz2 hzF hph eS eT bP eP
  generalize kmQ W m (ExecFloat.Binary.mul z z m) = P at *
  generalize ExecFloat.Binary.mul ph (ExecFloat.Binary.mul z z m) m = T at *
  have bx : |val x1| ≤ 1 := by linarith only [hxs, hF7]
  obtain ⟨fL1, e1, bL1⟩ := am_fmaM m fT fP fx bT bP bx (by norm_num)
  have kL1 := abs_add_le (val T * val P) (val x1)
  generalize ExecFloat.Binary.fma T P x1 m = L1 at *
  have hL1 : |val L1| ≤ 0.00201 * |F| := by
    have := abs_le_of_sub e1; linarith only [this, kL1, hcb, hxs, tη, ta, hF0]
  -- the size of `s`
  have eF : C₀ + val g * (κ * A₀) + κ * Real.arctan (val g * H) = F := by
    have : Real.arctan (val g * H) = val g * Real.arctan H := by
      have g1 := A.g1
      rcases abs_cases (val g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g1
      · rw [g1, one_mul, one_mul]
      · rw [show val g = -1 by linarith only [g1], neg_one_mul, neg_one_mul, Real.arctan_neg]
    rw [this, A.eF]; ring
  have hpert := kc_pert (z := val z) (H := val g * H) (hz2.trans (by norm_num)) (by rw [aH]; exact hH0.trans (by norm_num))
    (hz.trans (by norm_num))
  have hX : |κ * (Real.arctan (val z) - Real.arctan (val g * H) - (val z - val g * H))| ≤ 0.0417 / 2 ^ 52 * |F| := by
    rw [abs_mul, abs_of_pos hκ0]
    have := mul_le_mul_of_nonneg_left hpert hκ0.le
    linarith only [this, hzκ, hF0]
  -- everything but the nudge
  have base : |val s + val B + val T * val P + val x1 - F| ≤ 0.1555 / 2 ^ 53 * |F| + |F| / 2 ^ 58 := by
    have e : val s + val B + val T * val P + val x1 - F =
        (val B - (val fh + val ph - val s)) + (val T * val P - κ * (Real.arctan (val z) - val z)) +
        (val x1 - (C₀ + val g * (κ * A₀) - val fh + κ * (val g * H) - val ph)) +
        κ * (Real.arctan (val z) - Real.arctan (val g * H) - (val z - val g * H)) := by
      linear_combination eF
    rw [e]
    have k1 := abs_add4 (val B - (val fh + val ph - val s)) (val T * val P - κ * (Real.arctan (val z) - val z))
      (val x1 - (C₀ + val g * (κ * A₀) - val fh + κ * (val g * H) - val ph))
      (κ * (Real.arctan (val z) - Real.arctan (val g * H) - (val z - val g * H)))
    linarith only [k1, eB, ds, hc, hx, hX, tη, ta, hF0]
  have hsF : |val s - F| ≤ 0.0021 * |F| := by
    rw [show val s - F = (val s + val B + val T * val P + val x1 - F) - (val B + val T * val P + val x1) by ring]
    have k1 := abs_sub (val s + val B + val T * val P + val x1 - F) (val B + val T * val P + val x1)
    have k2 := abs_add_three (val B) (val T * val P) (val x1)
    linarith only [k1, k2, base, hB, hcb, hxs, hF0]
  have s0 : 1 / 2 ^ 62 ≤ |val s| := by
    have := abs_sub_abs_le_abs_sub F (val s)
    rw [abs_sub_comm] at this; linarith only [this, hsF, hF]
  have s900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val s| := le_trans (by norm_num) s0
  have s900' : |val s| ≤ 2 ^ (900 : ℤ) := bs.trans (le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hsF2 : |val s| ≤ 1.0021 * |F| := by have := abs_le_of_sub hsF; linarith only [this]
  -- the nudge
  obtain ⟨fN, n1, n2⟩ := nudgeN_spec hm fs s900 s900'
  have aN : |val (nudgeN m s)| ≤ 1.04 / 2 ^ 52 * |F| := by
    have hs : nudgeDir m (val s) = 1 ∨ nudgeDir m (val s) = -1 := by
      unfold nudgeDir; split <;> [simp; simp; (split_ifs <;> simp)]
    rcases hs with e | e <;> rw [e] at n1 n2 <;> rw [abs_le] <;> constructor <;>
      linarith only [n1, n2, hsF2, hF0, abs_nonneg (val s)]
  obtain ⟨fq, vq⟩ : Fin64 (ExecFloat.Binary.ofNatBits wQuarter : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wQuarter : Binary64) = 1 / 4 := by
    have := of_decodes (w := wQuarter) (q := 1 / 4) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
  have bN : |val (nudgeN m s)| ≤ 1 := by
    have t : (1.04 : ℝ) / 2 ^ 52 * 7 ≤ 1 := by norm_num
    linarith only [aN, hF7, t]
  obtain ⟨fM, eM, bM⟩ := am_fmaM m fN fq fB bN (show |val (ExecFloat.Binary.ofNatBits wQuarter : Binary64)| ≤ 1 by
    rw [vq]; norm_num) bB (by norm_num)
  rw [vq] at eM
  generalize ExecFloat.Binary.fma (nudgeN m s) (ExecFloat.Binary.ofNatBits wQuarter) B m = M at *
  have kM : |val (nudgeN m s) * (1 / 4) + val B| ≤ 6.6 / 2 ^ 52 * |F| := by
    have := abs_add_le (val (nudgeN m s) * (1 / 4)) (val B)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
    linarith only [this, aN, hB, hF0]
  have hM : |val M| ≤ 6.7 / 2 ^ 52 * |F| := by
    have := abs_le_of_sub eM; linarith only [this, kM, tη, ta, hF0]
  obtain ⟨fL, eL, -⟩ := am_addM m fL1 fM bL1 bM (by norm_num)
  have kL := abs_add_le (val L1) (val M)
  generalize ExecFloat.Binary.add L1 M m = L at *
  refine nudge_faithful hm fs fL s900 s900' (hsF.trans (by linarith only [hF0])) ?_
  rw [show val s + val L - val (nudgeN m s) / 4 - F = (val L - (val L1 + val M)) +
    (val L1 - (val T * val P + val x1)) + (val M - (val (nudgeN m s) * (1 / 4) + val B)) +
    (val s + val B + val T * val P + val x1 - F) by ring]
  have k1 := abs_add4 (val L - (val L1 + val M)) (val L1 - (val T * val P + val x1))
    (val M - (val (nudgeN m s) * (1 / 4) + val B)) (val s + val B + val T * val P + val x1 - F)
  linarith only [k1, base, eL, e1, eM, kL, kL1, hL1, hM, kM, hcb, hxs, tη, ta, hF0]

end Mathri.Atan2.Row
