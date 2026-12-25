/-
The product and the index of the fast path of `pow_cr` (`Mathri.Pow.F64.Fs`): `th + tl` is within
`6.05·2^-53·|tl| + 2^-68` of `X = y·L` for `|th| < 1012` and `|tl| < 2^-6`, and within `1/501` of the
multiple `n/256` that `v` holds (`fsMul_spec`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
import Mathri.Pow.F64.CR.DdMul
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44)
open Mathri.Pow.F64.Dd (big90 err_rel)

set_option exponentiation.threshold 2000

theorem wSH_spec : Fin64 (d64 wSH44) ∧ val (d64 wSH44) = 26388279066624 := by
  have := of_decodes (w := wSH44) (q := 26388279066624) (by decide +kernel)
  exact_mod_cast this

/-- The multiple of `1/256` in `v = RN(Z + 3·2^43)`. -/
theorem fs_index' {v : Binary64} (fv : Fin64 v) {Z : ℝ}
    (hv : val v = Model.roundAt fmt (Z + 26388279066624)) (hZ : |Z| ≤ 1100) :
    ∃ n : ℤ, val v = 26388279066624 + n / 256 ∧ |Z - n / 256| ≤ 1 / 512 ∧
      (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  have p0 : 0 ≤ Z + 26388279066624 := by linarith only [z1]
  obtain ⟨e, m, hm⟩ := round_near (Z + 26388279066624) 44 (by norm_num)
    (by rw [abs_of_nonneg p0]; norm_num; linarith only [z1])
    (by rw [abs_of_nonneg p0]; norm_num; linarith only [z2])
  rw [← hv] at e hm
  rw [show (44 : ℤ) - 53 = -9 by norm_num, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num] at e
  rw [show (44 : ℤ) - 52 = -8 by norm_num] at hm
  have h8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  have hn : val v = 26388279066624 + ((m - 6755399441055744 : ℤ) : ℝ) / 256 := by
    rw [hm, h8]; push_cast; ring
  have hd : |Z - ((m - 6755399441055744 : ℤ) : ℝ) / 256| ≤ 1 / 512 := by
    rw [hn, abs_sub_comm] at e
    rwa [show Z + 26388279066624 - (26388279066624 + ((m - 6755399441055744 : ℤ) : ℝ) / 256) =
      Z - ((m - 6755399441055744 : ℤ) : ℝ) / 256 by ring] at e
  have hb : |m - 6755399441055744| ≤ 281700 := by
    have a := abs_sub Z (Z - ((m - 6755399441055744 : ℤ) : ℝ) / 256)
    rw [sub_sub_cancel, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at a
    have : |((m - 6755399441055744 : ℤ) : ℝ)| ≤ 281700 := by linarith only [a, hd, hZ]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  refine ⟨_, hn, hd, ?_⟩
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  rw [toNatBits_mod_normal v fv m (-8) hm (by omega) (by omega) (by norm_num)]
  ring

theorem fs_index {v : Binary64} (fv : Fin64 v) {Z : ℝ}
    (hv : val v = Model.roundAt fmt (Z + 26388279066624)) (hZ : |Z| ≤ 1020) :
    ∃ n : ℤ, |n| ≤ 261376 ∧ val v = 26388279066624 + n / 256 ∧ |Z - n / 256| ≤ 1 / 512 ∧
      (ExecFloat.Binary.toNatBits v : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨n, hn, hd, h⟩ := fs_index' fv hv (hZ.trans (by norm_num))
  refine ⟨n, ?_, hn, hd, h⟩
  have a := abs_sub Z (Z - n / 256)
  rw [sub_sub_cancel, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at a
  have : |(n : ℝ)| ≤ 261376 := by linarith only [a, hd, hZ]
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- **The product and the index.** -/
theorem fsMul_spec' {y sh lo m : Binary64} {L R X : ℝ} (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo)
    (fm : Fin64 m) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (s1 : 1 / 2 ^ 62 ≤ |val sh|)
    (s2 : |val sh| ≤ 1101) (hl : |val lo| ≤ |val sh| / 2 ^ 7)
    (hL : |val sh + val lo - L| ≤ 350 / 100 / 2 ^ 53 * R + |val sh| / 2 ^ 80)
    (hR : R ≤ 10 / 7 * |val lo| + |val sh| / 2 ^ 28)
    (hm : |val m - (val sh + val lo)| ≤ 22 / 10000 * |val lo| + |val sh| / 2 ^ 28)
    (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (h1 : |val (y * sh)| < 1090) (h2 : |val (fsTl y sh lo)| < 1 / 64) :
    Fin64 (fsTl y sh lo) ∧ Fin64 (fsV y m) ∧
      |val (y * sh) + val (fsTl y sh lo) - X| ≤
        605 / 100 / 2 ^ 53 * |val (fsTl y sh lo)| + 1 / 2 ^ 68 ∧
      ∃ n : ℤ, val (fsV y m) = 26388279066624 + n / 256 ∧
        |val (y * sh) - n / 256 + val (fsTl y sh lo)| ≤ 1 / 501 ∧
        (ExecFloat.Binary.toNatBits (fsV y m) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  have hy0 := abs_nonneg (val y)
  have hs0 := abs_nonneg (val sh)
  have hl0 := abs_nonneg (val lo)
  -- `th` and its error
  have m1 : |val y * val sh| = |val y| * |val sh| := abs_mul _ _
  have p1 : |val y * val sh| ≤ 2 ^ 64 * 1101 := by rw [m1]; exact mul_le_mul y2 s2 hs0 (by norm_num)
  have p2 : 1 / 2 ^ 70 * (1 / 2 ^ 62) ≤ |val y * val sh| := by
    rw [m1]; exact mul_le_mul y1 s1 (by positivity) hy0
  have fP : Fin64 (y * sh) := mul_fin fy fs (big90 (p1.trans (by norm_num)))
  have vP := mul_val fP
  have eP := err_rel (roundAt_err (val y * val sh)) (le_trans (by norm_num) p2)
  rw [← vP] at eP
  have gP : OnGrid (val y * val sh + val (-(y * sh))) := by
    rw [val_neg fP, vP, ← sub_eq_add_neg, ← neg_sub]
    refine onGrid_neg (mul_err_onGrid (onGrid_val fy) (onGrid_val fs) (Ea := -70) (Eb := -62) ?_ ?_
      (by norm_num))
    · rw [show (2 : ℝ) ^ (-70 : ℤ) = 1 / 2 ^ 70 by norm_num]; exact y1
    · rw [show (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 by norm_num]; exact s1
  have hq := abs_nonneg (val y * val sh)
  have q1 : |val y * val sh| ≤ 1091 := by
    have := abs_sub_abs_le_abs_sub (val y * val sh) (val (y * sh)); rw [abs_sub_comm] at this
    linarith only [this, eP, hq, h1]
  have eD : val y * val sh + val (-(y * sh)) = val y * val sh - val (y * sh) := by rw [val_neg fP]; ring
  have bD : |val y * val sh + val (-(y * sh))| ≤ 1 / 2 ^ 42 := by
    rw [eD, abs_sub_comm]; exact eP.trans (by linarith only [q1])
  have fD := fma_fin fy fs (neg_fin fP) (big90 (bD.trans (by norm_num)))
  have vD := fma_exact fD gP
  rw [← vD] at bD
  rw [eD] at vD
  unfold fsTl at h2 ⊢
  generalize ExecFloat.Binary.fma y sh (-(y * sh)) = td at *
  -- `tl`
  have m2 : |val y * val lo| ≤ |val y * val sh| / 2 ^ 7 := by
    rw [abs_mul, m1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hl hy0
  have bS := abs_add_le (val y * val lo) (val td)
  have fT := fma_fin fy fl fD (big90 (by linarith only [bS, m2, bD, q1]))
  have eT := weaken_η (roundAt_err (val y * val lo + val td))
  rw [← fma_val fT] at eT
  generalize ExecFloat.Binary.fma y lo td = tl at *
  -- `y·lo` against `tl`
  have t0 := abs_nonneg (val tl)
  have w1 : |val y * val lo| ≤ |val tl| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 41 := by
    have a1 := abs_sub_abs_le_abs_sub (val y * val lo + val td) (val tl)
    rw [abs_sub_comm] at a1
    have a2 := abs_sub (val y * val lo + val td) (val td)
    rw [add_sub_cancel_right] at a2
    linarith only [a1, a2, eT, bD, t0, abs_nonneg (val y * val lo + val td)]
  have n1 : |val y| * |val lo| = |val y * val lo| := (abs_mul _ _).symm
  have E : |val (y * sh) + val tl - X| ≤ 605 / 100 / 2 ^ 53 * |val tl| + 1 / 2 ^ 68 := by
    have a1 := mul_le_mul_of_nonneg_left hL hy0
    have a2 := mul_le_mul_of_nonneg_left hR hy0
    rw [← abs_mul] at a1
    rw [mul_add, mul_left_comm, mul_div_assoc', ← m1] at a1
    rw [mul_add, mul_left_comm, n1, mul_div_assoc', ← m1] at a2
    have a3 := abs_add_le (val tl - (val y * val lo + val td)) (val y * (val sh + val lo - L))
    rw [show val tl - (val y * val lo + val td) + val y * (val sh + val lo - L) =
      val (y * sh) + val tl - val y * L by rw [vD]; ring] at a3
    have a4 := abs_sub (val (y * sh) + val tl - val y * L) (X - val y * L)
    rw [sub_sub_sub_cancel_right] at a4
    linarith only [a4, hX, a1, a2, a3, eT, bS, bD, w1, q1, t0]
  -- `v`
  have b1 := mul_le_mul_of_nonneg_left hm hy0
  rw [← abs_mul, mul_add, mul_left_comm, n1, mul_div_assoc', ← m1] at b1
  have b2 : |val y * val m - (val (y * sh) + val tl)| ≤ 40 / 1000000 := by
    have a := abs_sub (val y * (val m - (val sh + val lo))) (val tl - (val y * val lo + val td))
    rw [show val y * (val m - (val sh + val lo)) - (val tl - (val y * val lo + val td)) =
      val y * val m - (val (y * sh) + val tl) by rw [vD]; ring] at a
    linarith only [a, b1, eT, bS, bD, w1, q1, h2, t0]
  have b3 : |val y * val m| ≤ 1100 := by
    have a := abs_le_of_sub b2
    have b := abs_add_le (val (y * sh)) (val tl)
    linarith only [a, b, h1, h2]
  obtain ⟨fS, vS⟩ := wSH_spec
  have fV : Fin64 (fsV y m) := fma_fin fy fm fS (big90 (by
    have := abs_add_le (val y * val m) (val (d64 wSH44))
    rw [vS] at this ⊢
    refine this.trans ((add_le_add b3 (le_refl _)).trans ?_)
    norm_num))
  have vV := fma_val fV
  rw [vS] at vV
  obtain ⟨n, c2, c3, c4⟩ := fs_index' fV vV b3
  refine ⟨fT, fV, E, n, c2, ?_, c4⟩
  have a := abs_sub (val y * val m - n / 256) (val y * val m - (val (y * sh) + val tl))
  rw [show val y * val m - n / 256 - (val y * val m - (val (y * sh) + val tl)) =
    val (y * sh) - n / 256 + val tl by ring] at a
  linarith only [a, b2, c3]

theorem fsMul_spec {y sh lo m : Binary64} {L R X : ℝ} (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo)
    (fm : Fin64 m) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (s1 : 1 / 2 ^ 62 ≤ |val sh|)
    (s2 : |val sh| ≤ 1101) (hl : |val lo| ≤ |val sh| / 2 ^ 7)
    (hL : |val sh + val lo - L| ≤ 350 / 100 / 2 ^ 53 * R + |val sh| / 2 ^ 80)
    (hR : R ≤ 10 / 7 * |val lo| + |val sh| / 2 ^ 28)
    (hm : |val m - (val sh + val lo)| ≤ 22 / 10000 * |val lo| + |val sh| / 2 ^ 28)
    (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (h1 : |val (y * sh)| < 1012) (h2 : |val (fsTl y sh lo)| < 1 / 64) :
    Fin64 (fsTl y sh lo) ∧ Fin64 (fsV y m) ∧
      |val (y * sh) + val (fsTl y sh lo) - X| ≤
        605 / 100 / 2 ^ 53 * |val (fsTl y sh lo)| + 1 / 2 ^ 68 ∧
      ∃ n : ℤ, |n| ≤ 261376 ∧ val (fsV y m) = 26388279066624 + n / 256 ∧
        |val (y * sh) - n / 256 + val (fsTl y sh lo)| ≤ 1 / 501 ∧
        (ExecFloat.Binary.toNatBits (fsV y m) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨a, b, c, n, d, e, f⟩ := fsMul_spec' fy fs fl fm y1 y2 s1 s2 hl hL hR hm hX (h1.trans (by norm_num)) h2
  refine ⟨a, b, c, n, ?_, d, e, f⟩
  have t1 := abs_sub (val (y * sh)) (val (y * sh) - n / 256 + val (fsTl y sh lo))
  have t2 := abs_sub (val (y * sh) - (val (y * sh) - n / 256 + val (fsTl y sh lo))) (-val (fsTl y sh lo))
  rw [show val (y * sh) - (val (y * sh) - n / 256 + val (fsTl y sh lo)) - -val (fsTl y sh lo) = (n : ℝ) / 256 by ring,
    abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at t2
  have : |(n : ℝ)| ≤ 261376 := by linarith only [t1, t2, e, h1, h2]
  rw [← Int.cast_abs] at this; exact_mod_cast this

end Mathri.Pow.F64.Fs
