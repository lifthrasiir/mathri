/-
The product and the index of the fast path of `pow_cr` (`Mathri.Pow.F64.Fs`): `th + tl` is within
`6.05·2^-53·|tl| + 2^-68` (without FMA `8.1`, `cM`) of `X = y·L` for `|th| < 1012` and `|tl| < 2^-6`, and within `1/501` of the
multiple `n/256` that `v` holds (`fsMul_spec`).
-/
module

public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.FastLog
import Mathri.Pow.F64.CR.DdMul
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.Bits
import Mathri.F64.TwoProd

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

/-- The error of `th + tl` relatively to `tl`, in units of `2^-53`. -/
noncomputable def cM (nf : Bool) : ℝ := if nf then 810 / 100 else 605 / 100

/-- **The product and the index.** -/
theorem fsMul_spec' (nf : Bool) {y sh lo m : Binary64} {L R X : ℝ} (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo)
    (fm : Fin64 m) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (s1 : 1 / 2 ^ 62 ≤ |val sh|)
    (s2 : |val sh| ≤ 1101) (hl : |val lo| ≤ |val sh| / 2 ^ 7)
    (hL : |val sh + val lo - L| ≤ cL nf / 2 ^ 53 * R + |val sh| / 2 ^ 80)
    (hR : R ≤ 10 / 7 * |val lo| + |val sh| / 2 ^ 28)
    (hm : |val m - (val sh + val lo)| ≤ 22 / 10000 * |val lo| + |val sh| / 2 ^ 28)
    (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (h1 : |val (y * sh)| < 1090) (h2 : |val (fsTl nf y sh lo)| < 1 / 64) :
    Fin64 (fsTl nf y sh lo) ∧ Fin64 (fsV nf y m) ∧
      |val (y * sh) + val (fsTl nf y sh lo) - X| ≤
        cM nf / 2 ^ 53 * |val (fsTl nf y sh lo)| + 1 / 2 ^ 68 ∧
      ∃ n : ℤ, val (fsV nf y m) = 26388279066624 + n / 256 ∧
        |val (y * sh) - n / 256 + val (fsTl nf y sh lo)| ≤ 1 / 501 ∧
        (ExecFloat.Binary.toNatBits (fsV nf y m) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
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
  have tp : Fin64 (pdTP nf y sh (y * sh)) ∧
      val (pdTP nf y sh (y * sh)) = val y * val sh + val (-(y * sh)) := by
    cases nf
    · have fD := fma_fin fy fs (neg_fin fP) (big90 (bD.trans (by norm_num)))
      exact ⟨fD, fma_exact fD gP⟩
    · have z : ∀ {n : ℕ} {k : ℤ}, (n : ℤ) ≤ k → (2 : ℝ) ^ n ≤ 2 ^ k := fun h => by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) h
      have w : ∀ {k : ℤ}, (-484 : ℤ) ≤ k → (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ k :=
        fun h => zpow_le_zpow_right₀ (by norm_num) h
      obtain ⟨-, a, b⟩ := dkP_spec fy fs
        ((w (by norm_num : (-484 : ℤ) ≤ -70)).trans ((le_of_eq (by norm_num)).trans y1)) (y2.trans (z (by norm_num)))
        ((w (by norm_num : (-484 : ℤ) ≤ -62)).trans ((le_of_eq (by norm_num)).trans s1))
        ((s2.trans (by norm_num : (1101 : ℝ) ≤ 2 ^ 11)).trans (z (by norm_num)))
        ((q1.trans (by norm_num : (1091 : ℝ) ≤ 2 ^ 11)).trans (z (by norm_num)))
      exact ⟨a, b.trans eD.symm⟩
  obtain ⟨fD, vD⟩ := tp
  rw [← vD] at bD
  rw [eD] at vD
  unfold fsTl at h2 ⊢
  generalize pdTP nf y sh (y * sh) = td at *
  -- `tl`
  have m2 : |val y * val lo| ≤ |val y * val sh| / 2 ^ 7 := by
    rw [abs_mul, m1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hl hy0
  have bS := abs_add_le (val y * val lo) (val td)
  obtain ⟨fT, eT⟩ := ma_err' nf (C := 1) fy fl fD (m2.trans (div_le_div_of_nonneg_right q1 (by norm_num)))
    (bD.trans (by norm_num)) (by norm_num)
  have xt : xtr nf |val y * val lo| ≤ 1001 / 1000 / 9007199254740992 * |val y * val lo| := by
    unfold xtr; split_ifs
    · exact le_rfl
    · positivity
  generalize ma nf y lo td = tl at *
  -- `y·lo` against `tl`
  have t0 := abs_nonneg (val tl)
  have w1 : |val y * val lo| ≤ |val tl| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 41 := by
    have a1 := abs_sub_abs_le_abs_sub (val y * val lo + val td) (val tl)
    rw [abs_sub_comm] at a1
    have a2 := abs_sub (val y * val lo + val td) (val td)
    rw [add_sub_cancel_right] at a2
    linarith only [a1, a2, eT, xt, bS, bD, t0, abs_nonneg (val y * val lo + val td), abs_nonneg (val y * val lo)]
  have n1 : |val y| * |val lo| = |val y * val lo| := (abs_mul _ _).symm
  have E : |val (y * sh) + val tl - X| ≤ cM nf / 2 ^ 53 * |val tl| + 1 / 2 ^ 68 := by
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
    have n0 := abs_nonneg (val y * val lo)
    cases nf
    · rw [cL, ite_eq_right (by decide)] at a1
      rw [xtr, ite_eq_right (by decide)] at eT
      rw [cM, ite_eq_right (by decide)]
      linarith only [a4, hX, a1, a2, a3, eT, bS, bD, w1, q1, t0]
    · rw [cL, ite_eq_left rfl] at a1
      rw [xtr, ite_eq_left rfl] at eT
      rw [cM, ite_eq_left rfl]
      linarith only [a4, hX, a1, a2, a3, eT, bS, bD, w1, q1, t0]
  -- `v`
  have b1 := mul_le_mul_of_nonneg_left hm hy0
  rw [← abs_mul, mul_add, mul_left_comm, n1, mul_div_assoc', ← m1] at b1
  have b2 : |val y * val m - (val (y * sh) + val tl)| ≤ 40 / 1000000 := by
    have a := abs_sub (val y * (val m - (val sh + val lo))) (val tl - (val y * val lo + val td))
    rw [show val y * (val m - (val sh + val lo)) - (val tl - (val y * val lo + val td)) =
      val y * val m - (val (y * sh) + val tl) by rw [vD]; ring] at a
    linarith only [a, b1, eT, xt, bS, bD, w1, q1, h2, t0]
  have b3 : |val y * val m| ≤ 10999 / 10 := by
    have a := abs_le_of_sub b2
    have b := abs_add_le (val (y * sh)) (val tl)
    linarith only [a, b, h1, h2]
  obtain ⟨fS, vS⟩ := wSH_spec
  have hV : Fin64 (fsV nf y m) ∧ ∃ Z : ℝ, val (fsV nf y m) = Model.roundAt fmt (Z + 26388279066624) ∧
      |Z - val y * val m| ≤ 1 / 2 ^ 40 := by
    have hz : ∀ Z : ℝ, |Z| ≤ 1101 → |Z + val (d64 wSH44)| ≤ 2 ^ 90 := fun Z hZ => by
      have := abs_add_le Z (val (d64 wSH44))
      rw [vS] at this ⊢
      refine this.trans ((add_le_add hZ (le_refl _)).trans ?_)
      norm_num
    cases nf
    · have fV : Fin64 (fsV false y m) := fma_fin fy fm fS (big90 (hz _ (b3.trans (by norm_num))))
      exact ⟨fV, _, by rw [← vS]; exact fma_val fV, by rw [sub_self, abs_zero]; positivity⟩
    · have fp := mul_fin fy fm (big90 (b3.trans (by norm_num)))
      have ep := weaken_η (roundAt_err (val y * val m))
      rw [← mul_val fp] at ep
      have ep' : |val (y * m) - val y * val m| ≤ 1 / 2 ^ 40 := by linarith only [ep, b3]
      have b := abs_le_of_sub ep'
      have fV : Fin64 (fsV true y m) := add_fin fp fS (big90 (hz _ (by linarith only [b, b3])))
      exact ⟨fV, _, by rw [← vS]; exact add_val fV, ep'⟩
  obtain ⟨fV, Z, vV, hZ⟩ := hV
  have b2 : |Z - (val (y * sh) + val tl)| ≤ 41 / 1000000 := by
    have := abs_add_le (Z - val y * val m) (val y * val m - (val (y * sh) + val tl))
    rw [sub_add_sub_cancel] at this
    linarith only [this, hZ, b2]
  obtain ⟨n, c2, c3, c4⟩ := fs_index' fV vV (by have := abs_le_of_sub hZ; linarith only [this, b3])
  refine ⟨fT, fV, E, n, c2, ?_, c4⟩
  have a := abs_sub (Z - n / 256) (Z - (val (y * sh) + val tl))
  rw [show Z - n / 256 - (Z - (val (y * sh) + val tl)) =
    val (y * sh) - n / 256 + val tl by ring] at a
  linarith only [a, b2, c3]

theorem fsMul_spec (nf : Bool) {y sh lo m : Binary64} {L R X : ℝ} (fy : Fin64 y) (fs : Fin64 sh) (fl : Fin64 lo)
    (fm : Fin64 m) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64) (s1 : 1 / 2 ^ 62 ≤ |val sh|)
    (s2 : |val sh| ≤ 1101) (hl : |val lo| ≤ |val sh| / 2 ^ 7)
    (hL : |val sh + val lo - L| ≤ cL nf / 2 ^ 53 * R + |val sh| / 2 ^ 80)
    (hR : R ≤ 10 / 7 * |val lo| + |val sh| / 2 ^ 28)
    (hm : |val m - (val sh + val lo)| ≤ 22 / 10000 * |val lo| + |val sh| / 2 ^ 28)
    (hX : |X - val y * L| ≤ 1 / 2 ^ 90) (h1 : |val (y * sh)| < 1012) (h2 : |val (fsTl nf y sh lo)| < 1 / 64) :
    Fin64 (fsTl nf y sh lo) ∧ Fin64 (fsV nf y m) ∧
      |val (y * sh) + val (fsTl nf y sh lo) - X| ≤
        cM nf / 2 ^ 53 * |val (fsTl nf y sh lo)| + 1 / 2 ^ 68 ∧
      ∃ n : ℤ, |n| ≤ 261376 ∧ val (fsV nf y m) = 26388279066624 + n / 256 ∧
        |val (y * sh) - n / 256 + val (fsTl nf y sh lo)| ≤ 1 / 501 ∧
        (ExecFloat.Binary.toNatBits (fsV nf y m) : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  obtain ⟨a, b, c, n, d, e, f⟩ := fsMul_spec' nf fy fs fl fm y1 y2 s1 s2 hl hL hR hm hX (h1.trans (by norm_num)) h2
  refine ⟨a, b, c, n, ?_, d, e, f⟩
  have t1 := abs_sub (val (y * sh)) (val (y * sh) - n / 256 + val (fsTl nf y sh lo))
  have t2 := abs_sub (val (y * sh) - (val (y * sh) - n / 256 + val (fsTl nf y sh lo))) (-val (fsTl nf y sh lo))
  rw [show val (y * sh) - (val (y * sh) - n / 256 + val (fsTl nf y sh lo)) - -val (fsTl nf y sh lo) = (n : ℝ) / 256 by ring,
    abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at t2
  have : |(n : ℝ)| ≤ 261376 := by linarith only [t1, t2, e, h1, h2]
  rw [← Int.cast_abs] at this; exact_mod_cast this

end Mathri.Pow.F64.Fs
