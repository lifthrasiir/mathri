/-
The tail of `log2f_p0` (`Mathri.Log2.l2qTailM`, three FMAs) in any rounding mode `m`: within
`2^-27·|w| + 4η` of `log2 (1 + w)` before its last rounding (`l2qTailM_ok`), so the kernel is within
`0.6·2^-26·|log2 x| + 16η` of `log2 x` (`l2qKerM_spec`), the bound of round-to-nearest
(`Mathri.Log2.l2qKer_spec`) up to the `η` term: the doubled rounding errors are `O(u)`, far below
the approximation error `3/4·2^-27·|w|`.
-/
import Mathri.Log2.F32.AnyMode.Kernel

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- One FMA in the mode `m`: finite, within `2u·|z| + 2η`, and at most `2|z| + 1`. -/
theorem rm_fma (m : Mode) {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b)
    (hc : Fin64 c) (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C)
    (hAB : A * B + C ≤ 2 ^ 64) :
    Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (val a * val b + val c)| ≤
        2 * u * |val a * val b + val c| + 2 * η ∧
      |val (fma64M m a b c)| ≤ 2 * (A * B + C) + 1 := by
  have hp : |val a * val b + val c| ≤ A * B + C := (abs_add_le _ _).trans (add_le_add (pm hA hB) hC)
  obtain ⟨hf, hv⟩ := fmaM_spec m ha hb hc (hp.trans (hAB.trans two64_le))
  have he : |val (fma64M m a b c) - (val a * val b + val c)| ≤
      2 * u * |val a * val b + val c| + 2 * η := by
    rw [hv]; exact roundAtM_err m _
  refine ⟨hf, he, ?_⟩
  have hb' := abs_le_of_sub he
  have h1 : 2 * u * |val a * val b + val c| ≤ A * B + C := by
    have : 2 * u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a * val b + val c)]
  have hη := η_le
  generalize η = E at hb' hη
  linarith

/-- The error of `c1 + w·(c2 + w·c3)` by two FMAs in any mode, on real numbers. -/
theorem l2qPolyM_real {w c1 c2 c3 a2 a1 : ℝ} (hw : |w| ≤ 1 / 256) (hc1 : |c1| ≤ 1443 / 1000)
    (hc2 : |c2| ≤ 73 / 100) (hc3 : |c3| ≤ 49 / 100)
    (e2 : |a2 - (w * c3 + c2)| ≤ 2 * u * |w * c3 + c2| + 2 * η)
    (e1 : |a1 - (w * a2 + c1)| ≤ 2 * u * |w * a2 + c1| + 2 * η) :
    |a1 - (c1 + w * (c2 + w * c3))| ≤ 3 * u + 4 * η ∧ |a1| ≤ 145 / 100 := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  rw [u_eq] at e1 e2 ⊢
  generalize η = E at hη0 hη1 e1 e2 ⊢
  have hw0 := abs_nonneg w
  have b2 : |w * c3 + c2| ≤ 7320 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hc3
    linarith only [this, hc2]
  have hu2 : 2 * (1 / 9007199254740992) * |w * c3 + c2| ≤
      2 * (1 / 9007199254740992) * (7320 / 10000) :=
    mul_le_mul_of_nonneg_left b2 (by norm_num)
  have ha2 : |a2| ≤ 7321 / 10000 := by
    have := abs_le_of_sub e2; linarith only [this, b2, hu2, hη1]
  have b1 : |w * a2 + c1| ≤ 1446 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw ha2
    linarith only [this, hc1]
  have hu1 : 2 * (1 / 9007199254740992) * |w * a2 + c1| ≤
      2 * (1 / 9007199254740992) * (1446 / 1000) :=
    mul_le_mul_of_nonneg_left b1 (by norm_num)
  have hd2 : |w * a2 - w * (w * c3 + c2)| ≤
      1 / 256 * (2 * (1 / 9007199254740992) * (7320 / 10000) + 2 * E) := by
    rw [← mul_sub]
    exact pm hw (by linarith only [e2, hu2])
  constructor
  · have e : a1 - (c1 + w * (c2 + w * c3)) = (a1 - (w * a2 + c1)) + (w * a2 - w * (w * c3 + c2)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith only [e1, hu1, hd2, hη0]
  · have := abs_le_of_sub e1; linarith only [this, b1, hu1, hη1]

/-- **The tail's promise in any mode**: within `2^-27·|w| + 4η` of `log2 (1 + w)`, before the last
rounding. -/
theorem l2qTailM_ok (m : Mode) {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) :
    L2TailOKM (l2qTailM m q1 q2 q3) (1 / 2 ^ 27) := by
  intro w ll hwf hw hlf hll
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨hc1, hc2, hc3⟩ := hI.bnd
  have r1 := cast_abs_le' hc1
  have r2 := cast_abs_le' hc2
  have r3 := cast_abs_le' hc3
  push_cast at r1 r2 r3
  have b1 : |val (f64w q1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
  have b2 : |val (f64w q2)| ≤ 73 / 100 := by rw [v2]; exact r2
  have b3 : |val (f64w q3)| ≤ 49 / 100 := by rw [v3]; exact r3
  obtain ⟨g2, e2, a2⟩ := rm_fma m hwf f3 f2 hw b3 b2 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_fma m hwf g2 f1 hw a2 b1 (by norm_num)
  rw [v1, v2, v3] at *
  obtain ⟨hq, hqa⟩ := l2qPolyM_real hw r1 r2 r3 e2 e1
  set q := fma64M m w (fma64M m w (f64w q3) (f64w q2)) (f64w q1) with hqd
  obtain ⟨gt, et, -⟩ := rm_fma m hwf g1 hlf hw hqa hll (by norm_num)
  have happ := l2qApprox hI hw
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hw0 := abs_nonneg (val w)
  -- `p = w·q`
  have hp : |val w * val q - Real.logb 2 (1 + val w)| ≤ 1 / 2 ^ 27 * |val w| + 4 * η := by
    have e : val w * val q - Real.logb 2 (1 + val w) =
        val w * (val q - ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3))) +
          (val w * ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3)) - Real.logb 2 (1 + val w)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |val w| * |val q - ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3))| ≤
        |val w| * (3 * u) + 1 / 256 * (4 * η) := by
      have := mul_le_mul_of_nonneg_left hq hw0
      have h2 : |val w| * (4 * η) ≤ 1 / 256 * (4 * η) := mul_le_mul_of_nonneg_right hw (by positivity)
      generalize η = E at this h2 ⊢
      calc _ ≤ |val w| * (3 * u + 4 * E) := this
        _ = |val w| * (3 * u) + |val w| * (4 * E) := by ring
        _ ≤ _ := add_le_add_right h2 _
    have hc : 3 * u + (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) ≤ 1 / 2 ^ 27 := by rw [u_eq]; norm_num
    have h3 : |val w| * (3 * u) + (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) * |val w| ≤
        1 / 2 ^ 27 * |val w| := by
      have := mul_le_mul_of_nonneg_right hc hw0
      linarith only [this]
    generalize η = E at h1 hη0 ⊢
    linarith only [h1, h3, happ, hη0]
  refine ⟨gt, ?_, val w * val q, hp, et⟩
  -- `|t| ≤ 1`
  have hb := abs_le_of_sub et
  have hpl : |val w * val q + val ll| ≤ 1 / 128 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hqa
    linarith only [this, hll]
  have hu : 2 * u * |val w * val q + val ll| ≤ 1 * (1 / 128) :=
    mul_le_mul (by rw [u_eq]; norm_num) hpl (abs_nonneg _) (by norm_num)
  have hη2 : 2 * η ≤ 1 / 2 := by generalize η = E at hη1 ⊢; linarith only [hη1]
  exact hb.trans ((add_le_add hpl (add_le_add hu hη2)).trans (by norm_num))

/-- **The kernel of `log2f_p0` in any mode** against `log2 x`: within `0.6·2^-26·|log2 x| + 16η`. -/
theorem l2qKerM_spec (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (l2KerGM m W (l2qTailM m q1 q2 q3) x) ∧
      |val (l2KerGM m W (l2qTailM m q1 q2 q3) x) - Real.logb 2 (F32.val x)| ≤
        6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 16 * η := by
  obtain ⟨hf, hb⟩ := l2KerGM_spec m htab (by norm_num) (by norm_num) (l2qTailM_ok m hI) hx hpos
  refine ⟨hf, hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)⟩
  rw [u_eq]
  split_ifs <;> norm_num

end Mathri.Log2
