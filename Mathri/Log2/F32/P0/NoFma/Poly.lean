/-
The tail of the FMA-free variant of `log2f_p0` (`Mathri.Log2.l2nTail`) in any rounding mode `m`
(`l2nTailM`): each FMA of `Mathri.Log2.l2qTailM` split into a product and a sum,

    t = w·(Q1 + w·(Q2 + w·Q3)) + Ll[i]

With the rounding errors of round-to-nearest doubled, it stays within `2^-27·|w| + 4η` of
`log2 (1 + w)` before its last rounding (`l2nTailM_ok`), so the kernel keeps the bound of the FMA
version, `0.6·2^-26·|log2 x| + 16η` (`l2nKerM_spec`).
-/
module

public import Mathri.Log2.F32.AnyMode.Kernel
public import Mathri.Log2.F32.P0.NoFma

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The FMA-free tail in the mode `m`. -/
def l2nTailM (m : Mode) (q1 q2 q3 : Nat) (w ll : Binary64) : Binary64 :=
  add64M m (mul64M m w (add64M m (f64w q1) (mul64M m w (add64M m (f64w q2) (mul64M m w (f64w q3))))))
    ll

/-- The FMA-free kernel's IR in the mode `m` is `l2KerGM m` with the tail `l2nTailM m`. -/
theorem l2nKerIR_evalM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (ux : BitVec 32) (x : Binary32) :
    (l2KerIRG W (l2nTailIR q1 q2 q3)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = l2KerGM m W (l2nTailM m q1 q2 q3) x := by
  simp only [l2KerIRG, l2TabIR, l2nTailIR, Exp.evalM, Env.get]
  rfl

/-- The error of `c1 + w·(c2 + w·c3)` by two products and two sums in any mode, on real numbers. -/
private theorem l2nPolyM_real {w c1 c2 c3 m3 a2 m2 a1 : ℝ} (hw : |w| ≤ 1 / 256)
    (hc1 : |c1| ≤ 1443 / 1000) (hc2 : |c2| ≤ 73 / 100) (hc3 : |c3| ≤ 49 / 100)
    (em3 : |m3 - w * c3| ≤ 2 * u * |w * c3| + 2 * η)
    (ea2 : |a2 - (c2 + m3)| ≤ 2 * u * |c2 + m3| + 2 * η)
    (em2 : |m2 - w * a2| ≤ 2 * u * |w * a2| + 2 * η)
    (ea1 : |a1 - (c1 + m2)| ≤ 2 * u * |c1 + m2| + 2 * η) :
    |a1 - (c1 + w * (c2 + w * c3))| ≤ 3 * u + 6 * η ∧ |a1| ≤ 145 / 100 := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hU : 2 * u = 1 / 4503599627370496 := by rw [u_eq]; norm_num
  rw [hU] at em3 ea2 em2 ea1
  rw [u_eq]
  generalize η = E at hη0 hη1 em3 ea2 em2 ea1 ⊢
  have b3 : |w * c3| ≤ 49 / 100 / 256 := by have := pm hw hc3; linarith only [this]
  have hu3 : 1 / 4503599627370496 * |w * c3| ≤ 1 / 4503599627370496 * (49 / 100 / 256) :=
    mul_le_mul_of_nonneg_left b3 (by norm_num)
  have hm3 : |m3| ≤ 49 / 100 / 256 + 1 / 2 ^ 60 := by
    have := abs_le_of_sub em3; linarith only [this, b3, hu3, hη1]
  have b2 : |c2 + m3| ≤ 7320 / 10000 := (abs_add_le _ _).trans (by linarith only [hc2, hm3])
  have hu2 : 1 / 4503599627370496 * |c2 + m3| ≤ 1 / 4503599627370496 * (7320 / 10000) :=
    mul_le_mul_of_nonneg_left b2 (by norm_num)
  have ha2 : |a2| ≤ 7321 / 10000 := by
    have := abs_le_of_sub ea2; linarith only [this, b2, hu2, hη1]
  have d2 : |a2 - (c2 + w * c3)| ≤
      1 / 4503599627370496 * (7320 / 10000) + 1 / 4503599627370496 * (49 / 100 / 256) + 4 * E := by
    have e : a2 - (c2 + w * c3) = (a2 - (c2 + m3)) + (m3 - w * c3) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ea2, hu2, em3, hu3]
  have b2' : |w * a2| ≤ 7321 / 10000 / 256 := by have := pm hw ha2; linarith only [this]
  have hu2' : 1 / 4503599627370496 * |w * a2| ≤ 1 / 4503599627370496 * (7321 / 10000 / 256) :=
    mul_le_mul_of_nonneg_left b2' (by norm_num)
  have hm2 : |m2| ≤ 7321 / 10000 / 256 + 1 / 2 ^ 60 := by
    have := abs_le_of_sub em2; linarith only [this, b2', hu2', hη1]
  have b1 : |c1 + m2| ≤ 1446 / 1000 := (abs_add_le _ _).trans (by linarith only [hc1, hm2])
  have hu1 : 1 / 4503599627370496 * |c1 + m2| ≤ 1 / 4503599627370496 * (1446 / 1000) :=
    mul_le_mul_of_nonneg_left b1 (by norm_num)
  have hd2 : |w * a2 - w * (c2 + w * c3)| ≤
      1 / 256 * (1 / 4503599627370496 * (7320 / 10000) +
        1 / 4503599627370496 * (49 / 100 / 256) + 4 * E) := by
    rw [← mul_sub]; exact pm hw d2
  constructor
  · have e : a1 - (c1 + w * (c2 + w * c3)) =
        (a1 - (c1 + m2)) + (m2 - w * a2) + (w * a2 - w * (c2 + w * c3)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [ea1, hu1, em2, hu2', hd2, hη0]
  · have := abs_le_of_sub ea1; linarith only [this, b1, hu1, hη1]

/-- **The FMA-free tail's promise in any mode**: within `2^-27·|w| + 4η` of `log2 (1 + w)`, before
the last rounding. -/
private theorem l2nTailM_ok (m : Mode) {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ}
    (hI : L2QInst q1 q2 q3 c1 c2 c3) : L2TailOKM (l2nTailM m q1 q2 q3) (1 / 2 ^ 27) := by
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
  obtain ⟨g3, em3, am3⟩ := rm_mul m hwf f3 hw b3 (by norm_num)
  obtain ⟨g2, ea2, aa2⟩ := rm_add m f2 g3 b2 am3 (by norm_num)
  obtain ⟨g2', em2, am2⟩ := rm_mul m hwf g2 hw aa2 (by norm_num)
  obtain ⟨g1, ea1, aa1⟩ := rm_add m f1 g2' b1 am2 (by norm_num)
  rw [v1, v2, v3] at *
  obtain ⟨hq, hqa⟩ := l2nPolyM_real hw r1 r2 r3 em3 ea2 em2 ea1
  set q := add64M m (f64w q1) (mul64M m w (add64M m (f64w q2) (mul64M m w (f64w q3)))) with hqd
  obtain ⟨gm, em1, -⟩ := rm_mul m hwf g1 hw hqa (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hm1 : |val (mul64M m w q)| ≤ 1 / 128 := by
    have h1 := abs_le_of_sub em1
    have h2 : |val w * val q| ≤ 145 / 100 / 256 := (pm hw hqa).trans (by norm_num)
    have h3 : 2 * u * |val w * val q| ≤ 1 / 2 ^ 30 * (145 / 100 / 256) :=
      mul_le_mul (by rw [u_eq]; norm_num) h2 (abs_nonneg _) (by norm_num)
    have hη2 : 2 * η ≤ 1 / 2 ^ 20 := by linarith only [hη1]
    exact h1.trans ((add_le_add h2 (add_le_add h3 hη2)).trans (by norm_num))
  obtain ⟨gt, et, -⟩ := rm_add m gm hlf hm1 hll (by norm_num)
  have happ := l2qApprox hI hw
  have hw0 := abs_nonneg (val w)
  -- `p = w·q` rounded in `m`
  have hp : |val (mul64M m w q) - Real.logb 2 (1 + val w)| ≤ 1 / 2 ^ 27 * |val w| + 4 * η := by
    have e : val (mul64M m w q) - Real.logb 2 (1 + val w) =
        (val (mul64M m w q) - val w * val q) +
          val w * (val q - ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3))) +
          (val w * ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3)) - Real.logb 2 (1 + val w)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul (val w)]
    have h0 : |val (mul64M m w q) - val w * val q| ≤ 2 * u * (145 / 100 * |val w|) + 2 * η := by
      have : |val w * val q| ≤ 145 / 100 * |val w| := by
        rw [abs_mul]; have := mul_le_mul_of_nonneg_left hqa hw0; linarith only [this]
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * u by positivity)
      generalize 2 * u = U at em1 this ⊢
      generalize η = E at em1 ⊢
      linarith only [em1, this]
    have h1 : |val w| * |val q - ((c1 : ℝ) + val w * ((c2 : ℝ) + val w * c3))| ≤
        |val w| * (3 * u) + 1 / 256 * (6 * η) := by
      have := mul_le_mul_of_nonneg_left hq hw0
      have h2 : |val w| * (6 * η) ≤ 1 / 256 * (6 * η) := mul_le_mul_of_nonneg_right hw (by positivity)
      generalize η = E at this h2 ⊢
      calc _ ≤ |val w| * (3 * u + 6 * E) := this
        _ = |val w| * (3 * u) + |val w| * (6 * E) := by ring
        _ ≤ _ := add_le_add_right h2 _
    have hc : 2 * u * (145 / 100) + 3 * u + (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) ≤ 1 / 2 ^ 27 := by
      rw [u_eq]; norm_num
    have h3 : 2 * u * (145 / 100 * |val w|) + |val w| * (3 * u) +
        (3 / 4 / 2 ^ 27 + 1 / 2 ^ 55) * |val w| ≤ 1 / 2 ^ 27 * |val w| := by
      have := mul_le_mul_of_nonneg_right hc hw0
      linarith only [this]
    generalize η = E at h0 h1 hη0 ⊢
    linarith only [h0, h1, h3, happ, hη0]
  refine ⟨gt, ?_, val (mul64M m w q), hp, et⟩
  -- `|t| ≤ 1`
  have hb := abs_le_of_sub et
  have hpl : |val (mul64M m w q) + val ll| ≤ 1 / 64 :=
    (abs_add_le _ _).trans (by linarith only [hm1, hll])
  have hu : 2 * u * |val (mul64M m w q) + val ll| ≤ 1 * (1 / 64) :=
    mul_le_mul (by rw [u_eq]; norm_num) hpl (abs_nonneg _) (by norm_num)
  have hη2 : 2 * η ≤ 1 / 2 := by linarith only [hη1]
  exact hb.trans ((add_le_add hpl (add_le_add hu hη2)).trans (by norm_num))

/-- **The FMA-free kernel in any mode** against `log2 x`: within `0.6·2^-26·|log2 x| + 16η`, the
bound of the FMA version (`Mathri.Log2.l2qKerM_spec`). -/
theorem l2nKerM_spec (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {q1 q2 q3 : Nat} {c1 c2 c3 : ℚ} (hI : L2QInst q1 q2 q3 c1 c2 c3) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (l2KerGM m W (l2nTailM m q1 q2 q3) x) ∧
      |val (l2KerGM m W (l2nTailM m q1 q2 q3) x) - Real.logb 2 (F32.val x)| ≤
        6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val x)| + 16 * η := by
  obtain ⟨hf, hb⟩ := l2KerGM_spec m htab (by norm_num) (by norm_num) (l2nTailM_ok m hI) hx hpos
  refine ⟨hf, hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)⟩
  rw [u_eq]
  split_ifs <;> norm_num

end Mathri.Log2
