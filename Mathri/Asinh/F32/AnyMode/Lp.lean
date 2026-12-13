/-
`L(u) ≈ log(1 + u)` in any rounding mode (`lpM`), for `2^-13 ≤ u ≤ 2^130`: within `2^-30`
relatively. `1 + u` rounds to `vh ≥ 1` in every mode, so the kernel never takes its subnormal
path; the correction `q = (u - (vh - 1))/vh` is below `2^-49` and only bounded, not used. The
bound needs `u` away from `0`: rounding upward takes `1 + u` to `1 + 2^-52` for a tiny `u`, and the
absolute error of the kernel is then larger than `log(1 + u)` (the programs return `x` below
`2^-12`). `lpM_zero`: `L(0) = 0` exactly.
-/
import Mathri.Asinh.F32.AnyMode.Ker
import Mathri.Asinh.F32.Kernel

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (f64w)

set_option exponentiation.threshold 2000

/-- `log(1 + u) ≥ 2^-14` from `u ≥ 2^-13`. -/
theorem log1p_ge14 {U : ℝ} (hU : 1 / 2 ^ 13 ≤ U) : 1 / 2 ^ 14 ≤ Real.log (1 + U) := by
  have k := log1p_ge (U := 1 / 2 ^ 13) (by norm_num)
  have m := Real.log_le_log (x := 1 + 1 / 2 ^ 13) (by norm_num)
    (show 1 + 1 / 2 ^ 13 ≤ 1 + U by linarith only [hU])
  linarith only [k, m]

set_option maxRecDepth 8000 in
/-- **The front of `L` in any mode**: `vh = 1 + u` rounded, `log vh` within `3·2^-52` of
`log(1 + u)`, and `|q| ≤ 7·2^-52`. -/
theorem lpFrontM (m : Mode) (hD : DivMOK) {u : Binary64} (hu : Fin64 u) (hu0 : 0 ≤ val u)
    (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (Exp2.add64M m (f64w wOne) u) ∧ 1 ≤ val (Exp2.add64M m (f64w wOne) u) ∧
      |Real.log (1 + val u) - Real.log (val (Exp2.add64M m (f64w wOne) u))| ≤ 3 / 2 ^ 52 ∧
      Fin64 (ExecFloat.Binary.div (Exp2.sub64M m u (Exp2.sub64M m (Exp2.add64M m (f64w wOne) u)
        (f64w wOne))) (Exp2.add64M m (f64w wOne) u) m) ∧
      |val (ExecFloat.Binary.div (Exp2.sub64M m u (Exp2.sub64M m (Exp2.add64M m (f64w wOne) u)
        (f64w wOne))) (Exp2.add64M m (f64w wOne) u) m)| ≤ 7 / 2 ^ 52 := by
  obtain ⟨f1, v1⟩ := one_spec
  simp only [Exp2.add64M, Exp2.sub64M]
  set U := val u
  have hS : |val (f64w wOne) + U| ≤ 1 + U := by rw [v1, abs_of_nonneg (by linarith only [hu0])]
  obtain ⟨fvh, evh, -⟩ := addS m f1 hu hS (by linarith only [hu1])
  obtain ⟨-, vvh⟩ := addM_spec m f1 hu (hS.trans (by linarith only [hu1]))
  rw [v1] at evh vvh
  set vh := ExecFloat.Binary.add (f64w wOne) u m
  have hV1 : 1 ≤ val vh := by
    rw [vvh]
    have := Model.roundAt_mono fmt (show (1 : ℝ) ≤ 1 + U by linarith only [hu0]) m
    rwa [roundAtM_of_onGrid m one_onGrid] at this
  have hd1 := abs_le.1 evh
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ (1 + U) / 2 ^ 52 := by
    rw [le_div_iff₀ (by norm_num)]; linarith only [hu0]
  have hδb : |(1 + U) - val vh| ≤ 3 / 2 ^ 52 * val vh := by
    rw [abs_le]; constructor <;> linarith only [hd1.1, hd1.2, hη, hV1]
  have hδa : |(1 + U) - val vh| ≤ 3 / 2 ^ 52 * (1 + U) := by
    rw [abs_le]; constructor <;> linarith only [hd1.1, hd1.2, hη, hu0]
  refine ⟨fvh, hV1, abs_log_sub_le (by linarith only [hu0]) (by linarith only [hV1]) hδa hδb,
    ?_⟩
  -- `t = vh - 1`, `w = u - t`
  obtain ⟨ft, et, -⟩ := subS m fvh f1 (S := val vh) (by
    rw [v1, abs_of_nonneg (by linarith only [hV1])]; linarith only [hV1]) (by
    linarith only [hd1.2, hu1, hη])
  rw [v1] at et
  set t := ExecFloat.Binary.sub vh (f64w wOne) m
  have hUt : |U - val t| ≤ 5 / 2 ^ 52 * val vh := by
    have k : U - val t = -((1 + U) - val vh) * (-1) - (val t - (val vh - 1)) - 0 := by ring
    have hη' : (1 : ℝ) / 2 ^ 1000 ≤ val vh / 2 ^ 52 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hV1]
    rw [abs_le]
    obtain ⟨a1, a2⟩ := abs_le.1 hδb
    obtain ⟨b1, b2⟩ := abs_le.1 et
    constructor <;> linarith only [a1, a2, b1, b2, hη', hV1]
  obtain ⟨fw, ew, -⟩ := subS m hu ft hUt (by linarith only [hd1.2, hu1, hη])
  set w := ExecFloat.Binary.sub u t m
  have hw : |val w| ≤ 6 / 2 ^ 52 * val vh := by
    have := abs_sub_abs_le_abs_sub (val w) (U - val t)
    have hη' : (1 : ℝ) / 2 ^ 1000 ≤ val vh / 2 ^ 104 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hV1]
    linarith only [this, ew, hUt, hη', hV1]
  have hvh0 : 0 < val vh := by linarith only [hV1]
  have hq : |val w / val vh| ≤ 6 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hvh0, div_le_iff₀ hvh0]; exact hw
  obtain ⟨fq, -, bq⟩ := divS m hD fw fvh hvh0.ne' hq (by norm_num)
  exact ⟨fq, by linarith only [bq]⟩

set_option maxRecDepth 8000 in
/-- `vh ≥ 1` is not on the subnormal path of the kernel. -/
theorem not_small {vh : Binary64} (hV1 : 1 ≤ val vh) :
    ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits vh)).toNat < wMinN.toNat := by
  intro hs
  have hw := toNatBits_lt64 vh
  have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits vh)).toNat =
      ExecFloat.Binary.toNatBits vh := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have hm : wMinN.toNat = 2 ^ 52 := rfl
  rw [hn, hm] at hs
  have := abs_val_lt_of_word (x := vh) (by omega)
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 := by norm_num
  have := le_abs_self (val vh)
  linarith

set_option maxRecDepth 8000 in
/-- **`L(u)` in any mode**: within `2^-30·log(1 + u)` of `log(1 + u)` for `2^-13 ≤ u ≤ 2^130`. -/
theorem lpM_spec (m : Mode) (hD : DivMOK) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {u : Binary64} (hu : Fin64 u) (hu0 : 1 / 2 ^ 13 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (lpM m W u) ∧
      |val (lpM m W u) - Real.log (1 + val u)| ≤ Real.log (1 + val u) / 2 ^ 30 := by
  obtain ⟨fvh, hV1, hlg, fq, bq⟩ := lpFrontM m hD hu (by linarith only [hu0]) hu1
  have hF := log1p_ge14 hu0
  unfold lpM
  dsimp only
  simp only [not_small hV1, ↓reduceIte]
  generalize ExecFloat.Binary.div (Exp2.sub64M m u (Exp2.sub64M m (Exp2.add64M m (f64w wOne) u)
    (f64w wOne))) (Exp2.add64M m (f64w wOne) u) m = q at fq bq ⊢
  generalize Exp2.add64M m (f64w wOne) u = vh at fvh hV1 hlg ⊢
  obtain ⟨f1, f2, K1, K2, K3, -⟩ := l64nKerM_spec m hI hP fvh hV1
  generalize l64nKerM m W vh (d64 w1024) = r at f1 f2 K1 K2 K3 ⊢
  obtain ⟨hY0, hYG, hYL⟩ := lp_Y hV1
  have hYb := abs_logb2_le64 fvh (by linarith only [hV1])
  set Y := Real.logb 2 (val vh)
  rw [abs_of_nonneg hY0] at hYb
  obtain ⟨fL, vL⟩ := ln2_spec
  simp only [Exp2.add64M, Exp2.mul64M]
  have hL0 : (0 : ℝ) < 6243314768165359 / 9007199254740992 := by norm_num
  have hL7 : (6243314768165359 / 9007199254740992 : ℝ) ≤ 7 / 10 := by norm_num
  -- the products
  have hP1 : |val r.1 * val (f64w wLn2)| ≤ (Y + 2) * (7 / 10) := by
    rw [vL, abs_mul, abs_of_pos hL0]
    exact mul_le_mul K2 hL7 hL0.le (by linarith only [hY0])
  obtain ⟨fP1, eP1, bP1⟩ := mulS m f1 fL hP1 (by linarith only [hYb])
  have hP2 : |val r.2 * val (f64w wLn2)| ≤ 1 / 64 := by
    rw [vL, abs_mul, abs_of_pos hL0]; nlinarith only [K3, hL7, hL0, abs_nonneg (val r.2)]
  obtain ⟨fP2, eP2, bP2⟩ := mulS m f2 fL hP2 (by norm_num)
  have hs3 : |val (ExecFloat.Binary.mul r.2 (f64w wLn2) m) + val q| ≤ 1 / 32 := by
    have := abs_add_le (val (ExecFloat.Binary.mul r.2 (f64w wLn2) m)) (val q)
    linarith only [this, bP2, bq]
  obtain ⟨fs3, es3, bs3⟩ := addS m fP2 fq hs3 (by norm_num)
  have hSL : |val (ExecFloat.Binary.mul r.1 (f64w wLn2) m) +
      val (ExecFloat.Binary.add (ExecFloat.Binary.mul r.2 (f64w wLn2) m) q m)| ≤
        (Y + 2) * (7 / 10) + 1 / 16 := by
    have := abs_add_le (val (ExecFloat.Binary.mul r.1 (f64w wLn2) m))
      (val (ExecFloat.Binary.add (ExecFloat.Binary.mul r.2 (f64w wLn2) m) q m))
    linarith only [this, bP1, bs3, hYb]
  obtain ⟨fLL, eLL, -⟩ := addS m fP1 fs3 hSL (by linarith only [hYb])
  refine ⟨fLL, ?_⟩
  rw [vL] at eP1 eP2
  obtain ⟨a1, a2⟩ := abs_le.1 eLL
  obtain ⟨b1, b2⟩ := abs_le.1 eP1
  obtain ⟨c1, c2⟩ := abs_le.1 eP2
  obtain ⟨d1, d2⟩ := abs_le.1 es3
  obtain ⟨e1, e2⟩ := abs_le.1 bq
  obtain ⟨g1, g2⟩ := abs_le.1 K1
  obtain ⟨i1, i2⟩ := abs_le.1 hYL
  obtain ⟨j1, j2⟩ := abs_le.1 hlg
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, g1, g2, i1, i2, j1, j2,
    hYG, hF, hY0]

set_option maxRecDepth 8000 in
/-- **`L(0) = 0`** in any mode, exactly. -/
theorem lpM_zero (m : Mode) (hD : DivMOK) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {u : Binary64} (hu : Fin64 u) (hu0 : val u = 0) : Fin64 (lpM m W u) ∧ val (lpM m W u) = 0 := by
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨fL, vL⟩ := ln2_spec
  have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
  have b : ∀ {t : ℝ}, t = 0 ∨ t = 1 → |t| ≤ 2 ^ (1023 : ℤ) := by
    rintro t (h | h) <;> rw [h] <;> norm_num
  obtain ⟨fvh, vvh⟩ := addM_spec m f1 hu (b (by rw [v1, hu0]; norm_num))
  rw [v1, hu0, add_zero, roundAtM_of_onGrid m one_onGrid] at vvh
  obtain ⟨ft, vt⟩ := subM_spec m fvh f1 (b (by rw [vvh, v1]; norm_num))
  rw [vvh, v1, sub_self, g0] at vt
  obtain ⟨fw, vw⟩ := subM_spec m hu ft (b (by rw [hu0, vt]; norm_num))
  rw [hu0, vt, sub_self, g0] at vw
  obtain ⟨fq, vq⟩ := hD m fw fvh (by rw [vvh]; norm_num) (by rw [vw, vvh]; norm_num)
  rw [vw, vvh, zero_div, g0] at vq
  unfold lpM
  dsimp only
  simp only [not_small vvh.ge, ↓reduceIte]
  simp only [Exp2.add64M, Exp2.sub64M] at fvh vvh ft vt fw vw fq vq ⊢
  generalize ExecFloat.Binary.div (ExecFloat.Binary.sub u (ExecFloat.Binary.sub
    (ExecFloat.Binary.add (f64w wOne) u m) (f64w wOne) m) m) (ExecFloat.Binary.add (f64w wOne) u m)
    m = q at fq vq ⊢
  generalize ExecFloat.Binary.add (f64w wOne) u m = vh at fvh vvh ⊢
  obtain ⟨f1', f2', -, -, -, Z⟩ := l64nKerM_spec m hI hP fvh vvh.ge
  obtain ⟨z1, z2⟩ := Z vvh
  generalize l64nKerM m W vh (d64 w1024) = r at f1' f2' z1 z2 ⊢
  simp only [Exp2.mul64M]
  obtain ⟨fP1, vP1⟩ := mulM_spec m f1' fL (b (by rw [z1, zero_mul]; norm_num))
  rw [z1, zero_mul, g0] at vP1
  obtain ⟨fP2, vP2⟩ := mulM_spec m f2' fL (b (by rw [z2, zero_mul]; norm_num))
  rw [z2, zero_mul, g0] at vP2
  obtain ⟨fs3, vs3⟩ := addM_spec m fP2 fq (b (by rw [vP2, vq]; norm_num))
  rw [vP2, vq, add_zero, g0] at vs3
  obtain ⟨fLL, vLL⟩ := addM_spec m fP1 fs3 (b (by rw [vP1, vs3]; norm_num))
  rw [vP1, vs3, add_zero, g0] at vLL
  exact ⟨fLL, vLL⟩

end Mathri.Asinh
