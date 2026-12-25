/-
The fast path of `mathri_hypot_cr` with FMA in binary64 (`CR/FastN.lean`), where the sum of the
squares is between `2^-900` and `2^1000`: the arguments are finite (`n_fin`), `d` is within
`2^-100·S` of `S - th²`, `S = x² + y²` (`nD_spec`), and the two slopes are on the two sides of
`1/(2√r2)` (`nY_spec`).
-/
module

public import Mathri.Hypot.F64.CR.FastN
import Mathri.Hypot.F64.CR.FastNReal
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.Rsqrt.F64.CR.FastReal
import Mathri.Rsqrt.F64.P43.Core
import Mathri.F64.FastSum
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt.F64 (fRange fRange_spec)

set_option exponentiation.threshold 2000

/-- `2^1000` with room for the sums below. -/
private theorem big_ok {v : ℝ} (h : |v| ≤ 64 * 2 ^ (1000 : ℤ)) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

/-- In the range every square is finite, and so are the arguments. -/
theorem n_fin {x y : Binary64} (h : fRange (nR x y)) :
    Fin64 x ∧ Fin64 y ∧ Fin64 (x * x) ∧ Fin64 (y * y) := by
  have fr := (fRange_spec h).1
  unfold nR Fin64 ExecFloat.Binary.isFinite at fr
  rw [ExecFloat.Binary.toModel_hAdd] at fr
  have h1 := Model.isFinite_of_isFinite_add fmt_ieee fr
  have h2 := h1.1
  have h3 := h1.2
  rw [ExecFloat.Binary.toModel_hMul] at h2 h3
  exact ⟨(Model.isFinite_of_isFinite_mul fmt_ieee h2).1, (Model.isFinite_of_isFinite_mul fmt_ieee h3).1,
    h1.1, h1.2⟩

/-- The two squares in order. -/
private theorem n_order {x y : Binary64} (f1 : Fin64 (x * x)) (f2 : Fin64 (y * y))
    (h1 : 0 ≤ val (x * x)) (h2 : 0 ≤ val (y * y)) :
    Fin64 (nBig x y) ∧ Fin64 (nSm x y) ∧ val (nBig x y) + val (nSm x y) = val (x * x) + val (y * y) ∧
      0 ≤ val (nSm x y) ∧ val (nSm x y) ≤ val (nBig x y) := by
  unfold nBig nSm
  by_cases h : x * x < y * y
  · simp only [h, ite_true]
    exact ⟨f2, f1, add_comm _ _, h1, ((lt_iff f1 f2).1 h).le⟩
  · simp only [h, ite_false]
    exact ⟨f1, f2, by trivial, h2, not_lt.1 fun hc => h ((lt_iff f1 f2).2 hc)⟩

/-- One rounding, with `2^-53` a numeral. -/
private theorem rnd53 (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + η := by
  have := roundAt_err z; rwa [u_val] at this

/-- The last four operations of `d`: finite, with their errors. -/
private theorem d_ops {E Dx Dy R T : Binary64} (fE : Fin64 E) (fDx : Fin64 Dx) (fDy : Fin64 Dy)
    (fR : Fin64 R) (fT : Fin64 T) (bE : |val E| ≤ 2 * 2 ^ (1000 : ℤ))
    (bx : |val Dx| ≤ 8 * 2 ^ (1000 : ℤ)) (by' : |val Dy| ≤ 8 * 2 ^ (1000 : ℤ))
    (bT : |val T * val T - val R| ≤ 4 * 2 ^ (1000 : ℤ)) :
    Fin64 (E + (Dx + Dy) - ExecFloat.Binary.fma T T (-R)) ∧ ∃ g e ρ : ℝ,
      |g - (val Dx + val Dy)| ≤ 1 / 2 ^ 53 * |val Dx + val Dy| + η ∧
      |e - (val E + g)| ≤ 1 / 2 ^ 53 * |val E + g| + η ∧
      |ρ - (val T * val T - val R)| ≤ 1 / 2 ^ 53 * |val T * val T - val R| + η ∧
      |val (E + (Dx + Dy) - ExecFloat.Binary.fma T T (-R)) - (e - ρ)| ≤
        1 / 2 ^ 53 * |e - ρ| + η := by
  have hη1 : η ≤ 1 := by norm_num [η]
  have hM : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have b1 : |val Dx + val Dy| ≤ 16 * 2 ^ (1000 : ℤ) :=
    (abs_add_le _ _).trans (by linarith only [bx, by'])
  have f1 : Fin64 (Dx + Dy) := add_fin fDx fDy (big_ok (by linarith only [b1, hM]))
  have e1 := rnd53 (val Dx + val Dy)
  rw [← add_val f1] at e1
  have b2 : |val E + val (Dx + Dy)| ≤ 20 * 2 ^ (1000 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    have := abs_le_of_sub e1
    linarith only [this, b1, bE, hη1, hM]
  have f2 : Fin64 (E + (Dx + Dy)) := add_fin fE f1 (big_ok (by linarith only [b2, hM]))
  have e2 := rnd53 (val E + val (Dx + Dy))
  rw [← add_val f2] at e2
  have a3 : val T * val T + val (-R) = val T * val T - val R := by rw [val_neg fR]; ring
  have f3 : Fin64 (ExecFloat.Binary.fma T T (-R)) := fma_fin fT fT (neg_fin fR) (by
    rw [a3]; exact big_ok (by linarith only [bT, hM]))
  have e3 := rnd53 (val T * val T - val R)
  rw [← a3, ← fma_val f3, a3] at e3
  have b4 : |val (E + (Dx + Dy)) - val (ExecFloat.Binary.fma T T (-R))| ≤ 40 * 2 ^ (1000 : ℤ) := by
    refine (abs_sub _ _).trans ?_
    have h1 := abs_le_of_sub e2
    have h2 := abs_le_of_sub e3
    linarith only [h1, h2, b2, bT, hη1, hM]
  have f4 := sub_fin f2 f3 (big_ok (by linarith only [b4, hM]))
  have e4 := rnd53 (val (E + (Dx + Dy)) - val (ExecFloat.Binary.fma T T (-R)))
  rw [← sub_val f4] at e4
  exact ⟨f4, _, _, _, e1, e2, e3, e4⟩

/-- **`r2`, `th` and `d`.** -/
theorem nD_spec {x y : Binary64} (h : fRange (nR x y)) :
    Fin64 (nTh x y) ∧ Fin64 (nD x y) ∧
      val (nTh x y) = Model.roundAt fmt (Real.sqrt (val (nR x y))) ∧
      |val (nR x y) - (val x ^ 2 + val y ^ 2)| ≤ 21 / 10 / 2 ^ 53 * (val x ^ 2 + val y ^ 2) ∧
      |val (nD x y) - (val x ^ 2 + val y ^ 2 - val (nTh x y) * val (nTh x y))| ≤
        (val x ^ 2 + val y ^ 2) / 2 ^ 100 := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  obtain ⟨fx, fy, f1, f2⟩ := n_fin h
  have v1 : val (x * x) = Model.roundAt fmt (val x ^ 2) := by rw [mul_val f1, sq]
  have v2 : val (y * y) = Model.roundAt fmt (val y ^ 2) := by rw [mul_val f2, sq]
  have vr : val (nR x y) = Model.roundAt fmt (val (x * x) + val (y * y)) := add_val fr
  have hA : 0 ≤ val x ^ 2 := sq_nonneg _
  have hB : 0 ≤ val y ^ 2 := sq_nonneg _
  have p1 : 0 ≤ val (x * x) := v1 ▸ rn_ge onGrid_zero hA
  have p2 : 0 ≤ val (y * y) := v2 ▸ rn_ge onGrid_zero hB
  have q1 : val (x * x) ≤ val (nR x y) := vr ▸ rn_ge (onGrid_val f1) (by linarith only [p2])
  have q2 : val (y * y) ≤ val (nR x y) := vr ▸ rn_ge (onGrid_val f2) (by linarith only [p1])
  have e1 := rnd53 (val x ^ 2)
  have e2 := rnd53 (val y ^ 2)
  have e3 := rnd53 (val (x * x) + val (y * y))
  rw [← v1, abs_of_nonneg hA] at e1
  rw [← v2, abs_of_nonneg hB] at e2
  rw [← vr] at e3
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hη1 : η ≤ 1 := by norm_num [η]
  have hηr : η ≤ 1 / 2 ^ 170 * 2 ^ (-900 : ℤ) := by norm_num [η]
  have hM : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  -- the operations of `e`
  obtain ⟨fb, fs, hbs, hs0, hsb⟩ := n_order f1 f2 p1 p2
  have hb2 : val (nBig x y) ≤ 2 ^ (1000 : ℤ) := by
    refine le_trans ?_ r2
    rw [vr, ← hbs]; exact rn_ge (onGrid_val fb) (by linarith only [hs0])
  obtain ⟨f5, v5⟩ := f2s fb fs fr (by rw [vr, hbs]) hs0 (.inl hsb) hb2 (hsb.trans hb2)
  rw [hbs] at v5
  -- the square root
  have hR0 : 0 < val (nR x y) := (two_zpow_pos _).trans_le r1
  have fT : Fin64 (nTh x y) := sqrt_fin fr hR0.le
  have vT : val (nTh x y) = Model.roundAt fmt (Real.sqrt (val (nR x y))) := sqrt_val fr hR0.le
  have hss : Real.sqrt (val (nR x y)) * Real.sqrt (val (nR x y)) = val (nR x y) :=
    Real.mul_self_sqrt hR0.le
  have hs1 : (2 : ℝ) ^ (-450 : ℤ) ≤ Real.sqrt (val (nR x y)) := by
    rw [Real.le_sqrt (two_zpow_pos _).le hR0.le, sq, ← zpow_add₀ (by norm_num)]; exact r1
  have e8 := rnd53 (Real.sqrt (val (nR x y)))
  rw [← vT, abs_of_nonneg (Real.sqrt_nonneg _)] at e8
  -- the bounds of `S`, on opaque powers
  generalize hs : Real.sqrt (val (nR x y)) = s at *
  have hs0' : 0 < s := (two_zpow_pos _).trans_le hs1
  have hηs1 : η ≤ 1 / 2 ^ 160 * s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs1 (by norm_num)); norm_num [η]
  have hηs2 : η * s ≤ 1 / 2 ^ 170 * val (nR x y) := by
    rw [← hss, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left hs1 (by norm_num)))
      hs0'.le
    norm_num [η]
  have hηr' : η ≤ 1 / 2 ^ 170 * val (nR x y) :=
    hηr.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  have e3' := abs_le.1 e3
  rw [abs_of_nonneg (add_nonneg p1 p2)] at e3'
  have hSR : val (nR x y) ≤ 2 * (val x ^ 2 + val y ^ 2) := by
    linarith only [e1'.2, e2'.2, e3'.2, hηr', hR0, hA, hB]
  have hη : η ≤ (val x ^ 2 + val y ^ 2) / 2 ^ 160 := by linarith only [hηr', hSR, hA, hB]
  have hηs : η * s ≤ (val x ^ 2 + val y ^ 2) / 2 ^ 160 := by linarith only [hηs2, hSR, hA, hB]
  have hA2 : val x ^ 2 ≤ 2 * 2 ^ (1000 : ℤ) := by linarith only [e1'.1, q1, r2, hη1, hM, hA]
  have hB2 : val y ^ 2 ≤ 2 * 2 ^ (1000 : ℤ) := by linarith only [e2'.1, q2, r2, hη1, hM, hB]
  -- the errors of the squares
  have a4 : val x * val x + val (-(x * x)) = val x ^ 2 - val (x * x) := by rw [val_neg f1]; ring
  have a5 : val y * val y + val (-(y * y)) = val y ^ 2 - val (y * y) := by rw [val_neg f2]; ring
  have f3 : Fin64 (ExecFloat.Binary.fma x x (-(x * x))) := fma_fin fx fx (neg_fin f1) (by
    rw [a4]; apply big_ok; rw [abs_le]
    constructor <;> linarith only [hA2, hA, p1, q1, r2, hM])
  have f4 : Fin64 (ExecFloat.Binary.fma y y (-(y * y))) := fma_fin fy fy (neg_fin f2) (by
    rw [a5]; apply big_ok; rw [abs_le]
    constructor <;> linarith only [hB2, hB, p2, q2, r2, hM])
  have e4 := rnd53 (val x ^ 2 - val (x * x))
  have e5 := rnd53 (val y ^ 2 - val (y * y))
  rw [← a4, ← fma_val f3, a4] at e4
  rw [← a5, ← fma_val f4, a5] at e5
  have small4 : |val (ExecFloat.Binary.fma x x (-(x * x)))| ≤ 8 * 2 ^ (1000 : ℤ) := by
    have h6 : |val x ^ 2 - val (x * x)| ≤ 3 * 2 ^ (1000 : ℤ) := by
      rw [abs_le]; constructor <;> linarith only [hA2, hA, p1, q1, r2, hM]
    have h7 := abs_le_of_sub e4
    linarith only [h6, h7, hη1, hM]
  have small5 : |val (ExecFloat.Binary.fma y y (-(y * y)))| ≤ 8 * 2 ^ (1000 : ℤ) := by
    have h6 : |val y ^ 2 - val (y * y)| ≤ 3 * 2 ^ (1000 : ℤ) := by
      rw [abs_le]; constructor <;> linarith only [hB2, hB, p2, q2, r2, hM]
    have h7 := abs_le_of_sub e5
    linarith only [h6, h7, hη1, hM]
  -- the residual of the root
  have e8' := abs_le.1 e8
  have bT : |val (nTh x y) * val (nTh x y) - val (nR x y)| ≤ 4 * 2 ^ (1000 : ℤ) := by
    have h1 : 0 ≤ val (nTh x y) := by linarith only [e8'.1, hηs1, hs0']
    have h2 : val (nTh x y) ≤ 2 * s := by linarith only [e8'.2, hηs1, hs0']
    have h3 := mul_le_mul h2 h2 h1 (by linarith only [hs0'])
    have h4 := mul_nonneg h1 h1
    rw [abs_le]
    constructor <;> linarith only [h3, h4, hss, r2, hR0, hM]
  have bE : |val (nSm x y - (nR x y - nBig x y))| ≤ 2 * 2 ^ (1000 : ℤ) := by
    rw [v5, abs_le]; constructor <;> linarith only [p1, p2, q1, q2, r2, hR0]
  obtain ⟨fd, g, e, ρ, g1, g2, g3, g4⟩ := d_ops f5 f3 f4 fr fT bE small4 small5 bT
  rw [v5] at g2
  have := d_err hA hB hη0 hη hs0'.le hss hηs hη1 e1 e2 e3 e4 e5 g1 g2 e8 g3 g4
  exact ⟨fT, fd, vT, this⟩

private theorem const_spec {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := of_decodes h

/-- The seed `w`, near `1/√r`: `v = √r·w`. -/
private theorem nW_spec {r : Binary64} (h : fRange r) :
    Fin64 (nW r) ∧ 0 < val (nW r) ∧
      233 / 250 ≤ Real.sqrt (val r) * val (nW r) * (Real.sqrt (val r) * val (nW r)) ∧
      Real.sqrt (val r) * val (nW r) * (Real.sqrt (val r) * val (nW r)) ≤ 107 / 100 := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  have hr0 : 0 < val r := (two_zpow_pos _).trans_le r1
  -- the seed
  obtain ⟨-, w2, w3⟩ := pos_word fr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans r1)
  have hE := (wordAbs_bounds (ExecFloat.Binary.toNatBits r))
  rw [← w3] at hE
  have hE1 : 23 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits r := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (r1.trans_lt hE.2)
    omega
  have hE2 : ExecFloat.Binary.toNatBits r < 0x7ff0000000000000 := by
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hE.1.trans r2)
    omega
  obtain ⟨fw, s1, s2, s3⟩ := Mathri.Rsqrt.F64.P43.seed_vals _ hE1 hE2
  have hW : nW r = ExecFloat.Binary.ofNatBits (0x5fe6ec85e0000000 - ExecFloat.Binary.toNatBits r / 2) := by
    rw [nW, bits64, Mathri.Rsqrt.F64.P43.seed_word _ (toNatBits_lt64 r) (by omega)]
  rw [← hW] at fw s1 s2 s3
  rw [← w3] at s1 s2
  clear hW hE hE1 hE2 w2 w3
  have hvv : Real.sqrt (val r) * val (nW r) * (Real.sqrt (val r) * val (nW r)) = val r * val (nW r) ^ 2 := by
    have := Real.mul_self_sqrt hr0.le
    linear_combination val (nW r) ^ 2 * this
  rw [hvv]
  exact ⟨fw, s3, s1, s2⟩

/-- `√r` and its reciprocal are far from the ends of the format. -/
private theorem root_ranges {R : ℝ} (r1 : (2 : ℝ) ^ (-900 : ℤ) ≤ R) (r2 : R ≤ 2 ^ (1000 : ℤ)) :
    0 < Real.sqrt R ∧ (2 : ℝ) ^ (-450 : ℤ) ≤ Real.sqrt R ∧ Real.sqrt R ≤ 2 ^ (500 : ℤ) ∧
      (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / Real.sqrt R ∧ 1 / Real.sqrt R ≤ 2 ^ (450 : ℤ) := by
  have hr0 : 0 < R := (two_zpow_pos _).trans_le r1
  have ha0 : 0 < Real.sqrt R := Real.sqrt_pos.2 hr0
  have ha1 : (2 : ℝ) ^ (-450 : ℤ) ≤ Real.sqrt (R) := by
    rw [Real.le_sqrt (two_zpow_pos _).le hr0.le, sq, ← zpow_add₀ (by norm_num)]; exact r1
  have ha2 : Real.sqrt (R) ≤ 2 ^ (500 : ℤ) := by
    rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]; exact r2
  have ia1 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / Real.sqrt R := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le ha0 ha2
  have ia2 : 1 / Real.sqrt R ≤ 2 ^ (450 : ℤ) := by
    rw [show (450 : ℤ) = - -450 by norm_num, zpow_neg _ (-450), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) ha1
  exact ⟨ha0, ha1, ha2, ia1, ia2⟩

private theorem unit_lo {ia z c : ℝ} (ia1 : (2 : ℝ) ^ (-500 : ℤ) ≤ ia) (hc : 1 / 2 ^ 10 ≤ c)
    (hz : z = c * ia) : (2 : ℝ) ^ (-1000 : ℤ) ≤ z := by
  rw [hz]
  refine le_trans ?_ (mul_le_mul hc ia1 (two_zpow_pos _).le (le_trans (by norm_num) hc))
  norm_num

private theorem unit_hi {ia z c : ℝ} (hia : 0 < ia) (ia2 : ia ≤ 2 ^ (450 : ℤ)) (hc : |c| ≤ 2 ^ 10)
    (hz : z = c * ia) : |z| ≤ 2 ^ (1023 : ℤ) := by
  rw [hz, abs_mul, abs_of_pos hia]
  refine (mul_le_mul hc ia2 hia.le (by norm_num)).trans ?_
  norm_num

private theorem rel50 {δ : ℝ} (h : |δ| ≤ Mathri.Rsqrt.F64.U) : |δ| ≤ 1 / 2 ^ 50 :=
  h.trans (by norm_num [Mathri.Rsqrt.F64.U])

/-- The first factor `w·k2` of `y0`. -/
private theorem nY_a {r : Binary64} {v ia : ℝ} (fw : Fin64 (nW r)) (hw : val (nW r) = v * ia)
    (hvl : 1 / 2 ≤ v) (hvh : v ≤ 2) (hia : 0 < ia) (ia1 : (2 : ℝ) ^ (-500 : ℤ) ≤ ia)
    (ia2 : ia ≤ 2 ^ (450 : ℤ)) :
    ∃ e : ℝ, |e| ≤ 1 / 2 ^ 50 ∧ Fin64 (nW r * d64 wK2) ∧
      val (nW r * d64 wK2) = v * (131071 / 524288) * ia * (1 + e) := by
  obtain ⟨fk, vk⟩ := const_spec (w := wK2) (q := 131071 / 524288) (by decide +kernel)
  push_cast at vk
  have z1 : val (nW r) * val (d64 wK2) = v * (131071 / 524288) * ia := by rw [hw, vk]; ring
  have g1 : Fin64 (nW r * d64 wK2) := mul_fin fw fk (unit_hi hia ia2 (by
    rw [abs_le]; constructor <;> linarith only [hvl, hvh]) z1)
  obtain ⟨e1, u1, d1⟩ := Mathri.Rsqrt.F64.rn_rel (unit_lo ia1 (by linarith only [hvl]) z1)
  exact ⟨e1, rel50 d1, g1, by rw [mul_val g1, u1, z1]⟩

/-- The second factor `3 - (r·w)·w` of `y0`. -/
private theorem nY_b {r : Binary64} {v a : ℝ} (fr : Fin64 r) (fw : Fin64 (nW r)) (ha0 : 0 < a)
    (hr : val r = a * a) (hw : val (nW r) = v * (1 / a)) (hvl : 1 / 2 ≤ v) (hvh : v ≤ 2)
    (s1 : 233 / 250 ≤ v * v) (s2 : v * v ≤ 107 / 100)
    (ha1 : (2 : ℝ) ^ (-450 : ℤ) ≤ a) (ha2 : a ≤ 2 ^ (500 : ℤ)) :
    ∃ e2 e3 : ℝ, |e2| ≤ 1 / 2 ^ 50 ∧ |e3| ≤ 1 / 2 ^ 50 ∧
      1 ≤ 3 - v * v * (1 + e2) ∧ 3 - v * v * (1 + e2) ≤ 3 ∧
      Fin64 (ExecFloat.Binary.fma (-(r * nW r)) (nW r) (d64 wThree)) ∧
      val (ExecFloat.Binary.fma (-(r * nW r)) (nW r) (d64 wThree)) =
        (3 - v * v * (1 + e2)) * (1 + e3) := by
  obtain ⟨f3, v3⟩ := const_spec (w := wThree) (q := 3) (by decide +kernel)
  push_cast at v3
  have hv0 : 0 < v := by linarith only [hvl]
  have z2 : val r * val (nW r) = v * a := by rw [hw, hr]; field_simp
  have g2 : Fin64 (r * nW r) := mul_fin fr fw (by
    rw [z2, abs_of_nonneg (mul_nonneg hv0.le ha0.le)]
    refine (mul_le_mul hvh ha2 ha0.le (by norm_num)).trans ?_; norm_num)
  obtain ⟨e2, u2, d2⟩ := Mathri.Rsqrt.F64.rn_rel (z := val r * val (nW r)) (by
    rw [z2]
    refine le_trans ?_ (mul_le_mul hvl ha1 (two_zpow_pos _).le hv0.le); norm_num)
  rw [← mul_val g2, z2] at u2
  have z3 : val (-(r * nW r)) * val (nW r) + val (d64 wThree) = 3 - v * v * (1 + e2) := by
    rw [val_neg g2, u2, hw, v3]; field_simp; ring
  have d2' := abs_le.1 (pm (abs_le.2 ⟨by linarith only [mul_self_nonneg v], s2⟩ :
    |v * v| ≤ 107 / 100) (rel50 d2))
  have k1 : 1 ≤ 3 - v * v * (1 + e2) := by linarith only [d2'.2, s2]
  have k2 : 3 - v * v * (1 + e2) ≤ 3 := by linarith only [d2'.1, s1]
  have g3 : Fin64 (ExecFloat.Binary.fma (-(r * nW r)) (nW r) (d64 wThree)) :=
    fma_fin (neg_fin g2) fw f3 (by
      rw [z3]; apply le_2_1023
      rw [abs_le]; constructor <;> linarith only [k1, k2])
  obtain ⟨e3, u3, d3⟩ := Mathri.Rsqrt.F64.rn_rel (z := 3 - v * v * (1 + e2)) (by
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [this, k1])
  exact ⟨e2, e3, rel50 d2, rel50 d3, k1, k2, g3, by rw [fma_val g3, z3, u3]⟩

/-- The size of the coefficient `c` of `y0 = c/√r`. -/
private theorem nY_c {v e1 e3 K : ℝ} (hvl : 1 / 2 ≤ v) (hvh : v ≤ 2) (d1 : |e1| ≤ 1 / 2 ^ 50)
    (d3 : |e3| ≤ 1 / 2 ^ 50) (k1 : 1 ≤ K) (k2 : K ≤ 3) :
    1 / 32 ≤ v * (131071 / 524288) * (1 + e1) * (K * (1 + e3)) ∧
      v * (131071 / 524288) * (1 + e1) * (K * (1 + e3)) ≤ 4 := by
  have d1' := abs_le.1 d1
  have d3' := abs_le.1 d3
  have p1 : 9 / 10 ≤ 1 + e1 := by linarith only [d1'.1]
  have p2 : 1 + e1 ≤ 9 / 8 := by linarith only [d1'.2]
  have p3 : 1 / 2 ≤ 1 + e3 := by linarith only [d3'.1]
  have p4 : 1 + e3 ≤ 9 / 8 := by linarith only [d3'.2]
  have q1 := mul_le_mul hvl p1 (by norm_num) (by linarith only [hvl])
  have q2 := mul_le_mul hvh p2 (by linarith only [p1]) (by norm_num)
  have q3 := mul_le_mul k1 p3 (by norm_num) (by linarith only [k1])
  have q4 := mul_le_mul k2 p4 (by linarith only [p3]) (by norm_num)
  have m1 : 1 / 16 ≤ v * (131071 / 524288) * (1 + e1) := by linarith only [q1]
  have m2 : v * (131071 / 524288) * (1 + e1) ≤ 1 := by linarith only [q2]
  have n1 := mul_le_mul m1 (show 1 / 2 ≤ K * (1 + e3) by linarith only [q3]) (by norm_num)
    (by linarith only [m1])
  have n2 := mul_le_mul m2 (show K * (1 + e3) ≤ 4 by linarith only [q4]) (by linarith only [q3])
    (by norm_num)
  exact ⟨by linarith only [n1], by linarith only [n2]⟩

/-- **The two slopes**: `2·√r·y0` just below `1` and `2·√r·y1` just above it. -/
theorem nY_spec {r : Binary64} (h : fRange r) :
    Fin64 (nY r) ∧ Fin64 (nY r * d64 wC) ∧
      0 ≤ val (nY r) ∧ val (nY r) * (2 * Real.sqrt (val r)) ≤ 1 - 7 / 1000000 ∧
      1 + 7 / 1000000 ≤ val (nY r * d64 wC) * (2 * Real.sqrt (val r)) ∧
      val (nY r * d64 wC) * (2 * Real.sqrt (val r)) ≤ 2 := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  have hr0 : 0 < val r := (two_zpow_pos _).trans_le r1
  obtain ⟨fw, w0, s1, s2⟩ := nW_spec h
  obtain ⟨ha0, ha1, ha2, ia1, ia2⟩ := root_ranges r1 r2
  have haa : val r = Real.sqrt (val r) * Real.sqrt (val r) := (Real.mul_self_sqrt hr0.le).symm
  generalize Real.sqrt (val r) = a at *
  obtain ⟨v, hv⟩ : ∃ v, v = a * val (nW r) := ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ mul_pos ha0 w0
  rw [← hv] at s1 s2
  have hwv : val (nW r) = v * (1 / a) := by rw [hv]; field_simp
  have hvl : 1 / 2 ≤ v := by nlinarith only [s1, hv0]
  have hvh : v ≤ 2 := by nlinarith only [s2, hv0]
  have hia : 0 < 1 / a := by positivity
  obtain ⟨e1, d1, g1, u1⟩ := nY_a fw hwv hvl hvh hia ia1 ia2
  obtain ⟨e2, e3, d2, d3, k1, k2, g3, u3⟩ := nY_b fr fw ha0 haa hwv hvl hvh s1 s2 ha1 ha2
  obtain ⟨c1, c2⟩ := nY_c hvl hvh d1 d3 k1 k2
  -- `y0`
  obtain ⟨c, hc⟩ : ∃ c, c = v * (131071 / 524288) * (1 + e1) * ((3 - v * v * (1 + e2)) * (1 + e3)) :=
    ⟨_, rfl⟩
  rw [← hc] at c1 c2
  have z4 : val (nW r * d64 wK2) * val (ExecFloat.Binary.fma (-(r * nW r)) (nW r) (d64 wThree)) =
      c * (1 / a) := by rw [u1, u3, hc]; ring
  have g4 : Fin64 (nY r) := mul_fin g1 g3 (unit_hi hia ia2 (by
    rw [abs_le]; constructor <;> linarith only [c1, c2]) z4)
  obtain ⟨e4, u4, d4⟩ := Mathri.Rsqrt.F64.rn_rel (unit_lo ia1 (by linarith only [c1]) z4)
  have u4' : val (nY r) = c * (1 / a) * (1 + e4) := by
    rw [nY, mul_val g4, u4, z4]
  have d4' := abs_le.1 (rel50 d4)
  -- `y1`
  obtain ⟨fC, vC⟩ := const_spec (w := wC) (q := 65655 / 65536) (by decide +kernel)
  push_cast at vC
  have z5 : val (nY r) * val (d64 wC) = c * (1 + e4) * (65655 / 65536) * (1 / a) := by
    rw [u4', vC]; ring
  have c3 := mul_le_mul c1 (show 1 / 2 ≤ 1 + e4 by linarith only [d4'.1]) (by norm_num)
    (by linarith only [c1])
  have c4 := mul_le_mul c2 (show 1 + e4 ≤ 2 by linarith only [d4'.2]) (by linarith only [d4'.1])
    (by norm_num)
  have g5 : Fin64 (nY r * d64 wC) := mul_fin g4 fC (unit_hi hia ia2 (by
    rw [abs_le]; constructor <;> linarith only [c3, c4]) z5)
  obtain ⟨e5, u5, d5⟩ := Mathri.Rsqrt.F64.rn_rel (unit_lo ia1 (by linarith only [c3]) z5)
  rw [← mul_val g5, z5] at u5
  -- the two slopes
  obtain ⟨-, t1, t2, t3⟩ := slope_near hv0 s1 s2 d1 d2 d3 (rel50 d4) (rel50 d5) rfl
  have x0 : val (nY r) * (2 * a) = 131071 / 131072 * ((v * (3 - v * v) / 2 - v * (v * v) / 2 * e2) *
      (1 + e1) * (1 + e3) * (1 + e4)) := by rw [u4', hc]; field_simp; ring
  have x1 : val (nY r * d64 wC) * (2 * a) = val (nY r) * (2 * a) * (65655 / 65536) * (1 + e5) := by
    rw [u5, u4']; ring
  have hn : 0 ≤ val (nY r) := by
    rw [u4']
    exact mul_nonneg (mul_nonneg (by linarith only [c1]) hia.le) (by linarith only [d4'.1])
  rw [x1, x0]
  exact ⟨g4, g5, hn, t1, t2, t3⟩

end Mathri.Hypot.F64
