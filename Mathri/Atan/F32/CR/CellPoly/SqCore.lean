/-
The last steps of the kernel of `mathri_asinf_cr` and `mathri_acosf_cr` on the square-root
reduction (`Mathri.Atan.asqKerM`) in any mode `m`: with `K = ±1, ±2`, an exact `w` of `[0, 1/4]`,
`Z = √w` and `u` within `eu` of `Z`,

    y = ma(u·(K·w), P(w), ma(K, u, C))

Here ma uses FMA or a separate multiply and add. The product K·u is exact.
With |u| ≤ U ≤ 1, the error relative to K·arcsin Z + C is bounded in absolute value by

    (2 + 2^-50)·2^-52·|K·u + C| + |K|·(1.08·2^-52·U + (21/20)·eu + 2^-56·Z) + 2^-190.

This includes the error of P, either the polynomial or the quotient of two quartics,
and the extra product rounding in the FMA-free kernel.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqRat
public import Mathri.Atan.F64.P0.SqApprox
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats Mathri.Atan.F64.P0.SqData Mathri.Sinh
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

section
variable (nf : Bool) (m : Mode)

/-- `K·w` is exact for `K = ±1, ±2`. -/
theorem asq_kw {K w : Binary64} (fK : Fin64 K) (fw : Fin64 w)
    (hK : val K = 1 ∨ val K = -1 ∨ val K = 2 ∨ val K = -2) (hw : |val w| ≤ 1) :
    Fin64 (mul64M m K w) ∧ val (mul64M m K w) = val K * val w := by
  have hr : |val K * val w| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    have : |val K| ≤ 2 := by rcases hK with h | h | h | h <;> rw [h] <;> norm_num
    calc |val K| * |val w| ≤ 2 * 1 := mul_le_mul this hw (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  refine mulM_exact m fK fw hr ?_
  obtain ⟨n, e, hv, hn, he⟩ := onGrid_val fw
  have hneg : OnGrid (-val w) := ⟨-n, e, by rw [hv]; push_cast; ring, by rwa [abs_neg], he⟩
  rcases hK with h | h | h | h <;> rw [h]
  · rw [one_mul]; exact onGrid_val fw
  · rw [neg_one_mul]; exact hneg
  · exact onGrid_two_mul (onGrid_val fw)
  · rw [show (-2 : ℝ) * val w = 2 * (-val w) by ring]; exact onGrid_two_mul hneg

/-- One rounding in the mode `m`: within `2^-52·|z| + 2^-200`. -/
private theorem asq_r (z : ℝ) :
    |Model.roundAt fmt z m - z| ≤ 1 / 2 ^ 52 * |z| + 1 / 2 ^ 200 := by
  have h := roundAtM_err m z
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num
  rw [hu] at h
  linarith only [h, hη]

private theorem asq_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hr : |val a * val b| ≤ 2 ^ 60) :
    Fin64 (mul64M m a b) ∧
      |val (mul64M m a b) - val a * val b| ≤ 1 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := mulM_spec m fa fb (hr.trans (by norm_num))
  exact ⟨f, by rw [v]; exact asq_r m _⟩

/-- An FMA in the mode `m`: the rounding of the exact result (`Mathri.F64.rm_fma`'s base). -/
theorem asq_fmaSpec {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧
      val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

private theorem asq_fma {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ 60) :
    Fin64 (fma64M m a b c) ∧
      |val (fma64M m a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 52 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  obtain ⟨f, v⟩ := asq_fmaSpec m fa fb fc (hr.trans (by norm_num))
  exact ⟨f, by rw [v]; exact asq_r m _⟩

/-- With a power of two as the multiplier, the product of the
two operands is exact, also when the multiply and add are separate. -/
private theorem asqMA_scale {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ha : val a = 1 ∨ val a = -1 ∨ val a = 2 ∨ val a = -2) (hb : |val b| ≤ 1)
    (hr : |val a * val b + val c| ≤ 2 ^ 60) :
    Fin64 (asqMA nf m a b c) ∧
      |val (asqMA nf m a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 52 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  cases nf
  · exact asq_fma m fa fb fc hr
  obtain ⟨fp, vp⟩ := asq_kw m fa fb ha hb
  obtain ⟨f, v⟩ := addM_spec m fp fc (by rw [vp]; exact hr.trans (by norm_num))
  rw [vp] at v
  refine ⟨f, ?_⟩
  change |val (add64M m (mul64M m a b) c) - _| ≤ _
  rw [v]
  exact asq_r m _

/-- Include one product rounding in the last multiply-add. -/
private theorem asqMA_err {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hp : |val a * val b| ≤ 2 ^ 60) (hr : |val a * val b + val c| ≤ 2 ^ 60) :
    Fin64 (asqMA nf m a b c) ∧
      |val (asqMA nf m a b c) - (val a * val b + val c)| ≤
        1 / 2 ^ 52 * |val a * val b + val c| + 101 / 100 / 2 ^ 52 * |val a * val b| +
          1 / 2 ^ 198 := by
  cases nf
  · obtain ⟨f, e⟩ := asq_fma m fa fb fc hr
    exact ⟨f, e.trans (by linarith only [abs_nonneg (val a * val b)])⟩
  obtain ⟨fp, ep⟩ := asq_mul m fa fb hp
  have e : |val (mul64M m a b) + val c - (val a * val b + val c)| ≤
      1 / 2 ^ 52 * |val a * val b| + 1 / 2 ^ 200 := by
    rw [add_sub_add_right_eq_sub]; exact ep
  have z := abs_le_of_sub e
  obtain ⟨f, v⟩ := addM_spec m fp fc (z.trans (le_trans (b := (2 : ℝ) ^ 64) (by linarith only [hp, hr])
    (by norm_num)))
  refine ⟨f, ?_⟩
  change |val (add64M m (mul64M m a b) c) - _| ≤ _
  rw [v]
  have t := abs_sub_le (Model.roundAt fmt (val (mul64M m a b) + val c) m)
    (val (mul64M m a b) + val c) (val a * val b + val c)
  linarith only [t, e, z, asq_r m (val (mul64M m a b) + val c), abs_nonneg (val a * val b)]

/-- **The last steps**, on `K = ±1, ±2`, `C`, `u` within `eu` of `Z = √w` and an exact `w` of
`[0, 1/4]`. -/
theorem asq_core {K C u w : Binary64} {Z eu U : ℝ} (fK : Fin64 K) (fC : Fin64 C) (fu : Fin64 u)
    (fw : Fin64 w) (hK : val K = 1 ∨ val K = -1 ∨ val K = 2 ∨ val K = -2)
    (hw0 : 0 ≤ val w) (hw1 : val w ≤ 1 / 4) (hZ : Z = √(val w)) (hu : |val u - Z| ≤ eu)
    (hU : |val u| ≤ U) (hU1 : U ≤ 1) (hC : |val C| ≤ 4) :
    Fin64 (asqMA nf m (mul64M m u (mul64M m K w)) (asqApprox nf m w) (asqMA nf m K u C)) ∧
      |val (asqMA nf m (mul64M m u (mul64M m K w)) (asqApprox nf m w) (asqMA nf m K u C)) -
        (val K * Real.arcsin Z + val C)| ≤
        (2 + 1 / 2 ^ 50) / 2 ^ 52 * |val K * val u + val C| +
          |val K| * (108 / 100 / 2 ^ 52 * U + 21 / 20 * eu + Z / 2 ^ 56) + 1 / 2 ^ 190 := by
  set k := val K
  set ww := val w
  set uu := val u
  set cc := val C
  have hk : |k| ≤ 2 := by rcases hK with h | h | h | h <;> rw [h] <;> norm_num
  have hk0 : 0 ≤ |k| := abs_nonneg _
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hU
  have hww : |ww| ≤ 1 / 4 := by rw [abs_of_nonneg hw0]; exact hw1
  have hkU2 : |k| * U ≤ 2 := by nlinarith only [hk, hU1, hU0, hk0]
  -- `K·w`, exact
  obtain ⟨fkw, vkw⟩ := asq_kw m fK fw hK (hww.trans (by norm_num))
  -- `m1 = u·(K·w)`
  have hukw : |uu * (k * ww)| ≤ |k| * U / 4 := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hU (mul_le_mul_of_nonneg_left hww hk0) (by positivity) hU0
    linarith only [this]
  obtain ⟨fm1, em1⟩ := asq_mul m fu fkw (by rw [vkw]; linarith only [hukw, hkU2])
  rw [vkw] at em1
  set m1 := mul64M m u (mul64M m K w)
  have bm1 : |val m1| ≤ |k| * U / 4 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em1; linarith only [this, hukw]
  -- the polynomial
  have ap : Fin64 (asqApprox nf m w) ∧
      |val (asqApprox nf m w) - hb sqP (val w)| ≤ 37 / 10 / 2 ^ 52 := by
    cases nf
    · obtain ⟨f, e⟩ := asqPolyM_err m fw hw0 hw1
      exact ⟨f, e.trans (by norm_num)⟩
    · exact SqRat.eval_err m fw hw0 hw1
  obtain ⟨fP, eP⟩ := ap
  set P := hb sqP ww
  have bP0 : |P| ≤ 19 / 100 := sqP_le hw0 hw1
  have bP : |val (asqApprox nf m w)| ≤ 19 / 100 + 37 / 10 / 2 ^ 52 := by
    have := abs_le_of_sub eP; linarith only [this, bP0]
  -- `c = K·u + C`
  have hkuc : |k * uu + cc| ≤ 6 := by
    have h1 : |k * uu| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hk (hU.trans hU1) (abs_nonneg _) (by norm_num)
      linarith only [this]
    have := abs_add_le (k * uu) cc; linarith only [this, h1, hC]
  obtain ⟨fc, ec⟩ := asqMA_scale nf m fK fu fC hK (hU.trans hU1) (by linarith only [hkuc])
  set c := asqMA nf m K u C
  set V := |k * uu + cc|
  have bc : |val c| ≤ V * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ec; linarith only [this]
  -- the last multiply-add
  have bmP : |val m1 * val (asqApprox nf m w)| ≤ (|k| * U / 4 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200) *
      (19 / 100 + 37 / 10 / 2 ^ 52) := pm bm1 bP
  have hy0 : |val m1 * val (asqApprox nf m w) + val c| ≤
      (|k| * U / 4 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200) * (19 / 100 + 37 / 10 / 2 ^ 52) +
        (V * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (add_le_add bmP bc)
  have hV : V ≤ 6 := hkuc
  obtain ⟨fy, ey⟩ := asqMA_err nf m fm1 fP fc
    (by nlinarith only [bmP, hkU2, hk0, hU0]) (by
    nlinarith only [hy0, hkU2, hV, hk0, hU0])
  refine ⟨fy, ?_⟩
  -- the error terms
  set y := asqMA nf m m1 (asqApprox nf m w) c
  have t1 : |(val m1 - uu * (k * ww)) * val (asqApprox nf m w)| ≤
      (1 / 2 ^ 52 * (|k| * U / 4) + 1 / 2 ^ 200) * (19 / 100 + 37 / 10 / 2 ^ 52) := by
    rw [abs_mul]
    exact mul_le_mul (em1.trans (by linarith only [hukw])) bP (abs_nonneg _) (by positivity)
  have t2 : |uu * (k * ww) * (val (asqApprox nf m w) - P)| ≤ |k| * U / 4 * (37 / 10 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul hukw eP (abs_nonneg _) (by positivity)
  have hwP : |1 + ww * P| ≤ 21 / 20 := by
    have : |ww * P| ≤ 1 / 4 * (19 / 100) := by
      rw [abs_mul]; exact mul_le_mul hww bP0 (abs_nonneg _) (by norm_num)
    have := abs_add_le 1 (ww * P); rw [abs_one] at this; linarith
  have t3 : |k * (uu - Z) * (1 + ww * P)| ≤ |k| * eu * (21 / 20) := by
    rw [abs_mul, abs_mul]
    have heu : 0 ≤ eu := (abs_nonneg _).trans hu
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu hk0) hwP (abs_nonneg _) (by positivity)
  -- the polynomial's accuracy
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact Real.sqrt_nonneg _
  have hZ2 : Z ^ 2 = ww := by rw [hZ]; exact Real.sq_sqrt hw0
  have hZ1 : Z ≤ 1 / 2 := by nlinarith only [hZ0, hZ2, hw1]
  have ha := sq_approx (z := Z) (by rw [abs_of_nonneg hZ0]; exact hZ1)
  rw [abs_of_nonneg hZ0, hZ2] at ha
  have t4 : |k * (Z * (1 + ww * P) - Real.arcsin Z)| ≤ |k| * (11 / 10 / 2 ^ 57 * Z) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hk0
    rw [abs_sub_comm]
    have e : Z * (1 + ww * P) = Z + Z ^ 3 * P := by rw [← hZ2]; ring
    rw [e]; exact ha
  have dec : val y - (k * Real.arcsin Z + cc) =
      (val y - (val m1 * val (asqApprox nf m w) + val c)) +
        (val m1 - uu * (k * ww)) * val (asqApprox nf m w) +
        uu * (k * ww) * (val (asqApprox nf m w) - P) + (val c - (k * uu + cc)) +
        k * (uu - Z) * (1 + ww * P) + k * (Z * (1 + ww * P) - Real.arcsin Z) := by ring
  rw [dec]
  have s1 := abs_add_le (val y - (val m1 * val (asqApprox nf m w) + val c) +
        (val m1 - uu * (k * ww)) * val (asqApprox nf m w) +
        uu * (k * ww) * (val (asqApprox nf m w) - P) + (val c - (k * uu + cc)) +
        k * (uu - Z) * (1 + ww * P)) (k * (Z * (1 + ww * P) - Real.arcsin Z))
  have s2 := abs_add_le (val y - (val m1 * val (asqApprox nf m w) + val c) +
        (val m1 - uu * (k * ww)) * val (asqApprox nf m w) +
        uu * (k * ww) * (val (asqApprox nf m w) - P) + (val c - (k * uu + cc)))
        (k * (uu - Z) * (1 + ww * P))
  have s3 := abs_add_le (val y - (val m1 * val (asqApprox nf m w) + val c) +
        (val m1 - uu * (k * ww)) * val (asqApprox nf m w) +
        uu * (k * ww) * (val (asqApprox nf m w) - P)) (val c - (k * uu + cc))
  have s4 := abs_add_le (val y - (val m1 * val (asqApprox nf m w) + val c) +
        (val m1 - uu * (k * ww)) * val (asqApprox nf m w)) (uu * (k * ww) * (val (asqApprox nf m w) - P))
  have s5 := abs_add_le (val y - (val m1 * val (asqApprox nf m w) + val c))
        ((val m1 - uu * (k * ww)) * val (asqApprox nf m w))
  have hkU : 0 ≤ |k| * U := mul_nonneg hk0 hU0
  have hkZ : 0 ≤ |k| * Z := mul_nonneg hk0 hZ0
  have hkeu : |k| * eu * (21 / 20) = |k| * (21 / 20 * eu) := by ring
  have hkz : |k| * (11 / 10 / 2 ^ 57 * Z) ≤ |k| * (Z / 2 ^ 56) := by
    apply mul_le_mul_of_nonneg_left _ hk0; linarith only [hZ0]
  have expand : |k| * (108 / 100 / 2 ^ 52 * U + 21 / 20 * eu + Z / 2 ^ 56) =
      108 / 100 / 2 ^ 52 * (|k| * U) + |k| * (21 / 20 * eu) + |k| * (Z / 2 ^ 56) := by ring
  rw [expand]
  have ey' : |val y - (val m1 * val (asqApprox nf m w) + val c)| ≤
      1 / 2 ^ 52 * ((|k| * U / 4 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200) * (19 / 100 + 37 / 10 / 2 ^ 52) +
        (V * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200)) +
        101 / 100 / 2 ^ 52 * ((|k| * U / 4 * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 200) *
          (19 / 100 + 37 / 10 / 2 ^ 52)) + 1 / 2 ^ 198 := by
    linarith only [ey, hy0, bmP]
  have hV0 : 0 ≤ V := abs_nonneg _
  linarith only [s1, s2, s3, s4, s5, ey', t1, t2, ec, t3, t4, hkeu, hkz, hkU, hV0]

end

end Mathri.Atan
