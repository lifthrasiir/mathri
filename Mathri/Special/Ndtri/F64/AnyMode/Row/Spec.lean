/-
`Mathri.Special.Ndtri.F64.AnyMode.Row.ndRowFn`, what `mathri_ndtri_p3` with FMA runs in the directed modes: `Φ⁻¹` within
8 ulp in every rounding mode, without an axiom.
-/
module

public import Mathri.Special.Ndtri.F64.AnyMode.Row.Model
public import Mathri.Special.Ndtri.F64.AnyMode.NoFma
public import Mathri.Special.Ndtri.Promise
import Mathri.Special.Ndtri.F64.AnyMode.Row.Ker
import Mathri.Special.Erfinv.F64.Row.Prog
import Mathri.Special.Erfinv.F64.Row.Spec
import all Mathri.Special.Erfinv.F64.Row.Spec
import Mathri.Special.Erfinv.F64.Tail
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.Row FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.Ndtri.F64.P3.Gen (wR2 r2_err two_mul_ok ndtri_eq)
open Mathri.Special.Erfinv.F64.Row.Data (T H)

set_option exponentiation.threshold 2000

private theorem huS : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num

/-- The bounds of the product by `RN(√2)`. -/
private theorem num {q r s y U : ℝ} (hU : U = 1 / 2 ^ 53) (hs0 : 1414 / 1000 ≤ s) (hq : |q - s| ≤ U)
    (h : |r - y| ≤ 523 / 100 * U * |y|) : |q * r - s * y| ≤ 595 / 100 * U * (s * |y|) := by
  have U0 : 0 < U := by rw [hU]; positivity
  have U1 : U ≤ 1 / 2 ^ 20 := by rw [hU]; norm_num
  have y0 := abs_nonneg y
  have e : q * r - s * y = q * (r - y) + (q - s) * y := by ring
  have q1 : |q| ≤ s + U := by
    have := abs_sub_abs_le_abs_sub q s
    rw [abs_of_pos (by linarith only [hs0] : 0 < s)] at this; linarith only [this, hq]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a1 := mul_le_mul q1 h (abs_nonneg _) (by linarith only [hs0, U0])
  have a2 := mul_le_mul_of_nonneg_right hq y0
  have uy : 0 ≤ U * |y| := mul_nonneg U0.le y0
  have a3 := mul_le_mul_of_nonneg_right U1 uy
  have a4 := mul_le_mul_of_nonneg_right hs0 uy
  have e1 : (s + U) * (523 / 100 * U * |y|) = 523 / 100 * (s * (U * |y|)) + 523 / 100 * (U * (U * |y|)) := by ring
  have e2 : 595 / 100 * U * (s * |y|) = 595 / 100 * (s * (U * |y|)) := by ring
  rw [e1] at a1
  rw [e2]
  clear e1 e2 e h hq q1
  generalize |q| * |r - y| = A at *
  generalize |q - s| * |y| = B at *
  generalize s * (U * |y|) = C at *
  generalize U * (U * |y|) = E at *
  generalize U * |y| = G at *
  linarith only [a1, a2, a3, a4, uy]

/-- **The product by `RN(√2)`.** -/
private theorem mul_closeM (m : Mode) {r : Binary64} {y : ℝ} (fr : Fin64 r) (hy : |y| ≤ 100) (hy0 : 1 / 2 ^ 60 ≤ |y|)
    (h : |val r - y| ≤ 523 / 100 * u * |y|) :
    Fin64 (mul64M m (f64w wR2) r) ∧ |val (mul64M m (f64w wR2) r) - √2 * y| ≤ 2 ^ (3 : ℤ) * ulp (√2 * y) := by
  obtain ⟨fw, vw⟩ := of_decodes (w := wR2) (q := 6369051672525773 / 4503599627370496) (by decide +kernel)
  have hq := r2_err
  rw [one_mul, ← vw] at hq
  have r0 : (1414 / 1000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r1 : √2 ≤ (15 / 10 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have ez := num huS r0 hq h
  have hY : |√2 * y| = √2 * |y| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have y0 := abs_nonneg y
  have Y1 : √2 * |y| ≤ 15 / 10 * 100 := mul_le_mul r1 hy y0 (by norm_num)
  have Y0 : 1 * (1 / 2 ^ 60) ≤ √2 * |y| := mul_le_mul (by linarith only [r0]) hy0 (by positivity) (by linarith only [r0])
  have g := ulp_ge_u (√2 * y)
  rw [hY] at g
  have pa := abs_sub_abs_le_abs_sub (val (f64w wR2) * val r) (√2 * y)
  rw [hY] at pa
  rw [huS] at ez g
  change |val (f64w wR2) * val r - _| ≤ _ at ez
  obtain ⟨fm, em⟩ := mulM_err m fw fr (by
    change |val (f64w wR2) * val r| ≤ _
    exact le_big20 (by linarith only [pa, ez, Y1]))
  refine ⟨fm, ?_⟩
  rw [huS] at em
  change |val (mul64M m (f64w wR2) r) - val (f64w wR2) * val r| ≤ 2 * (1 / 2 ^ 53) * |val (f64w wR2) * val r| + _ at em
  have e4 := abs_sub_le (val (mul64M m (f64w wR2) r)) (val (f64w wR2) * val r) (√2 * y)
  have hη := η_tiny
  have hη' : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 53 * (1 / 2 ^ 60)) := by norm_num
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  linarith only [em, e4, pa, ez, g, hη, hη', Y0]

private theorem two_valS : Fin64 (f64w 0x4000000000000000) ∧ val (f64w 0x4000000000000000) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem one_valS : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem half_gridS : OnGrid (1 / 2 : ℝ) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩

/-- The kernel on `X = 2x`. -/
private theorem ker_X (m : Mode) {X : Binary64} (fX : Fin64 X) (h0 : 2 ^ (-1022 : ℤ) ≤ val X) (h2 : val X < 2)
    (h1 : val X ≠ 1) : Fin64 (kerFM m T H (sideM m X) (zM m X)) ∧
      |val (kerFM m T H (sideM m X) (zM m X)) - erfInv (val X - 1)| ≤ 523 / 100 * u * |erfInv (val X - 1)| := by
  have hp : 0 < val X := lt_of_lt_of_le (two_zpow_pos _) h0
  obtain ⟨fo, vo⟩ := one_valS
  obtain ⟨ft, vt⟩ := two_valS
  have hw := word_lt fX hp (c := 0x3ff0000000000000) (v := 1) (by norm_num) (by unfold wordAbs; norm_num)
  have hz : zM m X = sub64M m X (f64w wOne64) := by
    unfold zM; refine ite_eq_right fun k => h1 ?_
    have e : X = f64w wOne64 := by
      have := congrArg BitVec.toNat k
      rw [show (bits64 X).toNat = ExecFloat.Binary.toNatBits X from sp64_bits X] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits X, this]; rfl
    rw [e, vo]
  have small : ∀ w : ℝ, 4251 / 1000 * u * w ≤ 523 / 100 * u * |w| := fun w => by
    have a := le_abs_self w
    have b := abs_nonneg w
    have c := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 4251 / 1000 * u)
    have d := mul_nonneg (by positivity : (0 : ℝ) ≤ u) b
    clear hw hz
    generalize u = U at *
    linarith only [c, d]
  have big : ∀ x : ℝ, x ≤ 4 → x ≤ 2 ^ (1023 : ℤ) := fun x hx => le_big20 (hx.trans (by norm_num))
  rw [hz]
  rcases lt_or_ge (val X) (1 / 2) with h | h
  · have hs : sideM m X = X := by unfold sideM; exact ite_eq_left (hw.2 (by linarith only [h]))
    obtain ⟨fz, vz⟩ := subM_spec m fX fo (big _ (by rw [vo, abs_le]; constructor <;> linarith only [hp, h]))
    have hz1 : val (sub64M m X (f64w wOne64)) ≤ -(1 / 2) := by
      change val (ExecFloat.Binary.sub X (f64w wOne64) m) ≤ _
      rw [vz, vo, ← roundAtM_of_onGrid m (onGrid_neg half_gridS)]
      exact Model.roundAt_mono fmt (by linarith only [h]) m
    obtain ⟨f, e⟩ := kerM_tail m fX h0 h fz (by
      change val (sub64M m X (f64w wOne64)) ≠ 0
      intro k; rw [k] at hz1; norm_num at hz1)
    rw [hs]
    refine ⟨f, ?_⟩
    have e' : |val (kerFM m T H X (sub64M m X (f64w wOne64))) -
      (if val (sub64M m X (f64w wOne64)) < 0 then -1 else 1) * erfcInv (val X)| ≤ _ := e
    have hy : -1 * erfcInv (val X) = erfInv (val X - 1) := by
      unfold erfcInv
      rw [show val X - 1 = -(1 - val X) by ring, erfInv_neg (abs_lt.2 ⟨by linarith only [h], by linarith only [hp]⟩)]
      ring
    rw [ite_eq_left (by linarith only [hz1]), hy] at e'
    refine e'.trans ((small _).trans (le_of_eq ?_))
    rw [← hy, neg_one_mul, abs_neg]
  · have gz : OnGrid (val X - val (f64w wOne64)) := by
      have g := onGrid_neg (one_sub_grid (onGrid_val fX) h h2)
      rwa [neg_sub, ← vo] at g
    obtain ⟨fz, vz⟩ := subM_exact m fX fo (big _ (by rw [vo, abs_le]; constructor <;> linarith only [hp, h2])) gz
    rw [vo] at vz
    change Fin64 (sub64M m X (f64w wOne64)) at fz
    change val (sub64M m X (f64w wOne64)) = _ at vz
    generalize sub64M m X (f64w wOne64) = z at *
    rcases le_or_gt (val X) (3 / 2) with h3 | h3
    · have hc : Fin64 (sideM m X) ∧ 1 / 2 ≤ val (sideM m X) := by
        unfold sideM; split_ifs with k
        · exact ⟨fX, h⟩
        · obtain ⟨f, v⟩ := subM_spec m ft fX (big _ (by rw [vt, abs_le]; constructor <;> linarith only [hp, h2]))
          refine ⟨f, ?_⟩
          change _ ≤ val (ExecFloat.Binary.sub (f64w 0x4000000000000000) X m)
          rw [v, vt, ← roundAtM_of_onGrid m half_gridS]
          exact Model.roundAt_mono fmt (by linarith only [h3]) m
      have hz1 : |val z| ≤ 1 / 2 := by rw [vz, abs_le]; constructor <;> linarith only [h, h3]
      have hz0 : 1 / 2 ^ 130 ≤ |val z| := by
        have g := gap (onGrid_val fX) (by rwa [abs_of_pos hp]) 1 (by
          push_cast; intro k; exact h1 (by linarith only [k]))
        push_cast at g
        rw [vz, abs_sub_comm]
        exact le_trans (by norm_num) g
      obtain ⟨f, e⟩ := kerM_cen m hc.1 hc.2 fz hz1 hz0
      rw [vz] at e
      exact ⟨f, e⟩
    · have hs : sideM m X = sub64M m (f64w 0x4000000000000000) X := by
        unfold sideM; exact ite_eq_right (fun k => by linarith only [hw.1 k, h3])
      obtain ⟨fu, vu⟩ := subM_exact m ft fX (big _ (by rw [vt, abs_le]; constructor <;> linarith only [hp, h2]))
        (grid_sub ft fX (by rw [vt]; linarith only [h2]) (by rw [vt]; linarith only [h3]))
      rw [vt] at vu
      change Fin64 (sub64M m (f64w 0x4000000000000000) X) at fu
      change val (sub64M m (f64w 0x4000000000000000) X) = _ at vu
      have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 - val X := by
        have g := gap (onGrid_val fX) (by rwa [abs_of_pos hp]) 2 (by push_cast; linarith only [h2])
        push_cast at g
        rw [abs_of_pos (by linarith only [h2])] at g
        exact min_le.trans g
      obtain ⟨f, e⟩ := kerM_tail m fu (by rw [vu]; exact hlo) (by rw [vu]; linarith only [h3]) fz (by
        rw [vz]; intro k; linarith only [k, h3])
      rw [hs]
      refine ⟨f, ?_⟩
      rw [ite_eq_right (by rw [vz]; linarith only [h3]), one_mul, vu,
        show erfcInv (2 - val X) = erfInv (val X - 1) by unfold erfcInv; congr 1; ring] at e
      exact e.trans (small _)

/-- `+0` at `1/2`. -/
private theorem ndR_half (m : Mode) : ndR m T H (f64w 0x3fe0000000000000) = ExecFloat.Binary.ofNatBits 0 := by
  have h1 : add64M m (f64w 0x3fe0000000000000) (f64w 0x3fe0000000000000) = f64w wOne64 := by
    cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel
  have h2 : zM m (f64w wOne64) = d64 0 := by unfold zM; exact ite_eq_left (by decide +kernel)
  have h3 : isTail (sideM m (f64w wOne64)) = false := by cases m <;> decide +kernel
  unfold ndR kerFM
  rw [h1, h2, h3]
  simp only [Bool.false_eq_true, ite_false]
  cases m <;> apply Configured.Family.toModel_injective <;> decide +kernel

private theorem ndR_close (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x < 1) :
    Fin64 (ndR m T H x) ∧ |val (ndR m T H x) - ndtri (val x)| ≤ 2 ^ (3 : ℤ) * ulp (ndtri (val x)) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  by_cases hh : val x = 1 / 2
  · rw [eq_half fx hh, ndR_half]
    obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    have n0 : ndtri (val (f64w 0x3fe0000000000000 : Binary64)) = 0 := by
      have e := eq_half fx hh
      rw [show val (f64w 0x3fe0000000000000 : Binary64) = 1 / 2 by rw [← hh, e],
        ndtri_eq (by norm_num) (by norm_num)]
      norm_num [erfInv_zero]
    refine ⟨fz, ?_⟩
    rw [vz, n0, Rat.cast_zero, sub_zero, abs_zero]
    exact mul_nonneg (zpow_nonneg (by norm_num) _) ((two_zpow_pos (-1074)).le.trans (ulp64_ge_min _))
  have a1 : |val x| ≤ 1 := by rw [abs_of_pos hp]; exact h1.le
  obtain ⟨fX, vX⟩ := addM_exact m fx fx (by
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_big20 (by linarith only [a1, (by norm_num : (2 : ℝ) ≤ 2 ^ 20)]))
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fx))
  rw [← two_mul] at vX
  change Fin64 (add64M m x x) at fX
  change val (add64M m x x) = _ at vX
  obtain ⟨fr, er⟩ := ker_X m fX (by rw [vX]; linarith only [h0, hp]) (by rw [vX]; linarith only [h1])
    (by rw [vX]; intro k; exact hh (by linarith only [k]))
  rw [vX] at er
  have hb : |2 * val x - 1| < 1 := abs_lt.2 ⟨by linarith only [hp], by linarith only [h1]⟩
  have hy : |erfInv (2 * val x - 1)| ≤ 100 := by
    have := erfcInv_abs_le fX (by rw [vX]; linarith only [hp]) (by rw [vX]; linarith only [h1])
    rw [vX] at this; unfold erfcInv at this
    rw [show 1 - 2 * val x = -(2 * val x - 1) by ring, erfInv_neg hb, abs_neg] at this
    exact this.trans (by norm_num)
  have hy0 : 1 / 2 ^ 60 ≤ |erfInv (2 * val x - 1)| := by
    refine le_trans ?_ (erfInv_ge hb)
    rcases lt_or_ge (2 * val x) (1 / 2) with k | k
    · rw [abs_of_neg (by linarith only [k])]; linarith only [k]
    · have g := gap (x := 2 * val x) (vX ▸ onGrid_val fX) (by rwa [abs_of_pos (by linarith only [hp])]) 1 (by
        push_cast; intro k; exact hh (by linarith only [k]))
      push_cast at g
      rw [abs_sub_comm]
      linarith only [g]
  obtain ⟨f, e⟩ := mul_closeM m fr hy hy0 er
  rw [ndtri_eq hp h1]
  exact ⟨f, e⟩

/-- **`Φ⁻¹` within 8 ulp in every mode**, with what is so elsewhere. -/
theorem ndRow_spec (rest nm : String) (m : Mode) : NdtriSpec64 ((ndRowFn T H ndFn rest nm).runM m) 3 := by
  obtain ⟨hc, h0, h1, h2, h3, h4, h5, h6⟩ := nd_spec m
  have hv : ∀ {x}, posDom 0x3fe0000000000000 x → Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x ∧ val x < 1 := fun k => by
    have := posDom_val (by norm_num) k
    rwa [show wordAbs (2 ^ 52 + 0x3fe0000000000000) = 1 by unfold wordAbs; norm_num] at this
  have hd : ∀ x, ¬ posDom 0x3fe0000000000000 x → (ndRowFn T H ndFn rest nm).runM m x = ndFn.runM m x := fun x k => by
    rw [ndRowFn_runM, ite_eq_right k]
  have lo := two_zpow_pos (-1022)
  refine ⟨fun x fx hx hx2 => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · by_cases k : posDom 0x3fe0000000000000 x
    · rw [ndRowFn_runM, ite_eq_left k]; exact ndR_close m fx (hv k).2.1 hx2
    · rw [hd x k]; exact hc x fx hx hx2
  · by_cases k : posDom 0x3fe0000000000000 x
    · rw [ndRowFn_runM, ite_eq_left k, eq_half fx hx]; exact ndR_half m
    · rw [hd x k]; exact h0 x fx hx
  · rw [hd x fun k => by have := (hv k).2.1; rw [hx] at this; exact absurd lo (not_lt.2 this)]
    exact h1 x fx hx
  · rw [hd x fun k => by have := (hv k).2.2; rw [hx] at this; exact lt_irrefl _ this]
    exact h2 x fx hx
  · rw [hd x fun k => by
      obtain ⟨-, a, b⟩ := hv k
      rcases hx with hx | hx
      · exact lt_asymm hx (lo.trans_le a)
      · exact lt_asymm hx b]
    exact h3 x fx hx
  · rw [hd _ fun k => absurd (hv k).1 (by decide)]; exact h4
  · rw [hd _ fun k => absurd (hv k).1 (by decide)]; exact h5
  · rw [hd x fun k => nan_not_fin hx (hv k).1]; exact h6 x hx

end Mathri.Special.Ndtri.F64.AnyMode.Row
