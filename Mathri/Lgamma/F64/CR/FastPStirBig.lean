/-
`lgFastBig` (`2^52 ≤ x ≤ lgammaTop`) is within `2^-66·log Γ(x)` and does not overflow, `big_spec`.
-/
module

public import Mathri.Log2.F64.CR.AccKernel
public import Mathri.Real.Stirling
public import FloatLib.Numerics.Enclosure.Special.Gamma
public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.F64.CR.TMD
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.FastPStirOps
import Mathri.Lgamma.F64.CR.FastPStirTop
import Mathri.Lgamma.F64.CR.FastPCheck
import Mathri.Lgamma.F64.CR.AccConsts
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Log2 (ln2H3 ln2_mem3)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- The result in units of `2^520`: scaled up, within `2^-66·L` and finite. -/
private theorem big_end {u X L V v : ℝ} {e : Binary64 × Binary64} (e1f : Fin64 e.1)
    (e2f : Fin64 e.2) (ulo : 1 / 2 ^ 468 ≤ u) (uT : u * 2 ^ 520 = X) (hx : 2 ^ 52 ≤ X)
    (xtop : X ≤ 2 ^ 1015) (tot : |val e.1 + val e.2 - V / 2 ^ 520| ≤ u / 2 ^ 75)
    (VL : |V - L| ≤ 1 / 2 ^ 18) (Llo : 34 * X ≤ L)
    (Lmax : L ≤ (2 ^ 62 - 2 ^ 9) * 2 ^ 962 - 2 ^ 961) (e2b : |val e.2| ≤ u / 2 ^ 40)
    (ev : val e.1 = Model.roundAt fmt v) (vb' : |v - V / 2 ^ 520| ≤ u / 2 ^ 74) :
    Fin64 (e.1 * fw 0x6070000000000000) ∧ Fin64 (e.2 * fw 0x6070000000000000) ∧
      |val (e.1 * fw 0x6070000000000000) + val (e.2 * fw 0x6070000000000000) - L| ≤
        L / 2 ^ 66 := by
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) ulo
  have x0 : 0 < X := lt_of_lt_of_le (by positivity) hx
  have L0 : 0 < L := lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 34) x0) Llo
  have small : (1 : ℝ) / 2 ^ 18 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  obtain ⟨-, -, c2, d2, -⟩ := const_ok
  set W : ℝ := val e.1 + val e.2 with hW
  set T : ℝ := 2 ^ 520 with hT
  have T0 : 0 < T := by rw [hT]; positivity
  have totL : |W * T - L| ≤ X / 2 ^ 75 + 1 / 2 ^ 18 := by
    have tot' : |W - V / 2 ^ 520| ≤ u / 2 ^ 75 := tot.trans
      (div_le_div_of_nonneg_left u0.le (by positivity) (pow_le_pow_right₀ (by norm_num)
          (by norm_num)))
    have h := mul_le_mul_of_nonneg_right tot' T0.le
    rw [show |W - V / 2 ^ 520| * T = |(W - V / 2 ^ 520) * T| by rw [abs_mul, abs_of_pos T0]] at h
    have e1 : (W - V / 2 ^ 520) * T = W * T - V := by
      rw [← hT]; field_simp
    have e2 : u / 2 ^ 75 * T = X / 2 ^ 75 := by rw [← uT]; ring
    rw [e1, e2] at h
    exact (abs_sub_le _ V _).trans (add_le_add h VL)
  have bound : |W * T - L| ≤ L / 2 ^ 70 := by
    refine totL.trans ?_
    have a' := div_le_div_of_nonneg_right Llo (show (0 : ℝ) ≤ 2 ^ 70 by positivity)
    have b : X / 2 ^ 75 + 1 / 2 ^ 18 ≤ 34 * X / 2 ^ 70 := by
      have c : (1 : ℝ) / 2 ^ 75 ≤ 33 / 2 ^ 70 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c x0.le
      have d' : (1 : ℝ) / 2 ^ 18 ≤ X / 2 ^ 70 := by
        have k : (1 : ℝ) / 2 ^ 18 = 2 ^ 52 / 2 ^ 70 := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
        rw [k]; exact div_le_div_of_nonneg_right hx (by positivity)
      linarith only [c', d']
    exact b.trans a'
  -- the scaled words
  have Sw := word_val c2
  have Sv : val (fw 0x6070000000000000) = T := by rw [Sw.2, d2, hT]; push_cast; rfl
  -- finiteness of the high part
  set g : ℝ := ((2 ^ 53 - 1 : ℤ) : ℝ) * 2 ^ (451 : ℤ) with hg
  have gg : OnGrid g := onGrid_of_int_le _ _ (by norm_num) (by norm_num)
  have gT : g * T = (2 ^ 62 - 2 ^ 9) * 2 ^ 962 := by
    have h451 : ((2 : ℝ) ^ (451 : ℤ)) * T = 2 ^ 971 := by
      rw [hT, show (2 : ℝ) ^ (451 : ℤ) = 2 ^ 451 by norm_num, ← pow_add]
    rw [hg, mul_assoc, h451, show (2 : ℝ) ^ 971 = 2 ^ 9 * 2 ^ 962 by rw [← pow_add]]
    push_cast; ring
  have vg : v ≤ g := by
    refine le_of_mul_le_mul_right ?_ T0
    rw [gT]
    have h := mul_le_mul_of_nonneg_right (abs_le.1 vb').2 T0.le
    have e1 : (v - V / 2 ^ 520) * T = v * T - V := by rw [sub_mul, ← hT, div_mul_cancel₀ _ T0.ne']
    have e2 : u / 2 ^ 74 * T = X / 2 ^ 74 := by rw [← uT]; ring
    rw [e1, e2] at h
    have X76 : X / 2 ^ 74 ≤ 2 ^ 941 := by
      have k : (2 : ℝ) ^ 941 = 2 ^ 1015 / 2 ^ 74 := by
        rw [eq_div_iff (by positivity), ← pow_add]
      rw [k]; exact div_le_div_of_nonneg_right xtop (by positivity)
    have q : (2 : ℝ) ^ 941 ≤ 2 ^ 960 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have q1 : (1 : ℝ) / 2 ^ 18 ≤ 2 ^ 960 := small.trans (one_le_pow₀ (by norm_num))
    have q2 : (2 : ℝ) ^ 961 = 2 ^ 960 + 2 ^ 960 := by rw [pow_succ]; ring
    have l := (abs_le.1 VL).2
    linarith only [h, X76, q, q1, q2, l, Lmax]
  have v0 : 0 ≤ v := by
    have Vlo : 33 * X ≤ V := by
      have l := (abs_le.1 (VL.trans small)).1
      have k : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) hx
      linarith only [l, Llo, k]
    have h := mul_le_mul_of_nonneg_right (abs_le.1 vb').1 T0.le
    have e1 : (v - V / 2 ^ 520) * T = v * T - V := by rw [sub_mul, ← hT, div_mul_cancel₀ _ T0.ne']
    have e2 : -(u / 2 ^ 74) * T = -(X / 2 ^ 74) := by rw [← uT]; ring
    rw [e1, e2] at h
    have k : X / 2 ^ 74 ≤ X := div_le_self x0.le (one_le_pow₀ (by norm_num))
    have : 0 ≤ v * T := by linarith only [h, Vlo, k, x0]
    exact nonneg_of_mul_nonneg_left this T0
  have e1lo : 0 ≤ val e.1 := by rw [ev]; exact roundAt_nonneg v0
  have e1hi : val e.1 ≤ g := by
    have h := Model.roundAt_mono fmt vg
    rw [roundAt_of_onGrid gg] at h
    rw [ev]; exact h
  have up : ∀ f : Binary64, Fin64 f → |val f * T| ≤ (Model.posMaxFinite fmt).toReal →
      Fin64 (f * fw 0x6070000000000000) ∧ val (f * fw 0x6070000000000000) = val f * T := by
    intro f ff h
    have F : Fin64 (f * fw 0x6070000000000000) := mul_fin_max ff Sw.1 (by rwa [Sv])
    refine ⟨F, ?_⟩
    have gr : OnGrid (val f * T) := by
      obtain ⟨m, k, e, hm, hk⟩ := onGrid_val ff
      refine ⟨m, k + 520, ?_, hm, by omega⟩
      rw [e, hT, zpow_add₀ two_ne_zero, mul_assoc]
      norm_num
    rw [mul_val F, Sv, roundAt_of_onGrid gr]
  have gmax : g * T = (Model.posMaxFinite fmt).toReal := by
    rw [gT, posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 9 * 2 ^ 962 by
      rw [← pow_add]; norm_num]
    ring
  have h1 : |val e.1 * T| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [abs_of_nonneg (mul_nonneg e1lo T0.le), ← gmax]
    exact mul_le_mul_of_nonneg_right e1hi T0.le
  have h2 : |val e.2 * T| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [abs_mul, abs_of_pos T0, posMax_eq]
    have h := mul_le_mul_of_nonneg_right e2b T0.le
    have e3 : u / 2 ^ 40 * T = X / 2 ^ 40 := by rw [← uT]; ring
    rw [e3] at h
    have k : X / 2 ^ 40 ≤ 2 ^ 975 := by
      have k : (2 : ℝ) ^ 975 = 2 ^ 1015 / 2 ^ 40 := by
        rw [eq_div_iff (by positivity), ← pow_add]
      rw [k]; exact div_le_div_of_nonneg_right xtop (by positivity)
    have n : (2 : ℝ) ^ 975 ≤ 9007199254740991 * 2 ^ (971 : ℤ) := by
      rw [show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_num,
        show (2 : ℝ) ^ 975 = 2 ^ 4 * 2 ^ 971 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h.trans (k.trans n)
  obtain ⟨F1, V1⟩ := up _ e1f h1
  obtain ⟨F2, V2⟩ := up _ e2f h2
  refine ⟨F1, F2, ?_⟩
  rw [V1, V2, ← add_mul, ← hW]
  refine bound.trans (div_le_div_of_nonneg_left L0.le (by positivity) ?_)
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The result of Stirling's path above `2^52`, in units of `2^520`. -/
theorem big_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : 2 ^ 52 ≤ val x)
    (hx1 : val x ≤ Mathri.TMD.lgammaTop) {lx : Binary64 × Binary64} (f1 : Fin64 lx.1)
    (f2 : Fin64 lx.2) (hl : |val lx.1 + val lx.2 - Real.log (val x)| ≤ 1 / 2 ^ 78)
    (hl2 : |val lx.2| ≤ 1 / 2 ^ 40) :
    Fin64 (lgFastBig nf x lx).1 ∧ Fin64 (lgFastBig nf x lx).2 ∧
      |val (lgFastBig nf x lx).1 + val (lgFastBig nf x lx).2 - Real.log (Real.Gamma (val x))| ≤
        Real.log (Real.Gamma (val x)) / 2 ^ 66 := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) hx
  have x2 : 2 ≤ val x := le_trans (by
    exact le_of_eq_of_le (pow_one (2 : ℝ)).symm (pow_le_pow_right₀ (by norm_num) (by norm_num))) hx
  have xtop : val x ≤ 2 ^ 1015 := by
    refine hx1.trans ?_
    show (6567216112423335 : ℝ) * 2 ^ 962 ≤ 2 ^ 1015
    rw [show (2 : ℝ) ^ 1015 = 2 ^ 53 * 2 ^ 962 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  set X := val x with hX
  set lX := Real.log X with hlX
  have lXlo : 36 ≤ lX := by
    have := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at this
    have l2 := Real.log_two_gt_d9
    push_cast at this
    linarith only [this, l2]
  have lXhi : lX ≤ 704 := by
    have := Real.log_le_log x0 xtop
    rw [Real.log_pow] at this
    have l2 := Real.log_two_lt_d9
    push_cast at this
    linarith only [this, l2]
  obtain ⟨c1, d1, c2, d2, c3, d3, c4, d4, c5, c6, c7, c8, c9⟩ := const_ok
  set A := val lx.1 with hA
  set α := val lx.2 with hα
  have Ab : 35 ≤ A ∧ A ≤ 705 := by
    have h := abs_le.1 hl
    have h' := abs_le.1 hl2
    have n : (1 : ℝ) / 2 ^ 78 + 1 / 2 ^ 44 ≤ 1 := by norm_num
    constructor <;> linarith only [h.1, h.2, h'.1, h'.2, lXlo, lXhi, n]
  have Aa : |A| = A := abs_of_nonneg (by linarith only [Ab.1])
  -- `lm = log x - 1`
  have m1w := word_val c4
  have m1v : val (fw 0xbff0000000000000) = -1 := by rw [m1w.2, d4]; norm_num
  have k800 : (800 : ℝ) ≤ 2 ^ 400 :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 10 ≤ 400))
  have k1 : ∀ q : ℝ, q ≤ 800 → q ≤ 2 ^ 400 := fun q h => h.trans k800
  obtain ⟨g1, g2, g3, g4, g5⟩ := ddAddD_spec (a := lx) (b := fw 0xbff0000000000000) (A := 705)
    (α := 1 / 2 ^ 40) (B := 1) f1 f2 m1w.1 (by rw [← hA, Aa]; exact Ab.2) hl2
    (by rw [m1v]; norm_num) (k1 _ (by norm_num)) (k1 _ (by norm_num)) (k1 _ (by norm_num))
  rw [← hA, ← hα, m1v] at g3
  rw [← hA, m1v] at g5
  set lm := ddAddD lx (fw 0xbff0000000000000) with hlm
  have g3' : |val lm.1 + val lm.2 - (lX - 1)| ≤ 1 / 2 ^ 77 := by
    have e : val lm.1 + val lm.2 - (lX - 1) =
        (val lm.1 + val lm.2 - (A + α + -1)) + (A + α - lX) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add g3 hl).trans ?_)
    norm_num
  have g4' : |val lm.2| ≤ 1 / 2 ^ 41 := g4.trans (by norm_num)
  have lm1 : 34 ≤ val lm.1 ∧ val lm.1 ≤ 706 := by
    have h := abs_le.1 g3'
    have h' := abs_le.1 g4'
    have n : (1 : ℝ) / 2 ^ 77 + 1 / 2 ^ 41 ≤ 1 := by norm_num
    constructor <;> linarith only [h.1, h.2, h'.1, h'.2, lXlo, lXhi, n]
  -- `X = x·2^-520`
  have sw := word_val c1
  have sv : val (fw 0x1f70000000000000) = 1 / 2 ^ 520 := by rw [sw.2, d1]; push_cast; rfl
  set u : ℝ := X / 2 ^ 520 with hu
  have ulo : 1 / 2 ^ 468 ≤ u := by
    have : (1 : ℝ) / 2 ^ 468 = 2 ^ 52 / 2 ^ 520 := by
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    rw [this]; exact div_le_div_of_nonneg_right hx (by positivity)
  have uhi : u ≤ 2 ^ 495 := by
    have : (2 : ℝ) ^ 495 = 2 ^ 1015 / 2 ^ 520 := by
      rw [eq_div_iff (by positivity), ← pow_add]
    rw [this]; exact div_le_div_of_nonneg_right xtop (by positivity)
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) ulo
  have gu : OnGrid u := by
    obtain ⟨m, k, e, hm, -⟩ := onGrid_val fx
    have k0 : 0 ≤ k := by
      by_contra hk
      have h1 : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : |(m : ℝ)| < 2 ^ 53 := by
        rw [← Int.cast_abs]; exact_mod_cast hm
      have h3 : val x ≤ |(m : ℝ)| * 2 ^ k := by
        have : |val x| = |(m : ℝ)| * 2 ^ k := by
          rw [e, abs_mul, abs_of_pos (two_zpow_pos k)]
        rw [← this]; exact le_abs_self _
      have h4 := mul_le_mul h2.le h1 (two_zpow_pos k).le (by positivity)
      have n : (2 : ℝ) ^ 53 * 2 ^ (-1 : ℤ) = 2 ^ 52 := by norm_num
      have h5 : val x ≤ |(m : ℝ)| * 2 ^ k := h3
      have h6 : |(m : ℝ)| * 2 ^ k < 2 ^ 52 := by
        rw [← n]
        exact mul_lt_mul h2 h1 (two_zpow_pos k) (by positivity)
      exact absurd (lt_of_le_of_lt (hX ▸ hx) (lt_of_le_of_lt h5 h6)) (lt_irrefl _)
    refine ⟨m, k - 520, ?_, hm, by omega⟩
    rw [hu, hX, e, zpow_sub₀ two_ne_zero, mul_div_assoc]
    norm_num
  have fX : Fin64 (x * fw 0x1f70000000000000) := mul_fin fx sw.1 (by
    rw [sv, ← hX, mul_one_div, ← hu, abs_of_pos u0]
    refine uhi.trans ?_
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_num
    rw [this]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have vX : val (x * fw 0x1f70000000000000) = u := by
    rw [mul_val fX, sv, ← hX, mul_one_div, ← hu, roundAt_of_onGrid gu]
  set s := x * fw 0x1f70000000000000 with hs
  obtain ⟨a1f, a2f, a1', a2', a1b⟩ := big_mul nf ulo uhi g1 g2 fX vX lm1 g4'
  set a := ddMulD nf lm s with haa
  obtain ⟨b1f, b2f, b1v, b2v, b12, half⟩ :=
    big_half ulo f1 f2 hl2 Ab
  rw [← hA, ← hα] at b12
  set b1 := lx.1 * fw 0x9f60000000000000 with hbb1
  set b2 := lx.2 * fw 0x9f60000000000000 with hbb2
  have h521 : (0 : ℝ) ≤ 1 / 2 ^ 521 := by positivity
  have widen : ∀ q : ℝ, ∀ k j : ℕ, q ≤ u / 2 ^ k → j ≤ k → q ≤ u / 2 ^ j := fun q k j h hj =>
    h.trans (div_le_div_of_nonneg_left u0.le (by positivity) (pow_le_pow_right₀ (by norm_num) hj))
  obtain ⟨d1f, d2f, de, d2b, dk, -⟩ := big_add ulo uhi a (b1, b2) a1f a2f b1f b2f
    (a1b.trans (mul_le_mul_of_nonneg_right (by norm_num) u0.le)) (widen _ 41 40 a2' (by norm_num))
    (widen _ 42 40 b1v (by norm_num)) (widen _ 90 80 b2v (by norm_num))
  set d := ddAdd a (b1, b2) with hdd
  -- the constant
  have w7 := word_val c5
  have w8 := word_val c6
  have w7b : |val (fcw 7)| ≤ 1 := by
    change |val (fw (fc.getD 7 0))| ≤ 1
    rw [w7.2]; have := (Rat.cast_le (K := ℝ)).2 c8; push_cast at this; exact this
  have w8b : |val (fcw 8)| ≤ 1 := by
    change |val (fw (fc.getD 8 0))| ≤ 1
    rw [w8.2]; have := (Rat.cast_le (K := ℝ)).2 c9; push_cast at this; exact this
  have f7 : Fin64 (fcw 7) := w7.1
  have f8 : Fin64 (fcw 8) := w8.1
  set S0 := fw 0x1f70000000000000 with hS0
  obtain ⟨c7f, c7e, c7b, s520⟩ := big_cm ulo _ f7 w7b
  obtain ⟨c8f, c8e, -⟩ := big_cm ulo _ f8 w8b
  have h520 : (0 : ℝ) ≤ 1 / 2 ^ 520 := by positivity
  rw [← hS0] at c7f c7e c7b c8f c8e
  have c8b : |val (fcw 8 * S0)| ≤ u / 2 ^ 80 := by
    have w8s : |val (fcw 8)| ≤ 1 / 2 ^ 50 := by
      have k : |dq (fc.getD 8 0)| ≤ 1 / 2 ^ 50 := by decide +kernel
      change |val (fw (fc.getD 8 0))| ≤ _
      rw [w8.2]; have := (Rat.cast_le (K := ℝ)).2 k; push_cast at this; exact this
    have q : |val (fcw 8) * (1 / 2 ^ 520)| ≤ 1 / 2 ^ 50 * (u / 2 ^ 52) := by
      rw [abs_mul, abs_of_nonneg h520]
      exact mul_le_mul w8s s520 h520 (by positivity)
    have a' := abs_le_of_sub c8e
    have c2 : (1 : ℝ) / 2 ^ 50 / 2 ^ 52 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 80 := by norm_num
    have c2' := mul_le_mul_of_nonneg_right c2 u0.le
    linarith only [a', q, c2']
  have d1b : |val d.1| ≤ 709 * u := by
    have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1b
      (widen _ 41 40 a2' (by norm_num))))
      ((abs_add_le (val b1) (val b2)).trans (add_le_add (widen _ 42 40 b1v (by norm_num))
        (widen _ 90 80 b2v (by norm_num)))))
    have c : (708 : ℝ) + 1 / 2 ^ 40 + (1 / 2 ^ 40 + 1 / 2 ^ 80) + 1 / 2 ^ 39 ≤ 709 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [dk, h, c']
  obtain ⟨e1f, e2f, ee, e2b, -, v, ev, vb⟩ := big_add ulo uhi d (fcw 7 * S0, fcw 8 * S0)
      d1f d2f c7f c8f d1b d2b
    (widen _ 50 40 c7b (by norm_num)) c8b
  set e := ddAdd d (fcw 7 * S0, fcw 8 * S0) with hee
  -- the value in units of `2^-520`
  set L := Real.log (Real.Gamma X) with hL
  set V : ℝ := X * (lX - 1) - lX / 2 + (val (fcw 7) + val (fcw 8)) with hV
  have VL : |V - L| ≤ 1 / 2 ^ 18 := by
    have s := stir_far hx
    have hc : |val (fcw 7) + val (fcw 8) - Real.log (2 * Real.pi) / 2| ≤ 1 / 2 ^ 19 := by
      have k := (Rat.cast_le (K := ℝ)).2 c7
      push_cast at k
      have h := hl2piW_err
      have h' : |((hl2piW : ℤ) : ℝ) / 2 ^ 192 -
          Real.log (2 * Real.pi) / 2| ≤ 1 / 2 ^ 182 := by
        have e : ((hl2piW : ℤ) : ℝ) / 2 ^ 192 -
            Real.log (2 * Real.pi) / 2 =
            (((hl2piW : ℤ) : ℝ) -
              2 ^ 192 * (Real.log (2 * Real.pi) / 2)) / 2 ^ 192 := by ring
        rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
        refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
        norm_num
      have e7 : val (fcw 7) = (dq (fc.getD 7 0) : ℝ) := w7.2
      have e8 : val (fcw 8) = (dq (fc.getD 8 0) : ℝ) := w8.2
      rw [e7, e8]
      refine (abs_sub_le _ _ _).trans ((add_le_add k h').trans ?_)
      norm_num
    have es : V - L = -(L - Mathri.Real.stirMain X) +
        (val (fcw 7) + val (fcw 8) - Real.log (2 * Real.pi) / 2) := by
      unfold Mathri.Real.stirMain; rw [hV, ← hlX]; ring
    rw [es]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have n : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 19 ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [s, hc, n]
  have small : (1 : ℝ) / 2 ^ 18 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have Llo : 34 * X ≤ L := by
    have h := abs_le.1 (VL.trans small)
    have c7a := abs_le.1 w7b
    have c8a := abs_le.1 w8b
    have bigX : (1000 : ℝ) ≤ X := by
      have : (1000 : ℝ) ≤ 2 ^ 52 := by norm_num
      linarith only [this, hx]
    have m' : 35 * X ≤ X * (lX - 1) := by
      have k := mul_le_mul_of_nonneg_left (show (35 : ℝ) ≤ lX - 1 by linarith only [lXlo]) x0.le
      linarith only [k]
    linarith only [h.2, c7a.1, c8a.1, m', lXhi, bigX, hV]
  have L0 : 0 < L := lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 34) x0) Llo
  set W : ℝ := val e.1 + val e.2 with hW
  have tot : |W - V / 2 ^ 520| ≤ u / 2 ^ 75 := by
    have h1 : |val a.1 + val a.2 - (lX - 1) * u| ≤ u / 2 ^ 76 := by
      have t := abs_sub_le (val a.1 + val a.2) ((val lm.1 + val lm.2) * u) ((lX - 1) * u)
      have s : |(val lm.1 + val lm.2) * u - (lX - 1) * u| ≤ u / 2 ^ 77 := by
        rw [← sub_mul, abs_mul, abs_of_pos u0]
        exact (mul_le_mul_of_nonneg_right g3' u0.le).trans (le_of_eq (by ring))
      have c : (1 : ℝ) / 2 ^ 88 + 1 / 2 ^ 77 ≤ 1 / 2 ^ 76 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c u0.le
      linarith only [t, a1', s, c']
    have h2 : |val b1 + val b2 - (-lX / 2) / 2 ^ 520| ≤ u / 2 ^ 89 := by
      have t := abs_sub_le (val b1 + val b2) ((-(A + α) / 2) / 2 ^ 520) ((-lX / 2) / 2 ^ 520)
      have s : |(-(A + α) / 2) / 2 ^ 520 - (-lX / 2) / 2 ^ 520| ≤ u / 2 ^ 120 := by
        have e : (-(A + α) / 2) / 2 ^ 520 - (-lX / 2) / 2 ^ 520 =
            -(A + α - lX) * (1 / 2 ^ 521) := by
          rw [show (2 : ℝ) ^ 521 = 2 ^ 520 * 2 by rw [pow_succ]]
          field_simp
          ring
        rw [e, abs_mul, abs_neg, abs_of_nonneg h521]
        have m := mul_le_mul hl half h521 (by positivity)
        have c : (1 : ℝ) / 2 ^ 78 / 2 ^ 52 ≤ 1 / 2 ^ 120 := by norm_num
        have c' := mul_le_mul_of_nonneg_right c u0.le
        linarith only [m, c']
      have c : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 120 ≤ 1 / 2 ^ 89 := by norm_num
      have c' := mul_le_mul_of_nonneg_right c u0.le
      linarith only [t, b12, s, c']
    have h3 : |val (fcw 7 * S0) + val (fcw 8 * S0) -
        (val (fcw 7) + val (fcw 8)) / 2 ^ 520| ≤ u / 2 ^ 99 := by
      have e : val (fcw 7 * S0) + val (fcw 8 * S0) - (val (fcw 7) + val (fcw 8)) / 2 ^ 520 =
          (val (fcw 7 * S0) - val (fcw 7) * (1 / 2 ^ 520)) +
            (val (fcw 8 * S0) - val (fcw 8) * (1 / 2 ^ 520)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add c7e c8e).trans (le_of_eq (by ring)))
    have eV : V / 2 ^ 520 = (lX - 1) * u + (-lX / 2) / 2 ^ 520 +
        (val (fcw 7) + val (fcw 8)) / 2 ^ 520 := by rw [hV, hu]; ring
    have de' : |val d.1 + val d.2 - (val a.1 + val a.2 + (val b1 + val b2))| ≤ u / 2 ^ 87 := de
    have ee' : |W - (val d.1 + val d.2 + (val (fcw 7 * S0) + val (fcw 8 * S0)))| ≤
        u / 2 ^ 87 := ee
    have e2 : W - V / 2 ^ 520 =
        (W - (val d.1 + val d.2 + (val (fcw 7 * S0) + val (fcw 8 * S0)))) +
        (val d.1 + val d.2 - (val a.1 + val a.2 + (val b1 + val b2))) +
        (val a.1 + val a.2 - (lX - 1) * u) + (val b1 + val b2 - (-lX / 2) / 2 ^ 520) +
        (val (fcw 7 * S0) + val (fcw 8 * S0) - (val (fcw 7) + val (fcw 8)) / 2 ^ 520) := by
      rw [eV]; ring
    rw [e2]
    have t1 := abs_add_le (W - (val d.1 + val d.2 + (val (fcw 7 * S0) + val (fcw 8 * S0))))
      (val d.1 + val d.2 - (val a.1 + val a.2 + (val b1 + val b2)))
    have c : (1 : ℝ) / 2 ^ 87 + 1 / 2 ^ 87 + 1 / 2 ^ 76 + 1 / 2 ^ 89 + 1 / 2 ^ 99 ≤
        1 / 2 ^ 75 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add t1 le_rfl)) le_rfl)) le_rfl).trans ?_
    linarith only [ee', de', h1, h2, h3, c']
  have vb' : |v - V / 2 ^ 520| ≤ u / 2 ^ 74 := by
    have t1 := abs_sub_le v (val d.1 + val d.2 + (val (fcw 7 * S0) + val (fcw 8 * S0))) W
    have t2 := abs_sub_le v W (V / 2 ^ 520)
    have h1 : |val d.1 + val d.2 + (val (fcw 7 * S0) + val (fcw 8 * S0)) - W| ≤ u / 2 ^ 87 := by
      rw [abs_sub_comm]; exact ee
    have tot' : |W - V / 2 ^ 520| ≤ u / 2 ^ 75 := tot
    have c : (1 : ℝ) / 2 ^ 86 + 1 / 2 ^ 87 + 1 / 2 ^ 75 ≤ 1 / 2 ^ 74 := by norm_num
    have c' := mul_le_mul_of_nonneg_right c u0.le
    linarith only [t1, t2, vb, h1, tot', c']
  have uT : u * 2 ^ 520 = X := by rw [hu]; field_simp
  change Fin64 (e.1 * fw 0x6070000000000000) ∧ Fin64 (e.2 * fw 0x6070000000000000) ∧
    |val (e.1 * fw 0x6070000000000000) + val (e.2 * fw 0x6070000000000000) - L| ≤ L / 2 ^ 66
  exact big_end e1f e2f ulo uT hx xtop tot VL Llo (lg_le_max x2 hx1) e2b ev vb'

end Mathri.Lgamma
