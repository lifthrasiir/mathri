/-
The bounds of `Mathri.Special.Erfcx.F64.P3.Fma.ecFM` where it differs from the program without FMA: within
`79/10·2^-53` relatively in every rounding mode, for `2^-30 ≤ |x| < 7/16` (`smallF_spec`), `7/16 ≤ x < 26` (`cellF_spec`)
and `-26 < x ≤ -7/16` (`negF_spec`).
-/
module

public import Mathri.Special.Erfcx.F64.P3.Fma.Fn
public import Mathri.Special.Erfcx.Spec
import Mathri.Special.F64.ErfcxFma.Spec
import Mathri.Special.Erfcx.F64.P3.NoFma.Err
import Mathri.Erfc.F64.Small
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfcx.F64.P3.Fma

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Special.Erfcx.F64.P3.NoFma FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Erfc (c64Small c64Small_spec)

set_option exponentiation.threshold 2000

/-- `|x| < 7/16`. -/
theorem smallF_spec (m : Mode) {x : Binary64} (fx : Fin64 x)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Erf.wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Mathri.Erf.wBig64) (hx : |val x| < 7 / 16) :
    Fin64 (smallFM m x) ∧ |val (smallFM m x) - erfcx (val x)| ≤
      79 / 10 / 2 ^ 53 * erfcx (val x) := by
  have hx' : val x < 7 / 16 := (le_abs_self _).trans_lt hx
  have hZ := erfc_range hx'
  have hp := c64Small_spec m fx h1 h2 hx'
  obtain ⟨fz, ez⟩ := pair_sum m (le_trans (by norm_num) hZ.1) hZ.2 hp
  have hs : val x ^ 2 ≤ 49 / 256 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx.le 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
  have hs0 : 0 ≤ val x ^ 2 := sq_nonneg _
  have big : (5 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨fw, ew⟩ := mulM_err m fx fx (by
    rw [← pow_two, abs_of_nonneg hs0]; linarith only [hs, big])
  rw [← pow_two, abs_of_nonneg hs0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at ew
  have hη : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have dw : |val (mul64M m x x) - val x ^ 2| ≤ 4 / 10 / 2 ^ 53 := by
    refine ew.trans ?_
    have e : (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 / 2 ^ 53 := by norm_num
    norm_num at hs e hη ⊢
    linarith only [hs, e, hη]
  have wa : |val (mul64M m x x)| < 690 := by
    have := abs_sub_abs_le_abs_sub (val (mul64M m x x)) (val x ^ 2)
    rw [abs_of_nonneg hs0] at this
    have e : (4 : ℝ) / 10 / 2 ^ 53 ≤ 1 := by norm_num
    linarith only [this, dw, e, hs]
  obtain ⟨fE, eE, -⟩ := expEF_spec tab512OK m fw wa
  have en := exp_near dw (by norm_num)
  have eS : |val (expEF T512 m (mul64M m x x)) - Real.exp (val x ^ 2)| ≤
      291 / 100 / 2 ^ 53 * Real.exp (val x ^ 2) := by
    have r := rel_mul (X := 1) (Y := Real.exp (val x ^ 2)) zero_le_one (Real.exp_pos _).le
      (a := 5 / 2 ^ 54) (b := 4 / 10 / 2 ^ 53 * (1 + 4 / 10 / 2 ^ 53))
      (x := val (expEF T512 m (mul64M m x x)) / Real.exp (val (mul64M m x x)))
      (y := Real.exp (val (mul64M m x x))) (by norm_num) (by
        have e0 := Real.exp_pos (val (mul64M m x x))
        rw [div_sub_one e0.ne', abs_div, abs_of_pos e0, div_le_iff₀ e0, mul_one]
        exact eE) en
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', one_mul] at r
    exact r.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  have h := prod m fE fz (Real.one_le_exp hs0) (exp_big (by linarith only [hs]))
    (le_trans (by norm_num) hZ.1) (le_trans hZ.2 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) eS ez (by norm_num)
  exact h

/-- `erf (7/16) ≥ 0.441`. -/
private theorem erf_716_ge : 441 / 1000 ≤ erf (7 / 16 : ℝ) := by
  have h := ((Enclosure.converges_erf (7 / 16)).contains 12).1
  have hq : 441 / 1000 ≤ (Enclosure.erf (7 / 16) 12).lo := by decide +kernel
  have : ((441 / 1000 : ℚ) : ℝ) ≤ ((Enclosure.erf (7 / 16) 12).lo : ℝ) := by exact_mod_cast hq
  push_cast at h this; linarith only [h, this]

/-- `7/16 ≤ x < 26`. -/
theorem cellF_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 0 ≤ val x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A) (h2 : A < 0x403b400000000000) :
    Fin64 (ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A)) ∧
      |val (ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A)) - erfcx (val x)| ≤
        79 / 10 / 2 ^ 53 * erfcx (val x) := by
  obtain ⟨f, e, -⟩ := ecP_spec m fx hA h1 h2
  rw [abs_of_nonneg h0] at e
  exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (erfcx_pos _).le)⟩

/-- The sum, on reals: `G = e^p`, `D = e^e`, `X = erfcx a`. -/
private theorem neg_real {G D X T e P F y : ℝ} (hG : 1 ≤ G) (hX : 0 < X) (hXG : X ≤ 56 / 100 * G)
    (he : |e| ≤ 1 / 2 ^ 42) (hD : |D - 1 - e| ≤ 1 / 2 ^ 84) (hT : |T - 2 * G| ≤ 5 / 2 ^ 53 * G)
    (hP : |P - X| ≤ 33 / 10 / 2 ^ 53 * X) (hF : |F - (T * e - P)| ≤ 1 / 2 ^ 52 * |T * e - P| + 1 / 2 ^ 900)
    (hy : |y - (T + F)| ≤ 1 / 2 ^ 52 * |T + F| + 1 / 2 ^ 900) :
    |y - (2 * (G * D) - X)| ≤ 79 / 10 / 2 ^ 53 * (2 * (G * D) - X) := by
  have hG0 : 0 < G := by linarith only [hG]
  have h9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := by norm_num
  have hTa : |T| ≤ 201 / 100 * G := by
    have := abs_sub_abs_le_abs_sub T (2 * G)
    rw [abs_of_pos (by positivity : 0 < 2 * G)] at this
    linarith only [this, hT, hG0]
  have hTe : |T * e| ≤ 201 / 100 * G * (1 / 2 ^ 42) := by
    rw [abs_mul]; exact mul_le_mul hTa he (abs_nonneg _) (by positivity)
  have hPa : |P| ≤ X * (1 + 1 / 2 ^ 50) := by
    have := abs_sub_abs_le_abs_sub P X
    rw [abs_of_pos hX] at this; linarith only [this, hP, hX]
  have hTP : |T * e - P| ≤ X + G * (1 / 2 ^ 40) := by
    have := abs_sub (T * e) P; linarith only [this, hTe, hPa, hXG, hG0]
  -- `T + T·e - P` against the value
  have h1 : |T * e - 2 * G * e| ≤ G * (1 / 2 ^ 90) := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_mul hT he (abs_nonneg _) (by positivity)).trans ?_
    linarith only [hG0]
  have h2 : |2 * G * (1 + e) - 2 * (G * D)| ≤ G * (1 / 2 ^ 83) := by
    rw [show 2 * G * (1 + e) - 2 * (G * D) = -(2 * G * (D - 1 - e)) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * G)]
    have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 2 * G)
    linarith only [this]
  have h3 : |T + F - (2 * (G * D) - X)| ≤ (5001 / 1000 * G + 5301 / 1000 * X) / 2 ^ 53 := by
    rw [show T + F - (2 * (G * D) - X) = (T - 2 * G) + (F - (T * e - P)) + (T * e - 2 * G * e) + -(P - X) +
      (2 * G * (1 + e) - 2 * (G * D)) by ring]
    have a1 := abs_add_le ((T - 2 * G) + (F - (T * e - P)) + (T * e - 2 * G * e) + -(P - X))
      (2 * G * (1 + e) - 2 * (G * D))
    have a2 := abs_add_le ((T - 2 * G) + (F - (T * e - P)) + (T * e - 2 * G * e)) (-(P - X))
    have a3 := abs_add_le ((T - 2 * G) + (F - (T * e - P))) (T * e - 2 * G * e)
    have a4 := abs_add_le (T - 2 * G) (F - (T * e - P))
    rw [abs_neg] at a2
    linarith only [a1, a2, a3, a4, hT, hF, hTP, h1, hP, h2, h9, hG, hX]
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hGD : G * (1 - 1 / 2 ^ 41) ≤ G * D := mul_le_mul_of_nonneg_left (by linarith only [d1, e1]) hG0.le
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * (G * D) - X := ⟨_, rfl⟩
  rw [← hV] at h3 ⊢
  have hVG : 14399 / 10000 * G ≤ V := by linarith only [hV, hGD, hXG, hG0]
  have hV0 : 0 < V := by linarith only [hVG, hG0]
  have h4 : |T + F| ≤ V + (5001 / 1000 * G + 5301 / 1000 * X) / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (T + F) V
    rw [abs_of_pos hV0] at this; linarith only [this, h3]
  have h5 := abs_sub_le y (T + F) V
  have h6 : 1 / 2 ^ 52 * |T + F| ≤ 1 / 2 ^ 52 * (V + (5001 / 1000 * G + 5301 / 1000 * X) / 2 ^ 53) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith only [h3, h5, h6, hy, h9, hVG, hXG, hG]

/-- `-26 < x ≤ -7/16`. -/
theorem negF_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (h7 : 7 / 16 ≤ -val x) (h26 : -val x ≤ 26) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (h1 : 0x3fdc000000000000 ≤ A) (h2 : A < 0x403b400000000000) :
    Fin64 (negFM m x (ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A))) ∧
      |val (negFM m x (ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A))) - erfcx (val x)| ≤
        79 / 10 / 2 ^ 53 * erfcx (val x) := by
  obtain ⟨fP, eP, -⟩ := ecP_spec m fx hA h1 h2
  have hneg : val x < 0 := by linarith only [h7]
  rw [abs_of_neg hneg] at eP
  have hsq : val x * val x ≤ 676 := by
    have := mul_le_mul h26 h26 (by linarith only [h7]) (by norm_num)
    linarith only [this]
  have hs0 : 0 < val x * val x := mul_pos_of_neg_of_neg hneg hneg
  have h60 : 1 / 2 ^ 60 ≤ |val x| := by rw [abs_of_neg hneg]; exact le_trans (by norm_num) h7
  have big : (1000 : ℝ) ≤ 2 ^ (1000 : ℤ) := by norm_num
  have big' : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 900 := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  obtain ⟨fp, fe, ve⟩ := twoProdM' m fx fx (by rw [abs_of_pos hs0]; linarith only [hsq, big]) (.inr ⟨h60, h60⟩)
  obtain ⟨-, ep⟩ := mulM_err m fx fx (by rw [abs_of_pos hs0]; linarith only [hsq, big'])
  rw [abs_of_pos hs0, hu] at ep
  unfold negFM
  dsimp only
  change Fin64 (mul64M m x x) at fp
  change Fin64 (fma64M m x x (-(mul64M m x x))) at fe
  change val (fma64M m x x (-(mul64M m x x))) = _ - val (mul64M m x x) at ve
  change |val (mul64M m x x) - _| ≤ _ at ep
  set p := mul64M m x x
  set e := fma64M m x x (-p)
  have he : |val e| ≤ 1 / 2 ^ 42 := by
    rw [ve, abs_sub_comm]
    have h9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [ep, hη, h9, hsq]
  obtain ⟨b1, b2⟩ := abs_le.1 he
  have hp1 : val p ≤ 677 := by linarith only [ve, b1, hsq]
  have hp0 : 0 ≤ val p := by
    have h49 : 49 / 256 ≤ val x * val x := by
      have := mul_le_mul h7 h7 (by norm_num) (by linarith only [h7] : 0 ≤ -val x); linarith only [this]
    linarith only [ve, b2, h49]
  obtain ⟨fE, eE, -⟩ := expEF_spec tab512OK m fp (by rw [abs_of_nonneg hp0]; linarith only [hp1])
  set E := expEF T512 m p
  set G := Real.exp (val p) with hG
  have hG1 : 1 ≤ G := Real.one_le_exp hp0
  have hG2 : G ≤ 2 ^ (1000 : ℤ) := exp_big hp1
  have hG0 : 0 < G := by linarith only [hG1]
  have hEa : |val E| ≤ 101 / 100 * G := by
    have := abs_sub_abs_le_abs_sub (val E) G
    rw [abs_of_pos hG0] at this; linarith only [this, eE, hG0]
  have b23 : (2 : ℝ) ^ (1023 : ℤ) = 8388608 * 2 ^ (1000 : ℤ) := by
    rw [show (1023 : ℤ) = 23 + 1000 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  -- `T`
  obtain ⟨fT, vT⟩ := addM_exact m fE fE (by
    rw [← two_mul, abs_mul, abs_two, b23]; linarith only [hEa, hG2, hG1])
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fE))
  change Fin64 (add64M m E E) at fT
  change val (add64M m E E) = _ at vT
  set T := add64M m E E
  have hT : |val T - 2 * G| ≤ 5 / 2 ^ 53 * G := by
    rw [vT, show val E + val E - 2 * G = 2 * (val E - G) by ring, abs_mul, abs_two]
    linarith only [eE]
  have hTa : |val T| ≤ 202 / 100 * G := by rw [vT, ← two_mul, abs_mul, abs_two]; linarith only [hEa]
  have hX1 : erfcx (-val x) ≤ 1 := erfcx_le_one (by linarith only [h7])
  have hX0 : 0 < erfcx (-val x) := erfcx_pos _
  have hPa : |val (ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A))) (erfcx (-val x))
    rw [abs_of_pos hX0] at this; linarith only [this, eP, hX1, hX0]
  set P := ecP m Mathri.Erfc.F64.Data.words (BitVec.ofNat 64 A)
  have hTe : |val T * val e| ≤ 202 / 100 * G * 1 := by
    rw [abs_mul]; exact mul_le_mul hTa (he.trans (by norm_num)) (abs_nonneg _) (by positivity)
  have hTP : |val T * val e + val (-P)| ≤ 403 / 100 * G := by
    have := abs_add_le (val T * val e) (val (-P))
    rw [val_neg fP, abs_neg] at this
    rw [val_neg fP]; linarith only [this, hTe, hPa, hG1]
  obtain ⟨fF, vF⟩ := fmaM_val m fT fe (neg_fin fP) (by rw [b23]; linarith only [hTP, hG2, hG1])
  have eF := roundAtM_err m (val T * val e + val (-P))
  rw [← vF, hu] at eF
  replace eF := eF.trans (add_le_add_right hη _)
  change Fin64 (fma64M m T e (-P)) at fF
  change |val (fma64M m T e (-P)) - _| ≤ _ at eF
  set F := fma64M m T e (-P)
  have hFa : |val F| ≤ 5 * G := by
    have := abs_sub_abs_le_abs_sub (val F) (val T * val e + val (-P))
    have h9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 100 := by norm_num
    linarith only [this, eF, hTP, h9, hG1]
  obtain ⟨fy, ey⟩ := addM_err m fT fF (by
    have := abs_add_le (val T) (val F)
    rw [b23]; linarith only [this, hTa, hFa, hG2, hG1])
  rw [hu] at ey
  replace ey := ey.trans (add_le_add_right hη _)
  refine ⟨fy, ?_⟩
  rw [val_neg fP, ← sub_eq_add_neg] at eF
  -- the value
  have hD := Real.abs_exp_sub_one_sub_id_le (x := val e) (he.trans (by norm_num))
  have hD' : |Real.exp (val e) - 1 - val e| ≤ 1 / 2 ^ 84 := by
    refine hD.trans ?_
    have h4 := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at h4
    exact h4.trans (by norm_num)
  have hW : Real.exp (val x ^ 2) = G * Real.exp (val e) := by
    rw [hG, ← Real.exp_add]; congr 1; linarith only [ve]
  have hV : erfcx (val x) = 2 * (G * Real.exp (val e)) - erfcx (-val x) := by
    rw [← hW]
    have a1 : erfcx (val x) = Real.exp (val x ^ 2) * erfc (val x) := rfl
    have a2 : erfcx (-val x) = Real.exp ((-val x) ^ 2) * erfc (-val x) := rfl
    rw [a1, a2, neg_sq]; unfold erfc; rw [erf_neg]; ring
  have hXG : erfcx (-val x) ≤ 56 / 100 * G := by
    have a2 : erfcx (-val x) = Real.exp ((-val x) ^ 2) * erfc (-val x) := rfl
    have hc : erfc (-val x) ≤ 559 / 1000 := by
      have := strictMono_erf.monotone h7
      unfold erfc; linarith only [this, erf_716_ge]
    rw [a2, neg_sq, hW]
    have h3 : Real.exp (val e) ≤ 1 + 1 / 2 ^ 41 := by
      have := (abs_le.1 hD').2; linarith only [this, b2]
    have h4 := mul_le_mul h3 hc (erfc_pos _).le (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h4 hG0.le
    rw [mul_assoc]
    refine h5.trans ?_
    linarith only [hG0]
  rw [hV]
  exact neg_real hG1 hX0 hXG he hD' hT eP eF ey

end Mathri.Special.Erfcx.F64.P3.Fma
