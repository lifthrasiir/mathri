/-
The residual of the root step of the correctly rounded binary64 `hypot`, `th² - r2` rounded once
(`rho_spec`): `fma(th, th, -r2)`, or without FMA `(th·th - r2) + dkE(th)`, where `th·th - r2` is
exact by Sterbenz's lemma and `dkE(th) = th² - th·th` by Dekker's square.
-/
module

public import Mathri.F64.Dekker
public import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(a² - r)`: by FMA, or without FMA (`nf`). -/
def rhoF : Bool → Binary64 → Binary64 → Binary64
  | false, a, r => ExecFloat.Binary.fma a a (-r)
  | true, a, r => (a * a - r) + dkE a

set_option maxRecDepth 8000 in
/-- **The residual**, for `a` and `r` near `h` and `S = h²`. -/
theorem rho_spec (nf : Bool) {a r : Binary64} (fa : Fin64 a) (fr : Fin64 r) {S h : ℝ}
    (hS : h ^ 2 = S) (hh1 : h ≤ 2 ^ (425 : ℤ)) (hh2 : 2 ^ (-480 : ℤ) ≤ h)
    (hr : |val r - S| ≤ S / 2 ^ 50) (ha : |val a - h| ≤ h / 2 ^ 50) :
    Fin64 (rhoF nf a r) ∧ val (rhoF nf a r) = Model.roundAt fmt (val a ^ 2 - val r) := by
  have hh0 : 0 < h := (two_zpow_pos _).trans_le hh2
  have ha' := abs_le.1 ha
  have hr' := abs_le.1 hr
  set A := val a with hA
  set R := val r with hR
  have hS0 : 0 < S := by rw [← hS]; positivity
  -- `A² - S = (A - h)(A + h)`
  have hAS : |A ^ 2 - S| ≤ 3 * S / 2 ^ 50 := by
    rw [← hS, show A ^ 2 - h ^ 2 = (A - h) * (A + h) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ A + h by linarith only [ha'.1, hh0])]
    calc |A - h| * (A + h) ≤ h / 2 ^ 50 * (3 * h) :=
          mul_le_mul ha (by linarith only [ha'.2, hh0]) (by linarith only [ha'.1, hh0])
            (by positivity)
      _ = 3 * h ^ 2 / 2 ^ 50 := by ring
  have hAS' := abs_le.1 hAS
  have hD : |A ^ 2 - R| ≤ 4 * S / 2 ^ 50 := by
    rw [abs_le]; constructor <;> linarith only [hAS'.1, hAS'.2, hr'.1, hr'.2]
  have hS1 : S ≤ 2 ^ (850 : ℤ) :=
    calc S = h * h := by rw [← hS, sq]
      _ ≤ 2 ^ (425 : ℤ) * 2 ^ (425 : ℤ) := mul_le_mul hh1 hh1 hh0.le (two_zpow_pos _).le
      _ = 2 ^ (850 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num
  have hC : (2 : ℝ) ^ (850 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hbig : ∀ v : ℝ, |v| ≤ S → |v| ≤ 2 ^ (1023 : ℤ) := fun v hv => hv.trans (hS1.trans hC)
  cases nf
  · have f := fma_fin fa fa (neg_fin fr) (by
      rw [val_neg fr, ← sq, ← sub_eq_add_neg]
      exact hbig _ (by linarith only [hD, hS0]))
    refine ⟨f, ?_⟩
    show val (ExecFloat.Binary.fma a a (-r)) = _
    rw [fma_val f, val_neg fr, ← sq, ← sub_eq_add_neg]
  · have hlo : (2 : ℝ) ^ (-484 : ℤ) ≤ A := by
      have : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-480 : ℤ) / 2 := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ (-480 : ℤ) = Q at this hh2
      generalize (2 : ℝ) ^ (-484 : ℤ) = B at this ⊢
      linarith only [this, hh2, ha'.1, hh0]
    have hhi : A ≤ 2 ^ (500 : ℤ) := by
      have : (2 : ℝ) ^ (425 : ℤ) * 2 ≤ 2 ^ (500 : ℤ) := by
        rw [← zpow_add_one₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ (425 : ℤ) = Q at this hh1
      generalize (2 : ℝ) ^ (500 : ℤ) = B at this ⊢
      linarith only [this, hh1, ha'.2, hh0]
    obtain ⟨fp, fe, vp, ve⟩ := dk_spec fa hlo hhi
    have rp := round_err (A ^ 2)
    rw [← vp, abs_of_nonneg (sq_nonneg A), show u = 1 / 2 ^ 53 by norm_num [u]] at rp
    have rp' := abs_le.1 rp
    have hη : η ≤ S / 2 ^ 100 := by
      have h960 : (2 : ℝ) ^ (-960 : ℤ) ≤ S :=
        calc (2 : ℝ) ^ (-960 : ℤ) = 2 ^ (-480 : ℤ) * 2 ^ (-480 : ℤ) := by
              rw [← zpow_add₀ two_ne_zero]; norm_num
          _ ≤ h * h := mul_le_mul hh2 hh2 (two_zpow_pos _).le hh0.le
          _ = S := by rw [← hS, sq]
      refine le_trans ?_ (div_le_div_of_nonneg_right h960 (by norm_num))
      rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num,
        ← zpow_sub₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    set P := val (a * a) with hP
    have hst : Model.roundAt fmt (P - R) = P - R :=
      sterbenz (onGrid_val fp) (onGrid_val fr)
        (by linarith only [rp'.2, hAS'.2, hr'.1, hη, hS0])
        (by linarith only [rp'.1, hAS'.1, hAS'.2, hr'.2, hη, hS0])
    have f1 : Fin64 (a * a - r) := sub_fin fp fr (hbig _ (by
      rw [abs_le]; constructor <;> linarith only [rp'.1, rp'.2, hAS'.1, hAS'.2, hr'.1, hr'.2, hη, hS0]))
    have v1 : val (a * a - r) = P - R := by rw [sub_val f1, hst]
    have f2 : Fin64 (a * a - r + dkE a) := add_fin f1 fe (by
      rw [v1, ve, show P - R + (A ^ 2 - P) = A ^ 2 - R by ring]
      exact hbig _ (by linarith only [hD, hS0]))
    refine ⟨f2, ?_⟩
    show val (a * a - r + dkE a) = _
    rw [add_val f2, v1, ve, show P - R + (A ^ 2 - P) = A ^ 2 - R by ring]

end Mathri.Hypot.F64
