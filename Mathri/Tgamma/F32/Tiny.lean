/-
The tiny path of the binary32 `tgamma` kernel, `y = 1/z + (A·z - G)` for `0 < |x| < 2^-18`, in
any rounding mode (`tiny_err`): within `2^-50·|Γ(x)|` of `Γ(x)`.

`Γ(x) = Γ(3 + x)/(x(1 + x)(2 + x))` and a Taylor model of `Γ(3 + h)` on `|h| ≤ 1/2` (`TinyOK`)
give `|Γ(x) - (1/x - G + A·x)| ≤ 2^-53/|x|` (`tiny_real`): the polynomial
`q = T - (1 - G·h + A·h²)(2 + 3h + h²)` has no constant term, and its other terms are at most
`|h|·2^-35` for `|h| ≤ 2^-18`.
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.Real.TaylorModel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathri.Real.GammaShift
import Mathri.Tgamma.F32.Chain
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Finset
open Mathri.IR (Mode)
open Mathri.Real (pv padd psmul pmul pabs TMod)

set_option exponentiation.threshold 2000

/-- The tiny path's constants. -/
def cA : ℚ := 1113578053001903 / 1125899906842624
def cG : ℚ := 5199096506725913 / 9007199254740992

theorem wA_spec : Fin64 (f64w wA) ∧ val (f64w wA) = cA := of_decodes (by decide +kernel)
theorem wG_spec : Fin64 (f64w wG) ∧ val (f64w wG) = cG := of_decodes (by decide +kernel)

/-- `T - (1 - G·h + A·h²)(2 + 3h + h²)` for a polynomial `T`. -/
def qT (T : List ℚ) : List ℚ := padd T (psmul (-1) (pmul [1, -cG, cA] [2, 3, 1]))

/-- The checks of the tiny path on a Taylor model `G` of `Γ(3 + h)`. -/
structure TinyOK (G : TMod) : Prop where
  tm : ∀ h : ℝ, |h| ≤ 1 / 2 → |Real.Gamma (3 + h) - pv G.p h| ≤ G.e
  e : G.e ≤ 1 / 2 ^ 60
  q0 : (qT G.p).headD 1 = 0
  qs : pabs (qT G.p).tail (1 / 2 ^ 18) ≤ 1 / 2 ^ 35

/-- **The real expansion**: `|Γ(x) - (1/x - G + A·x)| ≤ 2^-53/|x|` for `0 < |x| ≤ 2^-18`. -/
theorem tiny_real {G : TMod} (hT : TinyOK G) {X : ℝ} (hX0 : X ≠ 0) (hX : |X| ≤ 1 / 2 ^ 18) :
    |Real.Gamma X - (1 / X - cG + cA * X)| ≤ 1 / 2 ^ 53 / |X| := by
  have hXa : 0 < |X| := abs_pos.2 hX0
  obtain ⟨hl, hu⟩ := abs_le.1 hX
  -- Γ(3 + X) = Γ(X)·X(X + 1)(X + 2)
  have hs := Mathri.Real.gamma_shift X 3 (fun j hj h => by
    interval_cases j <;> norm_num at h <;> [exact hX0 h; linarith only [hl, h]; linarith only [hl, h]])
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, add_zero, Nat.cast_one,
    Nat.cast_ofNat] at hs
  rw [show X + 3 = 3 + X by ring] at hs
  -- the polynomial
  have hq : ∀ s : ℝ, pv (qT G.p) s = s * pv (qT G.p).tail s := by
    intro s
    have h0 := hT.q0
    cases hc : qT G.p with
    | nil => rw [hc] at h0; simp at h0
    | cons c cs =>
      rw [hc] at h0; simp only [List.headD_cons] at h0
      rw [Mathri.Real.pv_cons, h0, List.tail_cons]; push_cast; ring
  have hqv : pv (qT G.p) X = pv G.p X - (1 - cG * X + cA * X ^ 2) * (2 + 3 * X + X ^ 2) := by
    unfold qT
    rw [Mathri.Real.pv_padd, Mathri.Real.pv_psmul, Mathri.Real.pv_pmul]
    simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil]; push_cast; ring
  have hqb : |pv (qT G.p).tail X| ≤ 1 / 2 ^ 35 := by
    have := Mathri.Real.abs_pv_le (r := 1 / 2 ^ 18) (by push_cast; exact hX) (qT G.p).tail
    have h2 := (Rat.cast_le (K := ℝ)).2 hT.qs
    push_cast at h2 this
    linarith only [this, h2]
  have hTm := hT.tm X (by linarith only [hX])
  have he : ((G.e : ℚ) : ℝ) ≤ 1 / 2 ^ 60 := by
    have := (Rat.cast_le (K := ℝ)).2 hT.e; push_cast at this; exact this
  -- the numerator: |Γ(3 + X) - (1 - G·X + A·X²)(2 + 3X + X²)| ≤ G.e + |X|·2^-35
  have hnum : |Real.Gamma (3 + X) - (1 - cG * X + cA * X ^ 2) * (2 + 3 * X + X ^ 2)| ≤
      1 / 2 ^ 60 + |X| * (1 / 2 ^ 35) := by
    have e : Real.Gamma (3 + X) - (1 - cG * X + cA * X ^ 2) * (2 + 3 * X + X ^ 2) =
        (Real.Gamma (3 + X) - pv G.p X) + X * pv (qT G.p).tail X := by
      rw [← hq, hqv]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left hqb (abs_nonneg X)
    linarith only [hTm, he, this]
  -- the denominator
  have hd : Real.Gamma X - (1 / X - cG + cA * X) =
      (Real.Gamma (3 + X) - (1 - cG * X + cA * X ^ 2) * (2 + 3 * X + X ^ 2)) /
        (X * (X + 1) * (X + 2)) := by
    have h1 : X + 1 ≠ 0 := by intro h; linarith only [hl, h]
    have h2 : X + 2 ≠ 0 := by intro h; linarith only [hl, h]
    rw [hs]; field_simp; ring
  rw [hd, abs_div, abs_mul, abs_mul, abs_of_pos (by linarith only [hl] : 0 < X + 1),
    abs_of_pos (by linarith only [hl] : 0 < X + 2), div_le_div_iff₀ (by
    have : 0 < X + 1 := by linarith only [hl]
    have : 0 < X + 2 := by linarith only [this]
    positivity) hXa]
  have hden : 2 * (1 - 1 / 2 ^ 17) ≤ (X + 1) * (X + 2) := by
    have e : (X + 1) * (X + 2) = X ^ 2 + 3 * X + 2 := by ring
    have := sq_nonneg X
    linarith
  have hb : 1 / 2 ^ 60 + |X| * (1 / 2 ^ 35) ≤ 1 / 2 ^ 60 + 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_right hX (show (0 : ℝ) ≤ 1 / 2 ^ 35 by norm_num); linarith only [this]
  calc |Real.Gamma (3 + X) - (1 - ↑cG * X + ↑cA * X ^ 2) * (2 + 3 * X + X ^ 2)| * |X|
      ≤ (1 / 2 ^ 60 + 1 / 2 ^ 53) * |X| := mul_le_mul_of_nonneg_right (hnum.trans hb) hXa.le
    _ ≤ 1 / 2 ^ 53 * (|X| * (2 * (1 - 1 / 2 ^ 17))) := by linarith [abs_nonneg X]
    _ ≤ 1 / 2 ^ 53 * (|X| * ((X + 1) * (X + 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden hXa.le) (by norm_num)
    _ = 1 / 2 ^ 53 * (|X| * (X + 1) * (X + 2)) := by ring

/-- A nonzero binary32 is at least `2^-149`. -/
theorem abs_ge_of_ne_zero {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val hx
  rw [hv] at h0 ⊢
  have hn : n ≠ 0 := fun h => h0 (by rw [h]; simp)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [this]
  nlinarith [show (0 : ℝ) < 2 ^ (-149 : ℤ) by positivity]

private theorem p1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast

private theorem hu53 : u = 1 / 2 ^ 53 := by unfold u; norm_num
private theorem hη1075 : 0 ≤ η ∧ η ≤ 1 / 2 ^ 1075 := by unfold η; constructor <;> norm_num
private theorem hcA : (cA : ℝ) = 1113578053001903 / 1125899906842624 := by unfold cA; push_cast; ring
private theorem hcG : (cG : ℝ) = 5199096506725913 / 9007199254740992 := by unfold cG; push_cast; ring

private theorem tl_a {va p : ℝ} (hae : |va - p| ≤ 2 * u * |p| + 2 * η) (hp : |p| ≤ 1 / 2 ^ 18) :
    |va - cG| ≤ 1 := by
  rw [hu53] at hae
  have h1 := abs_sub_abs_le_abs_sub va p
  have h2 : 2 * (1 / 2 ^ 53) * |p| ≤ 1 / 2 ^ 18 := by linarith [abs_nonneg p]
  have h3 := abs_sub va (cG : ℝ)
  rw [hcG, abs_of_pos (by norm_num : (0 : ℝ) < 5199096506725913 / 9007199254740992)] at h3
  rw [hcG]
  linarith [hη1075.2]

private theorem tl_s {vs va : ℝ} (hse : |vs - (va - cG)| ≤ 2 * u * |va - cG| + 2 * η)
    (hsG : |va - cG| ≤ 1) : |vs| ≤ 2 := by
  rw [hu53] at hse
  have h1 := abs_sub_abs_le_abs_sub vs (va - cG)
  have h2 : 2 * (1 / 2 ^ 53) * |va - cG| ≤ 1 / 2 := by linarith [abs_nonneg (va - cG)]
  linarith [hη1075.2]

private theorem tl_q {vq X I : ℝ} (hqe : |vq - 1 / X| ≤ 2 * u * I) (hI : I = |1 / X|) (hI0 : 0 ≤ I) :
    |vq| ≤ 2 * I := by
  rw [hu53] at hqe
  have h1 := abs_sub_abs_le_abs_sub vq (1 / X)
  have h2 : 2 * (1 / 2 ^ 53) * I ≤ I := by linarith
  rw [← hI] at h1
  linarith only [hqe, h1, h2]

/-- The arithmetic of the tiny path's error. -/
private theorem tl_total {X I g vq va vs vy : ℝ} (hI : I = |1 / X|) (hI18 : 2 ^ 18 ≤ I)
    (hqe : |vq - 1 / X| ≤ 2 * u * I)
    (hae : |va - cA * X| ≤ 2 * u * |(cA : ℝ) * X| + 2 * η) (hAX : |(cA : ℝ) * X| ≤ 1 / 2 ^ 18)
    (hse : |vs - (va - cG)| ≤ 2 * u * |va - cG| + 2 * η)
    (hye : |vy - (vq + vs)| ≤ 2 * u * |vq + vs| + 2 * η)
    (hr : |g - (1 / X - cG + cA * X)| ≤ u * I) :
    |vy - g| ≤ 1 / 2 ^ 50 * |g| := by
  have hu := hu53
  have hη := hη1075
  have hsG := tl_a hae hAX
  have hs1 := tl_s hse hsG
  have hq1 := tl_q hqe hI (by linarith only [hI18])
  rw [hu] at hqe hae hse hye hr
  clear hu
  -- |T| ≥ I - 1
  have hT : I - 1 ≤ |1 / X - cG + cA * X| := by
    have h1 := abs_sub_abs_le_abs_sub (1 / X) ((cG : ℝ) - cA * X)
    have h2 : |(cG : ℝ) - cA * X| ≤ 1 := by
      have := abs_sub (cG : ℝ) (cA * X)
      rw [hcG, abs_of_pos (by norm_num : (0 : ℝ) < 5199096506725913 / 9007199254740992)] at this
      rw [hcG]; linarith only [hAX, this]
    rw [show 1 / X - cG + cA * X = 1 / X - (cG - cA * X) by ring]
    linarith only [hI, h1, h2]
  have hΓ : I - 1 - 1 / 2 ^ 53 * I ≤ |g| := by
    have h1 := abs_sub_abs_le_abs_sub (1 / X - cG + cA * X) g
    rw [abs_sub_comm] at h1
    linarith only [hr, hT, h1]
  have e : vy - g = (vy - (vq + vs)) + (vq - 1 / X) + (vs - (va - cG)) + (va - cA * X) -
      (g - (1 / X - cG + cA * X)) := by ring
  have hsum : |vy - g| ≤ (2 * (1 / 2 ^ 53) * |vq + vs| + 2 * η) + 2 * (1 / 2 ^ 53) * I +
      (2 * (1 / 2 ^ 53) * |va - cG| + 2 * η) + (2 * (1 / 2 ^ 53) * |(cA : ℝ) * X| + 2 * η) +
      1 / 2 ^ 53 * I := by
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine add_le_add ?_ hr
    refine (abs_add_le _ _).trans (add_le_add ?_ hae)
    refine (abs_add_le _ _).trans (add_le_add ?_ hse)
    exact (abs_add_le _ _).trans (add_le_add hye hqe)
  have hqs : |vq + vs| ≤ 2 * I + 2 := (abs_add_le _ _).trans (by linarith only [hs1, hq1])
  have hu0 : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53) := by norm_num
  have b1 : 2 * (1 / 2 ^ 53) * |vq + vs| ≤ 2 * (1 / 2 ^ 53) * (2 * I + 2) :=
    mul_le_mul_of_nonneg_left hqs hu0
  have b2 : 2 * (1 / 2 ^ 53) * |va - cG| ≤ 2 * (1 / 2 ^ 53) := by
    have := mul_le_mul_of_nonneg_left hsG hu0; linarith only [this]
  have b3 : 2 * (1 / 2 ^ 53) * |(cA : ℝ) * X| ≤ 2 * (1 / 2 ^ 53) := by
    have := mul_le_mul_of_nonneg_left hAX hu0
    have : 2 * (1 / 2 ^ 53) * (1 / 2 ^ 18) ≤ (2 * (1 / 2 ^ 53) : ℝ) := by norm_num
    linarith
  have hfin : (2 * (1 / 2 ^ 53) * (2 * I + 2) + 2 * η) + 2 * (1 / 2 ^ 53) * I +
      (2 * (1 / 2 ^ 53) + 2 * η) + (2 * (1 / 2 ^ 53) + 2 * η) + 1 / 2 ^ 53 * I ≤
      1 / 2 ^ 50 * (I - 1 - 1 / 2 ^ 53 * I) := by
    have : η * 6 ≤ 1 / 2 ^ 1000 := by linarith [hη.2]
    linarith
  have := mul_le_mul_of_nonneg_left hΓ (show (0 : ℝ) ≤ 1 / 2 ^ 50 by norm_num)
  linarith only [hsum, b1, b2, b3, hfin, this]

/-- **The tiny path in any mode**: for `0 < |x| < 2^-18`, within `2^-50·|Γ(x)|` of `Γ(x)`. -/
theorem tiny_err (m : Mode) {G : TMod} (hT : TinyOK G) {x : Binary32} (hx : F32.Fin32 x)
    (hX0 : F32.val x ≠ 0) (hX : |F32.val x| < 1 / 2 ^ 18) :
    Fin64 (tinyM m (extM m x)) ∧
      |val (tinyM m (extM m x)) - Real.Gamma (F32.val x)| ≤ 1 / 2 ^ 50 * |Real.Gamma (F32.val x)| := by
  set X := F32.val x with hXd
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  rw [← hXd] at hzv
  obtain ⟨h1f, h1v⟩ := wOne_spec
  obtain ⟨hAf, hAv⟩ := wA_spec
  obtain ⟨hGf, hGv⟩ := wG_spec
  have hXa : 0 < |X| := abs_pos.2 hX0
  have hXlo := abs_ge_of_ne_zero hx hX0
  rw [← hXd] at hXlo
  set I := |1 / X| with hId
  have hI18 : 2 ^ 18 ≤ I := by
    rw [hId, abs_div, abs_one, le_div_iff₀ hXa]; linarith only [hX]
  have hI149 : I ≤ 2 ^ 149 := by
    rw [hId, abs_div, abs_one, div_le_iff₀ hXa]
    have := mul_le_mul_of_nonneg_left hXlo (show (0 : ℝ) ≤ 2 ^ 149 by norm_num)
    linarith only [this]
  obtain ⟨hqf, hqe⟩ := divM_relErr m h1f hzf (by rw [hzv]; exact hX0)
    (by rw [h1v, hzv, ← hId]
        have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by norm_num
        linarith only [hI18, this])
    (by rw [h1v, hzv, ← hId, p1023]
        have : (2 : ℝ) ^ 149 ≤ 2 ^ 1023 := by norm_num
        linarith only [hI149])
  rw [h1v, hzv, ← hId] at hqe
  have hAX : |(cA : ℝ) * X| ≤ 1 / 2 ^ 18 := by
    rw [abs_mul, hcA, abs_of_pos (by norm_num)]
    have := mul_le_mul_of_nonneg_left hX.le
      (show (0 : ℝ) ≤ 1113578053001903 / 1125899906842624 by norm_num)
    have h2 : (1113578053001903 / 1125899906842624 : ℝ) * (1 / 2 ^ 18) ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [this]
  obtain ⟨haf, hae⟩ := mulM_err m hAf hzf (by
    rw [hAv, hzv, p1023]; have : (1 : ℝ) / 2 ^ 18 ≤ 2 ^ 1023 := by norm_num
    linarith only [hAX])
  rw [hAv, hzv] at hae
  have hsG := tl_a hae hAX
  obtain ⟨hsf, hse⟩ := subM_err m haf hGf (by
    rw [hGv, p1023]; have : (1 : ℝ) ≤ 2 ^ 1023 := by norm_num
    linarith only [hsG])
  rw [hGv] at hse
  have hs1 := tl_s hse hsG
  have hq1 := tl_q hqe hId (abs_nonneg _)
  obtain ⟨hyf, hye⟩ := addM_err m hqf hsf (by
    rw [p1023]
    refine (abs_add_le _ _).trans ?_
    have : (2 : ℝ) * 2 ^ 149 + 2 ≤ 2 ^ 1023 := by norm_num
    linarith only [hI149, hs1, hq1])
  refine ⟨hyf, ?_⟩
  have hr := tiny_real hT hX0 hX.le
  have hr' : |Real.Gamma X - (1 / X - cG + cA * X)| ≤ u * I := by
    rw [hu53]
    have : 1 / 2 ^ 53 / |X| = 1 / 2 ^ 53 * I := by
      rw [hId, abs_div, abs_one]; ring
    rw [this] at hr; exact hr
  exact tl_total hId hI18 hqe hae hAX hse hye hr'

end Mathri.Tgamma
