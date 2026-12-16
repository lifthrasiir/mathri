/-
The small arms of the binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN`, rounded
(`u = 2^-24`):

* `odd_spec`: `ahOdd Q a = RN(fma(RN(a·RN(a²)), Q(RN(a²)), a))` within `8u·a` of
  `a·(1 + a²·Q(a²))`, for `2^-12 ≤ a ≤ 1/4`;
* `acs_spec`: `ahAcS R x` within `16u·√(2t)` of `√(2t)·(1 + t·R(t))`, `t = x - 1 ≤ 1/4` exact;
* `sq2_spec`: `agAcS x = RN(√RN(t + t))` within `2u·√(2t)`.

And `small_comb`, which turns the bounds against `a` into bounds relative to the function.
-/
module

public import Mathri.Asinh.F32.Pn.Fn
public import Mathri.Asinh.F32.Pn.FitReal
public import Mathri.Asinh.F32.P2.Ops
import Mathri.Asinh.F32.Pn.Ker
import Mathri.Log2.F32.PnKernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `Q` is `6`-Lipschitz on `|t| ≤ 1/2`, for coefficients at most `3/2`. -/
private theorem hornR_lip : ∀ (ws : List Nat) (qs : List ℚ), lp32Dec ws qs = true →
    ∀ {t s : ℝ}, |t| ≤ 1 / 2 → |s| ≤ 1 / 2 →
      |hornR (qR qs) t - hornR (qR qs) s| ≤ 6 * |t - s|
  | [], [], _, _, _, _, _ => by simp [qR, hornR]
  | [], _ :: _, hd, _, _, _, _ => by simp [lp32Dec] at hd
  | _ :: _, [], hd, _, _, _, _ => by simp [lp32Dec] at hd
  | w :: ws, q :: qs, hd, t, s, ht, hs => by
    have hd' := hd
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd'
    have ih := hornR_lip ws qs hd'.2 ht hs
    have hb := hornR_small ws qs hd'.2 ht
    simp only [qR, List.map_cons, hornR] at ih hb ⊢
    set Ht := hornR (List.map (fun q : ℚ => (q : ℝ)) qs) t
    set Hs := hornR (List.map (fun q : ℚ => (q : ℝ)) qs) s
    have e : (q : ℝ) + t * Ht - (q + s * Hs) = (t - s) * Ht + s * (Ht - Hs) := by ring
    rw [e]
    have h1 := abs_add_le ((t - s) * Ht) (s * (Ht - Hs))
    rw [abs_mul, abs_mul] at h1
    have h2 : |t - s| * |Ht| ≤ |t - s| * 3 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have h3 : |s| * |Ht - Hs| ≤ 1 / 2 * (6 * |t - s|) :=
      mul_le_mul hs ih (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, h3]

/-! ## The odd arm -/

/-- The odd arm on reals: `z = m·P + A` within `3u·A` of `A + A³·H(A²)`. -/
private theorem odd_real {A t m P Ht H0 v : ℝ} (hA0 : 0 < A) (hA : A ≤ 1 / 4) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2 ^ 23) (ht : |t - A * A| ≤ v * (A * A)) (hm : |m - A * t| ≤ v * (A * t))
    (hP : |P - Ht| ≤ 1 / 2 ^ 21) (hHt : |Ht| ≤ 3) (hL : |Ht - H0| ≤ 6 * |t - A * A|) :
    |m * P + A - (A + A * A * A * H0)| ≤ 3 * (1 / 2 ^ 24) * A := by
  have hAA : A * A ≤ 1 / 16 := by nlinarith only [hA0, hA]
  have hAA0 : 0 < A * A := mul_pos hA0 hA0
  have hB0 : 0 < A * A * A := mul_pos hAA0 hA0
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have hvA : v * (A * A) ≤ A * A := by
    have := mul_le_mul_of_nonneg_right (hv.trans (by norm_num : (1 : ℝ) / 2 ^ 23 ≤ 1)) hAA0.le
    linarith only [this]
  have ht0 : 0 ≤ t := by linarith only [ht1, hvA]
  have ht2' : t ≤ 2 * (A * A) := by linarith only [ht2, hvA]
  -- `|m - A³| ≤ 3v·A³`
  have hAt : A * t ≤ 2 * (A * A * A) := by
    have := mul_le_mul_of_nonneg_left ht2' hA0.le; linarith only [this]
  have e1 : |m - A * A * A| ≤ 3 * v * (A * A * A) := by
    have h1 : |A * t - A * A * A| ≤ v * (A * A * A) := by
      rw [show A * t - A * A * A = A * (t - A * A) by ring, abs_mul, abs_of_pos hA0]
      have := mul_le_mul_of_nonneg_left ht hA0.le
      linarith only [this]
    have h2 : v * (A * t) ≤ v * (2 * (A * A * A)) := mul_le_mul_of_nonneg_left hAt hv0
    have := abs_sub_le m (A * t) (A * A * A)
    linarith only [this, h1, h2, hm]
  have hP4 : |P| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub P Ht; linarith only [this, hP, hHt]
  have hPH : |P - H0| ≤ 1 / 2 ^ 21 + 6 * (v * (1 / 16)) := by
    have h1 : 6 * |t - A * A| ≤ 6 * (v * (1 / 16)) := by
      have := mul_le_mul_of_nonneg_left hAA hv0; linarith only [this, ht]
    have := abs_sub_le P Ht H0
    linarith only [this, hP, hL, h1]
  have e : m * P + A - (A + A * A * A * H0) = (m - A * A * A) * P + A * A * A * (P - H0) := by ring
  rw [e]
  have h1 := abs_add_le ((m - A * A * A) * P) (A * A * A * (P - H0))
  rw [abs_mul, abs_mul, abs_of_pos hB0] at h1
  have h2 : |m - A * A * A| * |P| ≤ 3 * v * (A * A * A) * 4 :=
    mul_le_mul e1 hP4 (abs_nonneg _) (by positivity)
  have h3 : A * A * A * |P - H0| ≤ A * A * A * (1 / 2 ^ 21 + 6 * (v * (1 / 16))) :=
    mul_le_mul_of_nonneg_left hPH hB0.le
  have h4 : A * A * A ≤ A * (1 / 16) := by
    have := mul_le_mul_of_nonneg_right hAA hA0.le; linarith only [this]
  have h5 : 3 * v * (A * A * A) * 4 + A * A * A * (1 / 2 ^ 21 + 6 * (v * (1 / 16))) =
      (A * A * A) * (12 * v + 1 / 2 ^ 21 + 3 / 8 * v) := by ring
  have h6 : (A * A * A) * (12 * v + 1 / 2 ^ 21 + 3 / 8 * v) ≤
      (A * (1 / 16)) * (12 * (1 / 2 ^ 23) + 1 / 2 ^ 21 + 3 / 8 * (1 / 2 ^ 23)) :=
    mul_le_mul h4 (by linarith only [hv]) (by positivity) (by positivity)
  have h7 : (A * (1 / 16)) * (12 * (1 / 2 ^ 23) + 1 / 2 ^ 21 + 3 / 8 * (1 / 2 ^ 23)) ≤
      3 * (1 / 2 ^ 24) * A := by
    have : (1 / 16 : ℝ) * (12 * (1 / 2 ^ 23) + 1 / 2 ^ 21 + 3 / 8 * (1 / 2 ^ 23)) ≤ 3 * (1 / 2 ^ 24) := by
      norm_num
    nlinarith only [this, hA0]
  linarith only [h1, h2, h3, h5, h6, h7]

set_option maxHeartbeats 400000 in
/-- **The odd arm**: within `8u·a` of `a·(1 + a²·Q(a²))`. -/
theorem odd_spec {ws : List Nat} {Q : List ℚ} (hne : ws ≠ []) (hd : lp32Dec ws Q = true)
    {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a) (ha2 : val a ≤ 1 / 4) :
    Fin32 (ahOdd ws a) ∧
      |val (ahOdd ws a) - val a * (1 + val a ^ 2 * hornR (qR Q) (val a ^ 2))| ≤
        8 * (1 / 2 ^ 24) * val a := by
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have hAA : A * A ≤ 1 / 16 := by nlinarith only [hA0, ha2]
  have hAA1 : 1 / 2 ^ 24 ≤ A * A := by nlinarith only [ha1]
  have T : (1 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have s100 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 60 := by norm_num
  -- `t = RN(a²)`
  have ft : Fin32 (a * a) := mul_fin fa fa (by
    rw [abs_of_nonneg (by positivity)]; linarith only [hAA, T])
  have et : |val (a * a) - A * A| ≤ vr * (A * A) := by
    rw [mul_val ft]
    have := rel32' (z := A * A) (by linarith only [hAA1, s100, show (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 24 by norm_num])
    rwa [abs_of_pos (by positivity : 0 < A * A)] at this
  set t := a * a
  obtain ⟨ht1, ht2⟩ := abs_le.1 et
  have hvA : vr * (A * A) ≤ A * A / 2 := by
    have := mul_le_mul_of_nonneg_right (hvr.trans (by norm_num : (1 : ℝ) / 2 ^ 23 ≤ 1 / 2))
      (by positivity : (0 : ℝ) ≤ A * A)
    linarith only [this]
  have ht0 : A * A / 2 ≤ val t := by linarith only [ht1, hvA]
  have ht2' : val t ≤ 1 / 8 := by linarith only [ht2, hvA, hAA]
  -- `m = RN(a·t)`
  have hAt0 : 0 < A * val t := mul_pos hA0 (by linarith only [ht0, hAA1])
  have hAt1 : A * val t ≤ 1 := by nlinarith only [ha2, ht2', hA0]
  have fm : Fin32 (a * t) := mul_fin fa ft (by rw [abs_of_pos hAt0]; linarith only [hAt1, T])
  have em : |val (a * t) - A * val t| ≤ vr * (A * val t) := by
    rw [mul_val fm]
    have h3 : (1 : ℝ) / 2 ^ 60 ≤ A * val t := by
      have : (1 : ℝ) / 2 ^ 12 * (1 / 2 ^ 25) ≤ A * val t :=
        mul_le_mul ha1 (by linarith only [ht0, hAA1]) (by norm_num) hA0.le
      linarith only [this, show (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 12 * (1 / 2 ^ 25) by norm_num]
    have := rel32' (z := A * val t) (by linarith only [h3, s100])
    rwa [abs_of_pos hAt0] at this
  -- `P = Q(t)`
  have hta : |val t| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith only [ht0, hAA1])]; linarith only [ht2']
  obtain ⟨fP, eP, hH⟩ := lp32Horn_spec ft hta ws Q hne hd
  have hL := hornR_lip ws Q hd hta (s := A * A) (by rw [abs_of_pos (by positivity)]; linarith only [hAA])
  have hz := odd_real hA0 ha2 hvr0 hvr et em eP hH hL
  -- `y = RN(m·P + a)`
  have hz1 : |val (a * t) * val (lp32Horn t ws) + A| ≤ 2 := by
    have h := abs_sub_abs_le_abs_sub (val (a * t) * val (lp32Horn t ws) + A)
      (A + A * A * A * hornR (qR Q) (A * A))
    have h2 : |A + A * A * A * hornR (qR Q) (A * A)| ≤ 1 := by
      have hH0 := hornR_small ws Q hd (t := A * A) (by rw [abs_of_pos (by positivity)]; linarith only [hAA])
      have := abs_add_le A (A * A * A * hornR (qR Q) (A * A))
      rw [abs_mul (A * A * A), abs_of_pos (by positivity : 0 < A * A * A), abs_of_pos hA0] at this
      have h3 : A * A * A * |hornR (qR Q) (A * A)| ≤ 1 / 64 * 3 :=
        mul_le_mul (by nlinarith only [hAA, ha2, hA0]) hH0 (abs_nonneg _) (by norm_num)
      linarith only [this, h3, ha2]
    have : 3 * (1 / 2 ^ 24) * A ≤ 1 := by nlinarith only [ha2, hA0]
    linarith only [h, h2, hz, this]
  have fy : Fin32 (ahOdd ws a) := by
    unfold ahOdd; exact fma_fin fm fP fa (by linarith only [hz1, T])
  refine ⟨fy, ?_⟩
  have vy : val (ahOdd ws a) = Model.roundAt fmt (val (a * t) * val (lp32Horn t ws) + A) := by
    unfold ahOdd; exact fma_val fy
  set Y := A + A * A * A * hornR (qR Q) (A * A)
  set z := val (a * t) * val (lp32Horn t ws) + A
  have hzY : |z - Y| ≤ 3 * (1 / 2 ^ 24) * A := hz
  have hY : A / 2 ≤ |z| := by
    have hH0 := hornR_small ws Q hd (t := A * A) (by rw [abs_of_pos (by positivity)]; linarith only [hAA])
    have h3 : |A * A * A * hornR (qR Q) (A * A)| ≤ A * (3 / 16) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < A * A * A)]
      have h4 : A * A * A ≤ A * (1 / 16) := by
        have := mul_le_mul_of_nonneg_right hAA hA0.le; linarith only [this]
      calc A * A * A * |hornR (qR Q) (A * A)| ≤ A * (1 / 16) * 3 :=
            mul_le_mul h4 hH0 (abs_nonneg _) (by positivity)
        _ = A * (3 / 16) := by ring
    have h5 : 3 * (1 / 2 ^ 24) * A ≤ A / 16 := by nlinarith only [hA0]
    have := abs_sub_abs_le_abs_sub Y z
    have h6 : A - A * (3 / 16) ≤ |Y| := by
      have := abs_sub_abs_le_abs_sub A (-(A * A * A * hornR (qR Q) (A * A)))
      rw [abs_neg, abs_of_pos hA0] at this
      have e : A - -(A * A * A * hornR (qR Q) (A * A)) = Y := by ring
      rw [e] at this
      linarith only [this, h3]
    rw [abs_sub_comm] at this
    linarith only [this, h6, h5, hzY]
  have ey := rel32 (z := z) (by
    linarith only [hY, ha1, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / 2 by norm_num])
  have hzA : |z| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub z Y
    have hH0 := hornR_small ws Q hd (t := A * A) (by rw [abs_of_pos (by positivity)]; linarith only [hAA])
    have h3 : |Y| ≤ A + A * (3 / 16) := by
      have := abs_add_le A (A * A * A * hornR (qR Q) (A * A))
      rw [abs_mul (A * A * A), abs_of_pos (by positivity : 0 < A * A * A), abs_of_pos hA0] at this
      have h4 : A * A * A ≤ A * (1 / 16) := by
        have := mul_le_mul_of_nonneg_right hAA hA0.le; linarith only [this]
      have h5 : A * A * A * |hornR (qR Q) (A * A)| ≤ A * (1 / 16) * 3 :=
        mul_le_mul h4 hH0 (abs_nonneg _) (by positivity)
      linarith only [this, h5]
    have h5 : 3 * (1 / 2 ^ 24) * A ≤ A / 16 := by nlinarith only [hA0]
    linarith only [this, h3, hzY, h5]
  rw [vy]
  have e2 : A * (1 + A ^ 2 * hornR (qR Q) (A ^ 2)) = Y := by simp only [Y, sq]; ring
  rw [e2]
  have := abs_sub_le (Model.roundAt fmt z) z Y
  have h7 : vr * |z| ≤ 1 / 2 ^ 23 * (2 * A) := mul_le_mul hvr hzA (abs_nonneg _) (by norm_num)
  linarith only [this, ey, h7, hzY, hA0]

/-! ## The small arm of `acosh` -/

/-- The small arm of `acosh` on reals. -/
private theorem acs_real {S s t m P H v : ℝ} (hS0 : 0 < S) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2 ^ 23) (hs : |s - S| ≤ 16 / 10 * v * S) (hm : |m - s * t| ≤ v * |s * t|)
    (hP : |P - H| ≤ 1 / 2 ^ 21) (hH : |H| ≤ 3) :
    |m * P + s - (S + S * t * H)| ≤ 10 * (1 / 2 ^ 24) * S := by
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hvS0 : 0 ≤ v * S := mul_nonneg hv0 hS0.le
  have hvS : v * S ≤ 1 / 2 ^ 23 * S := mul_le_mul_of_nonneg_right hv hS0.le
  have hs0 : 0 ≤ s := by linarith only [hs1, hvS, hS0]
  have hsS : s ≤ 2 * S := by linarith only [hs2, hvS, hS0]
  have hst : s * t ≤ (1 + 2 / 2 ^ 23) * S * (1 / 4) :=
    mul_le_mul (by linarith only [hs2, hvS, hS0]) ht ht0 (by positivity)
  -- `|m - S·t| ≤ 0.66v·S`
  have e1 : |m - S * t| ≤ 66 / 100 * (v * S) := by
    have h1 : |s * t - S * t| ≤ 16 / 10 * v * S * (1 / 4) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul hs ht ht0 (by positivity)
    have h2 : v * |s * t| ≤ v * ((1 + 2 / 2 ^ 23) * S * (1 / 4)) := by
      rw [abs_of_nonneg (mul_nonneg hs0 ht0)]; exact mul_le_mul_of_nonneg_left hst hv0
    have := abs_sub_le m (s * t) (S * t)
    linarith only [this, h1, h2, hm, hvS0]
  have hP4 : |P| ≤ 31 / 10 := by
    have := abs_sub_abs_le_abs_sub P H; linarith only [this, hP, hH]
  have e : m * P + s - (S + S * t * H) = (m - S * t) * P + S * t * (P - H) + (s - S) := by ring
  rw [e]
  have h1 := abs_add_le ((m - S * t) * P + S * t * (P - H)) (s - S)
  have h2 := abs_add_le ((m - S * t) * P) (S * t * (P - H))
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hS0.le ht0)] at h2
  have h3 : |m - S * t| * |P| ≤ 66 / 100 * (v * S) * (31 / 10) :=
    mul_le_mul e1 hP4 (abs_nonneg _) (by positivity)
  have h4 : S * t * |P - H| ≤ S * (1 / 4) * (1 / 2 ^ 21) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ht hS0.le) hP (abs_nonneg _) (by positivity)
  linarith only [h1, h2, h3, h4, hs, hvS, hS0]

/-- `RN(√RN(t + t))` within `1.6v·√(2t)`, `t ≥ 2^-24`. -/
private theorem sq2_step {t : Binary32} (ft : Fin32 t) (ht1 : 1 / 2 ^ 24 ≤ val t) (ht2 : val t ≤ 1) :
    Fin32 (ExecFloat.Binary.sqrt (t + t)) ∧
      |val (ExecFloat.Binary.sqrt (t + t)) - √(2 * val t)| ≤ 16 / 10 * vr * √(2 * val t) := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have f2 : Fin32 (t + t) := add_fin ft ft (by
    rw [abs_of_nonneg (by linarith only [ht1])]
    have : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [ht2, this])
  have e2 : |val (t + t) - 2 * val t| ≤ 1 * vr * (2 * val t) := by
    rw [add_val f2, one_mul, show val t + val t = 2 * val t by ring]
    have := rel32' (z := 2 * val t) (by
      linarith only [ht1, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 24 by norm_num])
    rwa [abs_of_pos (by linarith only [ht1] : (0 : ℝ) < 2 * val t)] at this
  obtain ⟨h2a, -⟩ := rel_bounds32 (by linarith only [ht1]) hvr0 hvr (by norm_num) e2
  have h20 : 0 ≤ val (t + t) := by linarith only [h2a, ht1]
  have es1 := sqrt_step32 (k' := 1 / 2 + 1 / 2 ^ 16) (by linarith only [ht1]) hvr0 hvr
    (by norm_num) (by norm_num) (by norm_num) e2
  have hsq : 1 / 2 ^ 12 ≤ √(2 * val t) := by
    rw [show (1 : ℝ) / 2 ^ 12 = √(1 / 2 ^ 24) by
      rw [show (1 : ℝ) / 2 ^ 24 = (1 / 2 ^ 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [ht1])
  obtain ⟨hs1a, -⟩ := rel_bounds32 (by linarith only [hsq]) hvr0 hvr (by norm_num) es1
  refine ⟨sqrt_fin f2 h20, ?_⟩
  rw [sqrt_val f2 h20]
  refine rn_step32 (by linarith only [hsq]) hvr0 hvr (by norm_num) (by norm_num) es1 ?_
  exact rel32 (by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith only [hs1a, hsq, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / 2 by norm_num])

/-- `t = x - 1` exact for `1 + 2^-23 ≤ x ≤ 5/4`. -/
private theorem acs_t {x : Binary32} (fx : Fin32 x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x) (hx2 : val x ≤ 5 / 4) :
    Fin32 (x - d32 Log2.wOne32) ∧ val (x - d32 Log2.wOne32) = val x - 1 := by
  obtain ⟨f, v, -⟩ := ah_f fx (by linarith only [hx1]) (by linarith only [hx2])
  exact ⟨f, v⟩

/-- **The small arm of `acosh`**: within `16u·√(2t)` of `√(2t)·(1 + t·R(t))`. -/
theorem acs_spec {ws : List Nat} {R : List ℚ} (hne : ws ≠ []) (hd : lp32Dec ws R = true)
    {x : Binary32} (fx : Fin32 x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x) (hx2 : val x ≤ 5 / 4) :
    Fin32 (ahAcS ws x) ∧
      |val (ahAcS ws x) - √(2 * (val x - 1)) * (1 + (val x - 1) * hornR (qR R) (val x - 1))| ≤
        16 * (1 / 2 ^ 24) * √(2 * (val x - 1)) := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (4 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  obtain ⟨ft, vt⟩ := acs_t fx hx1 hx2
  set t := x - d32 Log2.wOne32
  set τ := val x - 1
  have hτ1 : 1 / 2 ^ 23 ≤ τ := by linarith only [hx1]
  have hτ2 : τ ≤ 1 / 4 := by linarith only [hx2]
  obtain ⟨fs, es⟩ := sq2_step ft (by rw [vt]; linarith only [hτ1, show (1 : ℝ) / 2 ^ 24 ≤ 1 / 2 ^ 23 by norm_num])
    (by rw [vt]; linarith only [hτ2])
  rw [vt] at es
  set s := ExecFloat.Binary.sqrt (t + t)
  set S := √(2 * τ)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith only [hτ1])
  have hS1 : S ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith only [hτ2]
  have hS12 : 1 / 2 ^ 12 ≤ S := by
    rw [show (1 : ℝ) / 2 ^ 12 = √(1 / 2 ^ 24) by
      rw [show (1 : ℝ) / 2 ^ 24 = (1 / 2 ^ 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [hτ1])
  obtain ⟨hsa, hsb⟩ := rel_bounds32 hS0.le hvr0 hvr (by norm_num) es
  -- `m = RN(s·t)`
  have hst0 : 0 < val s * τ := mul_pos (by linarith only [hsa, hS0]) (by linarith only [hτ1])
  have hst1 : val s * τ ≤ 1 := by nlinarith only [hsb, hS1, hτ2, hτ1, hS0]
  have fm : Fin32 (s * t) := mul_fin fs ft (by rw [vt, abs_of_pos hst0]; linarith only [hst1, T])
  have em : |val (s * t) - val s * τ| ≤ vr * |val s * τ| := by
    rw [mul_val fm, vt]
    refine rel32 ?_
    rw [abs_of_pos hst0]
    have : 1 / 2 ^ 12 / 2 * (1 / 2 ^ 23) ≤ val s * τ :=
      mul_le_mul (by linarith only [hsa, hS12]) hτ1 (by norm_num) (by linarith only [hsa, hS0])
    linarith only [this, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / 2 * (1 / 2 ^ 23) by norm_num]
  -- `P = R(t)`
  have hta : |val t| ≤ 1 / 2 := by rw [vt, abs_of_pos (by linarith only [hτ1])]; linarith only [hτ2]
  obtain ⟨fP, eP, hH⟩ := lp32Horn_spec ft hta ws R hne hd
  rw [vt] at eP hH
  have hz := acs_real hS0 (by linarith only [hτ1]) hτ2 hvr0 hvr es em eP hH
  have hzS : |val (s * t) * val (lp32Horn t ws) + val s| ≤ 4 := by
    have h1 := abs_sub_abs_le_abs_sub (val (s * t) * val (lp32Horn t ws) + val s)
      (S + S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ)
    have h2 := abs_add_le S (S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ)
    rw [abs_mul, abs_mul, abs_of_pos hS0, abs_of_pos (by linarith only [hτ1] : 0 < τ)] at h2
    have h3 : S * τ * |hornR (R.map (fun q : ℚ => (q : ℝ))) τ| ≤ 1 * (1 / 4) * 3 :=
      mul_le_mul (mul_le_mul hS1 hτ2 (by linarith only [hτ1]) (by norm_num)) hH (abs_nonneg _)
        (by norm_num)
    have h4 : 10 * (1 / 2 ^ 24) * S ≤ 1 := by nlinarith only [hS1, hS0]
    linarith only [h1, h2, h3, h4, hz, hS1]
  have fy : Fin32 (ahAcS ws x) := by
    unfold ahAcS; exact fma_fin fm fP fs (by linarith only [hzS, T])
  refine ⟨fy, ?_⟩
  have vy : val (ahAcS ws x) = Model.roundAt fmt (val (s * t) * val (lp32Horn t ws) + val s) := by
    unfold ahAcS; exact fma_val fy
  set Y := S + S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ
  set z := val (s * t) * val (lp32Horn t ws) + val s
  have hY1 : |Y| ≤ S * (7 / 4) := by
    have h2 := abs_add_le S (S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ)
    rw [abs_mul, abs_mul, abs_of_pos hS0, abs_of_pos (by linarith only [hτ1] : 0 < τ)] at h2
    have h3 : S * τ * |hornR (R.map (fun q : ℚ => (q : ℝ))) τ| ≤ S * (1 / 4) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hτ2 hS0.le) hH (abs_nonneg _) (by positivity)
    linarith only [h2, h3]
  have hY0 : S / 4 ≤ |Y| := by
    have h3 : |S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ| ≤ S * (1 / 4) * 3 := by
      rw [abs_mul, abs_mul, abs_of_pos hS0, abs_of_pos (by linarith only [hτ1] : 0 < τ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hτ2 hS0.le) hH (abs_nonneg _) (by positivity)
    have := abs_sub_abs_le_abs_sub S (-(S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ))
    rw [abs_neg, abs_of_pos hS0, show S - -(S * τ * hornR (R.map (fun q : ℚ => (q : ℝ))) τ) = Y by
      simp only [Y]; ring] at this
    linarith only [this, h3]
  have h6 : 10 * (1 / 2 ^ 24) * S ≤ S / 8 := by nlinarith only [hS0]
  have hz0 : S / 8 ≤ |z| := by
    have := abs_sub_abs_le_abs_sub Y z
    rw [abs_sub_comm] at this
    linarith only [this, hY0, hz, h6]
  have hz2 : |z| ≤ 2 * S := by
    have := abs_sub_abs_le_abs_sub z Y
    linarith only [this, hY1, hz, h6]
  have ey := rel32 (z := z) (by
    linarith only [hz0, hS12, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 12 / 8 by norm_num])
  rw [vy]
  have e2 : S * (1 + τ * hornR (qR R) τ) = Y := by simp only [Y, qR]; ring
  rw [e2]
  have := abs_sub_le (Model.roundAt fmt z) z Y
  have h7 : vr * |z| ≤ 1 / 2 ^ 23 * (2 * S) := mul_le_mul hvr hz2 (abs_nonneg _) (by norm_num)
  linarith only [this, ey, h7, hz, hS0]

/-- **The small arm of the aggressive `acosh`**: `RN(√RN(t + t))` within `2u·√(2t)`. -/
theorem sq2_spec {x : Binary32} (fx : Fin32 x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x)
    (hx2 : val x ≤ 5 / 4) :
    Fin32 (agAcS x) ∧ |val (agAcS x) - √(2 * (val x - 1))| ≤ 2 * (1 / 2 ^ 24) * √(2 * (val x - 1)) := by
  obtain ⟨ft, vt⟩ := acs_t fx hx1 hx2
  obtain ⟨fs, es⟩ := sq2_step ft (by rw [vt]; linarith only [hx1, show (1 : ℝ) / 2 ^ 24 ≤ 1 / 2 ^ 23 by norm_num])
    (by rw [vt]; linarith only [hx2])
  rw [vt] at es
  refine ⟨fs, ?_⟩
  unfold agAcS
  have h : 16 / 10 * vr ≤ 2 * (1 / 2 ^ 24) := by rw [vr_eq]; norm_num
  have := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (2 * (val x - 1)))
  linarith only [es, this]

/-! ## Relative to the function -/

/-- Bounds against `A` into a bound relative to `F`: `y` within `e₁·A` of `Y`, `Y` within `e₂·A`
of `F`, `Y` within `d·A` of `A`. -/
theorem small_comb {y Y F A e1 e2 d : ℝ} (hA : 0 < A) (hd : d + e2 < 1)
    (h1 : |y - Y| ≤ e1 * A) (h2 : |Y - F| ≤ e2 * A) (h3 : |Y - A| ≤ d * A) :
    |y - F| ≤ (e1 + e2) / (1 - d - e2) * F := by
  have hF : (1 - d - e2) * A ≤ F := by
    obtain ⟨-, a1⟩ := abs_le.1 h2
    obtain ⟨b1, -⟩ := abs_le.1 h3
    linarith only [a1, b1]
  have hD : 0 < 1 - d - e2 := by linarith only [hd]
  have := abs_sub_le y Y F
  rw [div_mul_eq_mul_div, le_div_iff₀ hD]
  have e0 : 0 ≤ e1 + e2 := by
    have := (abs_nonneg _).trans h1
    have := (abs_nonneg _).trans h2
    nlinarith only [this, (abs_nonneg _).trans h1, hA]
  have h4 := mul_le_mul_of_nonneg_left hF e0
  nlinarith only [this, h1, h2, h4, hD]

end Mathri.Asinh
