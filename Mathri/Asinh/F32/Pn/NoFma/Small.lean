/-
The FMA-free small arms of the binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` of the moderate
tier, rounded (`u = 2^-24`), with the bounds of their FMA versions (`Mathri.Asinh.odd_spec`,
`acs_spec`):

* `oddn_spec`: `ahOddN Q a = RN(RN(RN(a·RN(a²))·Q(RN(a²))) + a)` within `8u·a` of
  `a·(1 + a²·Q(a²))`, for `2^-12 ≤ a ≤ 1/4`;
* `acsn_spec`: `ahAcSN R x` within `16u·√(2t)` of `√(2t)·(1 + t·R(t))`, `t = x - 1 ≤ 1/4` exact.

The product that the FMA saved costs at most `u·|a³·Q| ≤ u·a/4` (`u·√(2t)/2`), well within the
margins of the FMA bounds.
-/
module

public import Mathri.Asinh.F32.Pn.NoFma.Fn
public import Mathri.Asinh.F32.Pn.FitReal
import Mathri.Asinh.F32.Pn.Ker
import Mathri.Asinh.F32.Pn.Small
import Mathri.Log2.F32.NoFma.PnKernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `Q` is `6`-Lipschitz on `|t| ≤ 1/2`, for coefficients at most `3/2`. -/
private theorem hornRn_lip : ∀ (ws : List Nat) (qs : List ℚ), lp32Dec ws qs = true →
    ∀ {t s : ℝ}, |t| ≤ 1 / 2 → |s| ≤ 1 / 2 →
      |hornR (qR qs) t - hornR (qR qs) s| ≤ 6 * |t - s|
  | [], [], _, _, _, _, _ => by simp [qR, hornR]
  | [], _ :: _, hd, _, _, _, _ => by simp [lp32Dec] at hd
  | _ :: _, [], hd, _, _, _, _ => by simp [lp32Dec] at hd
  | w :: ws, q :: qs, hd, t, s, ht, hs => by
    have hd' := hd
    simp only [lp32Dec, Bool.and_eq_true, decide_eq_true_eq] at hd'
    have ih := hornRn_lip ws qs hd'.2 ht hs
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

/-- The odd arm on reals: `w + A`, `w = RN(m·P)`, within `2u·A` of `A + A³·H(A²)`. -/
private theorem oddn_real {A t m P Ht H0 w : ℝ} (hA1 : 1 / 2 ^ 12 ≤ A) (hA : A ≤ 1 / 4)
    (ht : |t - A * A| ≤ 1 / 2 ^ 24 * (A * A) + 1 / 2 ^ 150)
    (hm : |m - A * t| ≤ 1 / 2 ^ 24 * |A * t| + 1 / 2 ^ 150)
    (hP : |P - Ht| ≤ 7 / 2 ^ 24) (hHt : |Ht| ≤ 3) (hL : |Ht - H0| ≤ 6 * |t - A * A|)
    (hw : |w - m * P| ≤ 1 / 2 ^ 24 * |m * P| + 1 / 2 ^ 150) :
    |w + A - (A + A * A * A * H0)| ≤ 2 * (1 / 2 ^ 24) * A := by
  have hA0 : 0 < A := by linarith only [hA1]
  have hAA : A * A ≤ 1 / 16 := by nlinarith only [hA0, hA]
  have hAA1 : 1 / 2 ^ 24 ≤ A * A := by nlinarith only [hA1]
  set B := A * A * A with hBd
  have hB0 : 0 < B := by positivity
  have hB : B ≤ A / 16 := by
    have := mul_le_mul_of_nonneg_right hAA hA0.le; rw [hBd]; linarith only [this]
  have hB1 : 1 / 2 ^ 36 ≤ B := by
    have := mul_le_mul hAA1 hA1 (by norm_num) (by positivity)
    rw [hBd]; linarith only [this]
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 114 * B := by
    calc (1 : ℝ) / 2 ^ 150 = 1 / 2 ^ 114 * (1 / 2 ^ 36) := by norm_num
      _ ≤ 1 / 2 ^ 114 * B := mul_le_mul_of_nonneg_left hB1 (by norm_num)
  -- `t`
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have ht0 : 0 ≤ t := by linarith only [ht1, hAA1]
  have ht2' : t ≤ 2 * (A * A) := by linarith only [ht2, hAA1]
  have hAt0 : 0 ≤ A * t := mul_nonneg hA0.le ht0
  have hAt : A * t ≤ 2 * B := by
    have := mul_le_mul_of_nonneg_left ht2' hA0.le; rw [hBd]; linarith only [this]
  -- `|m - A³| ≤ 3u·A³ + 2η`
  have e0 : |A * t - B| ≤ 1 / 2 ^ 24 * B + A * (1 / 2 ^ 150) := by
    rw [show A * t - B = A * (t - A * A) by rw [hBd]; ring, abs_mul, abs_of_pos hA0]
    have := mul_le_mul_of_nonneg_left ht hA0.le
    rw [hBd]; linarith only [this]
  have hAη : A * (1 / 2 ^ 150) ≤ 1 / 2 ^ 150 := by
    have := mul_le_mul_of_nonneg_right hA (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 150); linarith only [this]
  have e1 : |m - B| ≤ 3 * (1 / 2 ^ 24) * B + 2 * (1 / 2 ^ 150) := by
    have := abs_sub_le m (A * t) B
    rw [abs_of_nonneg hAt0] at hm
    linarith only [this, hm, e0, hAt, hAη]
  have hm2 : |m| ≤ 2 * B := by
    have := abs_sub_abs_le_abs_sub m B
    rw [abs_of_pos hB0] at this
    linarith only [this, e1, hη, hB0]
  -- `P`
  have hP4 : |P| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub P Ht; linarith only [this, hP, hHt]
  have hPH : |P - H0| ≤ 7 / 2 ^ 24 + 6 * (1 / 2 ^ 24 * (1 / 16) + 1 / 2 ^ 150) := by
    have h1 : 6 * |t - A * A| ≤ 6 * (1 / 2 ^ 24 * (1 / 16) + 1 / 2 ^ 150) := by
      have := mul_le_mul_of_nonneg_left hAA (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
      linarith only [this, ht]
    have := abs_sub_le P Ht H0
    linarith only [this, hP, hL, h1]
  -- `m·P`
  have e2 : |m * P - B * H0| ≤ (3 * (1 / 2 ^ 24) * B + 2 * (1 / 2 ^ 150)) * 4 +
      B * (7 / 2 ^ 24 + 6 * (1 / 2 ^ 24 * (1 / 16) + 1 / 2 ^ 150)) := by
    rw [show m * P - B * H0 = (m - B) * P + B * (P - H0) by ring]
    have h1 := abs_add_le ((m - B) * P) (B * (P - H0))
    rw [abs_mul, abs_mul, abs_of_pos hB0] at h1
    have h2 : |m - B| * |P| ≤ (3 * (1 / 2 ^ 24) * B + 2 * (1 / 2 ^ 150)) * 4 :=
      mul_le_mul e1 hP4 (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hPH hB0.le
    linarith only [h1, h2, h3]
  have hmP : |m * P| ≤ 8 * B := by
    rw [abs_mul]
    have := mul_le_mul hm2 hP4 (abs_nonneg _) (by positivity); linarith only [this]
  have e3 : |w - m * P| ≤ 1 / 2 ^ 24 * (8 * B) + 1 / 2 ^ 150 := by
    have := mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [hw, this]
  rw [show w + A - (A + B * H0) = (w - m * P) + (m * P - B * H0) by ring]
  have h4 := abs_add_le (w - m * P) (m * P - B * H0)
  have hBη : B * (1 / 2 ^ 150) ≤ 1 / 2 ^ 150 := by
    have hB' : B ≤ 1 := by linarith only [hB, hA]
    have := mul_le_mul_of_nonneg_right hB' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 150)
    linarith only [this]
  linarith only [h4, e2, e3, hB, hη, hBη, hB0]

set_option maxHeartbeats 400000 in
/-- **The odd arm**: within `8u·a` of `a·(1 + a²·Q(a²))`. -/
theorem oddn_spec {ws : List Nat} {Q : List ℚ} (hne : ws ≠ []) (hd : lp32Dec ws Q = true)
    {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a) (ha2 : val a ≤ 1 / 4) :
    Fin32 (ahOddN ws a) ∧
      |val (ahOddN ws a) - val a * (1 + val a ^ 2 * hornR (qR Q) (val a ^ 2))| ≤
        8 * (1 / 2 ^ 24) * val a := by
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hAA : A * A ≤ 1 / 16 := by nlinarith only [hA0, ha2]
  have hAA0 : 0 ≤ A * A := mul_self_nonneg A
  have hAA1 : 1 / 2 ^ 24 ≤ A * A := by nlinarith only [ha1]
  -- `t = RN(a²)`
  obtain ⟨ft, et⟩ := mul_stepN32 fa fa (B := 1)
    (by rw [abs_of_nonneg hAA0]; linarith only [hAA]) (by norm_num)
  rw [abs_of_nonneg hAA0] at et
  set t := a * a
  obtain ⟨ht1, ht2⟩ := abs_le.1 et
  have ht0 : 0 ≤ val t := by linarith only [ht1, hAA1]
  have ht2' : val t ≤ 1 / 8 := by linarith only [ht2, hAA]
  -- `m = RN(a·t)`
  have hAt : |A * val t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hA0.le ht0)]; nlinarith only [ha2, ht2', hA0, ht0]
  obtain ⟨fm, em⟩ := mul_stepN32 fa ft hAt (by norm_num)
  set m := a * t
  have hm1 : |val m| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val m) (A * val t)
    linarith only [this, em, hAt]
  -- `P = Q(t)`
  have hta : |val t| ≤ 41 / 100 := by rw [abs_of_nonneg ht0]; linarith only [ht2']
  obtain ⟨fP, eP, hH⟩ := lpn32Horn_spec ft hta ws Q hne hd
  have hL := hornRn_lip ws Q hd (t := val t) (s := A * A)
    (by rw [abs_of_nonneg ht0]; linarith only [ht2']) (by rw [abs_of_nonneg hAA0]; linarith only [hAA])
  unfold qR at hL
  -- `w = RN(m·P)`
  have hP4 : |val (lpn32Horn t ws)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (lpn32Horn t ws)) (hornR (Q.map (fun q : ℚ => (q : ℝ))) (val t))
    linarith only [this, eP, hH]
  have hmP : |val m * val (lpn32Horn t ws)| ≤ 8 := by
    rw [abs_mul]; have := mul_le_mul hm1 hP4 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fw, ew⟩ := mul_stepN32 fm fP hmP (by norm_num)
  set w := m * lpn32Horn t ws
  have hz := oddn_real ha1 ha2 et em eP hH hL ew
  -- `y = RN(w + a)`
  set H0 := hornR (Q.map (fun q : ℚ => (q : ℝ))) (A * A)
  have hH0 : |H0| ≤ 3 := hornR_small ws Q hd (t := A * A) (by rw [abs_of_nonneg hAA0]; linarith only [hAA])
  have hB : |A * A * A * H0| ≤ A * (3 / 16) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ A * A * A)]
    have h4 : A * A * A ≤ A * (1 / 16) := by
      have := mul_le_mul_of_nonneg_right hAA hA0.le; linarith only [this]
    have := mul_le_mul h4 hH0 (abs_nonneg _) (by positivity)
    linarith only [this]
  have h2u : 2 * (1 / 2 ^ 24) * A ≤ A / 16 := by nlinarith only [hA0]
  have hzA : |val w + A| ≤ 2 * A := by
    have := abs_sub_abs_le_abs_sub (val w + A) (A + A * A * A * H0)
    have h3 := abs_add_le A (A * A * A * H0)
    rw [abs_of_pos hA0] at h3
    linarith only [this, h3, hB, hz, h2u]
  obtain ⟨fy, ey⟩ := add_stepN32 fw fa (B := 2) (by linarith only [hzA, ha2]) (by norm_num)
  have e : ahOddN ws a = w + a := rfl
  rw [e]
  refine ⟨fy, ?_⟩
  have e2 : A * (1 + A ^ 2 * hornR (qR Q) (A ^ 2)) = A + A * A * A * H0 := by
    simp only [H0, qR, sq]; ring
  rw [e2]
  have := abs_sub_le (val (w + a)) (val w + A) (A + A * A * A * H0)
  have h7 : 1 / 2 ^ 24 * |val w + A| ≤ 1 / 2 ^ 24 * (2 * A) :=
    mul_le_mul_of_nonneg_left hzA (by norm_num)
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * A := by
    have := mul_le_mul_of_nonneg_left ha1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this]
  linarith only [this, ey, h7, hz, hη]

/-! ## The small arm of `acosh` -/

/-- The small arm of `acosh` on reals: `w + s`, `w = RN(m·P)`, within `10u·S` of `S + S·t·H`. -/
private theorem acsn_real {S s τ m P H w : ℝ} (hS12 : 1 / 2 ^ 12 ≤ S)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 4) (hs : |s - S| ≤ 2 * (1 / 2 ^ 24) * S)
    (hm : |m - s * τ| ≤ 1 / 2 ^ 24 * |s * τ| + 1 / 2 ^ 150)
    (hP : |P - H| ≤ 7 / 2 ^ 24) (hH : |H| ≤ 3)
    (hw : |w - m * P| ≤ 1 / 2 ^ 24 * |m * P| + 1 / 2 ^ 150) :
    |w + s - (S + S * τ * H)| ≤ 10 * (1 / 2 ^ 24) * S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) hS12
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hs0 : 0 ≤ s := by nlinarith only [hs1, hS0]
  have hsS : s ≤ 2 * S := by nlinarith only [hs2, hS0]
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 120 * S := by
    calc (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 120 * (1 / 2 ^ 12) := by norm_num
      _ ≤ 1 / 2 ^ 120 * S := mul_le_mul_of_nonneg_left hS12 (by norm_num)
  -- `m` against `S·τ`
  have hsτ0 : 0 ≤ s * τ := mul_nonneg hs0 hτ0
  have hsτ : s * τ ≤ S / 2 := by nlinarith only [hsS, hτ, hτ0, hs0]
  have e0 : |s * τ - S * τ| ≤ 1 / 2 ^ 24 * S / 2 := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hτ0]
    have := mul_le_mul hs hτ hτ0 (by positivity)
    linarith only [this]
  rw [abs_of_nonneg hsτ0] at hm
  have e1 : |m - S * τ| ≤ 1 / 2 ^ 24 * S + 1 / 2 ^ 150 := by
    have := abs_sub_le m (s * τ) (S * τ)
    linarith only [this, hm, e0, hsτ]
  have hSτ : S * τ ≤ S / 4 := by nlinarith only [hτ, hS0]
  have hSτ0 : 0 ≤ S * τ := mul_nonneg hS0.le hτ0
  have hm2 : |m| ≤ S / 2 := by
    have := abs_sub_abs_le_abs_sub m (S * τ)
    rw [abs_of_nonneg hSτ0] at this
    have : 1 / 2 ^ 24 * S ≤ S / 16 := by nlinarith only [hS0]
    linarith only [this, e1, hSτ, hη, hS0, ‹|m| - S * τ ≤ |m - S * τ|›]
  have hP4 : |P| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub P H; linarith only [this, hP, hH]
  have e2 : |m * P - S * τ * H| ≤ (1 / 2 ^ 24 * S + 1 / 2 ^ 150) * 4 + S / 4 * (7 / 2 ^ 24) := by
    rw [show m * P - S * τ * H = (m - S * τ) * P + S * τ * (P - H) by ring]
    have h1 := abs_add_le ((m - S * τ) * P) (S * τ * (P - H))
    rw [abs_mul, abs_mul, abs_of_nonneg hSτ0] at h1
    have h2 : |m - S * τ| * |P| ≤ (1 / 2 ^ 24 * S + 1 / 2 ^ 150) * 4 :=
      mul_le_mul e1 hP4 (abs_nonneg _) (by positivity)
    have h3 : S * τ * |P - H| ≤ S / 4 * (7 / 2 ^ 24) :=
      mul_le_mul hSτ hP (abs_nonneg _) (by positivity)
    linarith only [h1, h2, h3]
  have hmP : |m * P| ≤ 2 * S := by
    rw [abs_mul]
    have := mul_le_mul hm2 hP4 (abs_nonneg _) (by positivity); linarith only [this]
  have e3 : |w - m * P| ≤ 1 / 2 ^ 24 * (2 * S) + 1 / 2 ^ 150 := by
    have := mul_le_mul_of_nonneg_left hmP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [hw, this]
  rw [show w + s - (S + S * τ * H) = (w - m * P) + (m * P - S * τ * H) + (s - S) by ring]
  have h4 := abs_add_le ((w - m * P) + (m * P - S * τ * H)) (s - S)
  have h5 := abs_add_le (w - m * P) (m * P - S * τ * H)
  linarith only [h4, h5, e2, e3, hs, hη, hS0]

set_option maxHeartbeats 400000 in
/-- **The small arm of `acosh`**: within `16u·√(2t)` of `√(2t)·(1 + t·R(t))`. -/
theorem acsn_spec {ws : List Nat} {R : List ℚ} (hne : ws ≠ []) (hd : lp32Dec ws R = true)
    {x : Binary32} (fx : Fin32 x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x) (hx2 : val x ≤ 5 / 4) :
    Fin32 (ahAcSN ws x) ∧
      |val (ahAcSN ws x) - √(2 * (val x - 1)) * (1 + (val x - 1) * hornR (qR R) (val x - 1))| ≤
        16 * (1 / 2 ^ 24) * √(2 * (val x - 1)) := by
  obtain ⟨ft, vt, -⟩ := ah_f fx (by linarith only [hx1]) (by linarith only [hx2])
  set t := x - d32 Log2.wOne32
  set τ := val x - 1
  have hτ1 : 1 / 2 ^ 23 ≤ τ := by linarith only [hx1]
  have hτ2 : τ ≤ 1 / 4 := by linarith only [hx2]
  have hτ0 : 0 ≤ τ := by linarith only [hτ1]
  set s := ExecFloat.Binary.sqrt (t + t)
  obtain ⟨fs, es⟩ : Fin32 s ∧ |val s - √(2 * τ)| ≤ 2 * (1 / 2 ^ 24) * √(2 * τ) :=
    sq2_spec fx hx1 hx2
  set S := √(2 * τ)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith only [hτ1])
  have hS1 : S ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith only [hτ2]
  have hS12 : 1 / 2 ^ 12 ≤ S := by
    rw [show (1 : ℝ) / 2 ^ 12 = √(1 / 2 ^ 24) by
      rw [show (1 : ℝ) / 2 ^ 24 = (1 / 2 ^ 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith only [hτ1])
  obtain ⟨hsa, hsb⟩ := abs_le.1 es
  have hs0 : 0 ≤ val s := by nlinarith only [hsa, hS0]
  have hs2 : val s ≤ 2 := by nlinarith only [hsb, hS1, hS0]
  -- `m = RN(s·t)`
  have hst : |val s * val t| ≤ 1 := by
    rw [vt, abs_of_nonneg (mul_nonneg hs0 hτ0)]; nlinarith only [hs2, hτ2, hs0, hτ0]
  obtain ⟨fm, em⟩ := mul_stepN32 fs ft hst (by norm_num)
  rw [vt] at em
  set m := s * t
  have hm1 : |val m| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val m) (val s * τ)
    rw [vt] at hst
    linarith only [this, em, hst]
  -- `P = R(t)`
  have hta : |val t| ≤ 41 / 100 := by rw [vt, abs_of_nonneg hτ0]; linarith only [hτ2]
  obtain ⟨fP, eP, hH⟩ := lpn32Horn_spec ft hta ws R hne hd
  rw [vt] at eP hH
  have hP4 : |val (lpn32Horn t ws)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (lpn32Horn t ws)) (hornR (R.map (fun q : ℚ => (q : ℝ))) τ)
    linarith only [this, eP, hH]
  have hmP : |val m * val (lpn32Horn t ws)| ≤ 8 := by
    rw [abs_mul]; have := mul_le_mul hm1 hP4 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fw, ew⟩ := mul_stepN32 fm fP hmP (by norm_num)
  set w := m * lpn32Horn t ws
  have hz := acsn_real hS12 hτ0 hτ2 es em eP hH ew
  -- `y = RN(w + s)`
  set H := hornR (R.map (fun q : ℚ => (q : ℝ))) τ
  have hY1 : |S + S * τ * H| ≤ S * (7 / 4) := by
    have h2 := abs_add_le S (S * τ * H)
    rw [abs_mul, abs_mul, abs_of_pos hS0, abs_of_nonneg hτ0] at h2
    have h3 : S * τ * |H| ≤ S * (1 / 4) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hτ2 hS0.le) hH (abs_nonneg _) (by positivity)
    linarith only [h2, h3]
  have h10 : 10 * (1 / 2 ^ 24) * S ≤ S / 8 := by nlinarith only [hS0]
  have hz2 : |val w + val s| ≤ 2 * S := by
    have := abs_sub_abs_le_abs_sub (val w + val s) (S + S * τ * H)
    linarith only [this, hY1, hz, h10]
  obtain ⟨fy, ey⟩ := add_stepN32 fw fs (B := 2) (by linarith only [hz2, hS1]) (by norm_num)
  have e : ahAcSN ws x = w + s := rfl
  rw [e]
  refine ⟨fy, ?_⟩
  have e2 : S * (1 + τ * hornR (qR R) τ) = S + S * τ * H := by simp only [H, qR]; ring
  rw [e2]
  have := abs_sub_le (val (w + s)) (val w + val s) (S + S * τ * H)
  have h7 : 1 / 2 ^ 24 * |val w + val s| ≤ 1 / 2 ^ 24 * (2 * S) :=
    mul_le_mul_of_nonneg_left hz2 (by norm_num)
  have hη : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 24 * S := by
    have := mul_le_mul_of_nonneg_left hS12 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this]
  linarith only [this, ey, h7, hz, hη]

end Mathri.Asinh
