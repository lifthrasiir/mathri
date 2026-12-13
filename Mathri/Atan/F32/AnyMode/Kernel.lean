/-
The three binary32 kernels in a rounding mode `m` (`Mathri.Atan.atanKerM`, `asinKerM`,
`acosKerM`): within `2^-30` of `arctan |x|`, `arcsin |x|` (both for `|x| ≥ 2^-12`) and
`arccos x`, relatively. `arccos 1 = 0` comes out exactly (`q = 0`, `K(±0) = ±0`).

The core is within `Q/2^45 + 2^-47` of `arctan Q` (`outKM`). Where the kernel is the core itself,
`Q ≥ 2^-13` (`atan`, `asin` from `|x| ≥ 2^-12`; `acos` above `1/√2`, where a binary32 `a < 1`
has `1 - a² ≥ 2^-24`) or `Q = 0`; otherwise the result is a constant `π/2` or `π` plus or minus
the core, at least `π/4` (`outM_real`).
-/
module

import Mathri.Atan.F32.AnyMode.Core
public import Mathri.Atan.F32.AnyMode.AsinRed
import Mathri.Atan.F32.AsinKer
import Mathri.Atan.F32.AnyMode.Err
public import Mathri.Atan.F32.AtanKer
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf word_abs_toNat)
open Mathri.IR (Mode)

/-- `arctan` is `1`-Lipschitz on `[0, ∞)`. -/
private theorem atan_lip {q Q : ℝ} (hq : 0 ≤ q) (hQ : 0 ≤ Q) :
    |Real.arctan q - Real.arctan Q| ≤ |q - Q| := by
  have hp : 0 ≤ q * Q := mul_nonneg hq hQ
  refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp])).trans ?_
  exact div_le_self (abs_nonneg _) (by linarith only [hp])

/-- The last step outside the core, on real numbers. -/
private theorem outM_real {Y r F : ℝ} (hY : |Y - F| ≤ 1 / 2 ^ 42)
    (hr : |r - Y| ≤ |Y| / 2 ^ 52 + 1 / 2 ^ 100) (hF : 3 / 4 ≤ F) (hF4 : F ≤ 4) :
    |r - F| ≤ F / 2 ^ 30 := by
  have hYa : |Y| ≤ 5 := by
    have := abs_le_of_sub hY; rw [abs_of_nonneg (a := F) (by linarith only [hF])] at this
    linarith only [this, hF4]
  have e : r - F = (r - Y) + (Y - F) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hr, hY, hYa, hF]

/-- `a = |x|` from its word, in any mode. -/
theorem ofWM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (ofWM m (wordOf x &&& 0x7fffffff#32)) ∧
      val (ofWM m (wordOf x &&& 0x7fffffff#32)) = |F32.val x| ∧
      F32.OnGrid (val (ofWM m (wordOf x &&& 0x7fffffff#32))) := by
  unfold ofWM; rw [ofNatBits_abs32]
  obtain ⟨f, v⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at v
  refine ⟨f, v, ?_⟩
  rw [v, ← F32.val_abs hx]; exact F32.onGrid_val (F32.abs_fin hx)

section
variable (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
include hI

/-- The core on an argument within `2^-45` of `Q ∈ [0, 1]`: within `Q/2^45 + 2^-47` of
`arctan Q`. -/
theorem outKM {q : Binary64} {Q : ℝ} (hf : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1)
    (hQ0 : 0 ≤ Q) (hq : |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99) :
    Fin64 (atKM m W q) ∧ |val (atKM m W q) - Real.arctan Q| ≤ Q / 2 ^ 45 + 1 / 2 ^ 47 := by
  obtain ⟨kf, hK⟩ := atKM_spec m hI hf h0 h1
  refine ⟨kf, ?_⟩
  have hl := atan_lip h0 hQ0
  have ha : Real.arctan (val q) ≤ val q := Real.arctan_le_self h0
  have hqa := (abs_le.1 hq).2
  have e : val (atKM m W q) - Real.arctan Q = (val (atKM m W q) - Real.arctan (val q)) +
      (Real.arctan (val q) - Real.arctan Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hK, hl, ha, hqa, hq, hQ0]

/-- The core alone, from `QOkM`, for `Q = 0` or `Q ≥ 2^-13`: within `2^-30` of `arctan Q`. -/
private theorem outK_rel {q : Binary64} {Q : ℝ} (h : QOkM q Q) (hQ : Q = 0 ∨ 1 / 2 ^ 13 ≤ Q) :
    Fin64 (atKM m W q) ∧
      |val (atKM m W q) - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 30 := by
  obtain ⟨hf, h0, h1, hq, hQ0, hQ1, hz⟩ := h
  rcases hQ with hQ | hQ
  · obtain ⟨kf, kv⟩ := atKM_zero m hI hf (hz hQ)
    refine ⟨kf, ?_⟩
    rw [kv, hQ, Real.arctan_zero]; norm_num
  · obtain ⟨kf, hK⟩ := outKM m hI hf h0 h1 hQ0 hq
    refine ⟨kf, hK.trans ?_⟩
    have hA : Q / 2 ≤ Real.arctan Q := by
      refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hQ0)
      have : Q ^ 2 ≤ 1 := pow_le_one₀ hQ0 hQ1
      exact div_le_div_of_nonneg_left hQ0 (by positivity) (by linarith only [this])
    linarith only [hA, hQ]

/-- `C - K` with `C` within `c0/2^54` of `c0` and `F = c0 - arctan Q ≥ 3/4`. -/
theorem outM_sub {q : Binary64} {Q : ℝ} (hf : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hq : |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99)
    {C : Binary64} {c0 F : ℝ} (hCf : Fin64 C) (hC : |val C - c0| ≤ c0 / 2 ^ 54)
    (hc4 : c0 ≤ 4) (hF : F = c0 - Real.arctan Q) (hF3 : 3 / 4 ≤ F) (hF4 : F ≤ 4) :
    Fin64 (sub64M m C (atKM m W q)) ∧ |val (sub64M m C (atKM m W q)) - F| ≤ F / 2 ^ 30 := by
  obtain ⟨kf, hK⟩ := outKM m hI hf h0 h1 hQ0 hq
  have hA0 := Real.arctan_nonneg.2 hQ0
  have hA1 := Real.arctan_le_self hQ0
  have hY : |val C - val (atKM m W q) - F| ≤ 1 / 2 ^ 42 := by
    have e : val C - val (atKM m W q) - F = (val C - c0) - (val (atKM m W q) - Real.arctan Q) := by
      rw [hF]; ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hC, hK, hc4, hQ1]
  have hYa := abs_le_of_sub hY
  rw [abs_of_nonneg (a := F) (by linarith only [hF3])] at hYa
  obtain ⟨rf, er⟩ := subM_err m hCf kf (by rw [big1023]; linarith only [hYa, hF4])
  exact ⟨rf, outM_real hY (wM er) hF3 hF4⟩

/-- `C + K` with `C` within `c0/2^54` of `c0` and `F = c0 + arctan Q ≥ 3/4`. -/
theorem outM_add {q : Binary64} {Q : ℝ} (hf : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hq : |val q - Q| ≤ Q / 2 ^ 46 + 1 / 2 ^ 99)
    {C : Binary64} {c0 F : ℝ} (hCf : Fin64 C) (hC : |val C - c0| ≤ c0 / 2 ^ 54)
    (hc4 : c0 ≤ 4) (hF : F = c0 + Real.arctan Q) (hF3 : 3 / 4 ≤ F) (hF4 : F ≤ 4) :
    Fin64 (add64M m C (atKM m W q)) ∧ |val (add64M m C (atKM m W q)) - F| ≤ F / 2 ^ 30 := by
  obtain ⟨kf, hK⟩ := outKM m hI hf h0 h1 hQ0 hq
  have hY : |val C + val (atKM m W q) - F| ≤ 1 / 2 ^ 42 := by
    have e : val C + val (atKM m W q) - F = (val C - c0) + (val (atKM m W q) - Real.arctan Q) := by
      rw [hF]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hC, hK, hc4, hQ1]
  have hYa := abs_le_of_sub hY
  rw [abs_of_nonneg (a := F) (by linarith only [hF3])] at hYa
  obtain ⟨rf, er⟩ := addM_err m hCf kf (by rw [big1023]; linarith only [hYa, hF4])
  exact ⟨rf, outM_real hY (wM er) hF3 hF4⟩

end

/-- A binary32 in `[1/2, 1)` is at most `1 - 2^-24`. -/
private theorem f32_lt_one {A : ℝ} (h : F32.OnGrid A) (hA : 1 / 2 ≤ A) (h1 : A < 1) :
    A ≤ 1 - 1 / 2 ^ 24 := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le h (-1) (by
    rw [abs_of_nonneg (by linarith only [hA])]; norm_num; linarith only [hA])
  rw [show (-1 : ℤ) - 23 = -24 by norm_num, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    at hn
  have hn1 : (n : ℝ) < 2 ^ 24 := by rw [hn] at h1; linarith only [h1]
  have hn1' : n < 2 ^ 24 := by exact_mod_cast hn1
  have hn2 : (n : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast (by omega : n ≤ 2 ^ 24 - 1)
  rw [hn]; linarith only [hn2]

section
variable (m : Mode) {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
include hI

set_option maxRecDepth 4000 in
/-- **The `atan` kernel in any mode**, for `|x| ≥ 2^-12`. -/
theorem atanKerM_spec {x : Binary32} (hx : F32.Fin32 x) (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (atanKerM m W (wordOf x &&& 0x7fffffff#32)) ∧
      |val (atanKerM m W (wordOf x &&& 0x7fffffff#32)) - Real.arctan (|F32.val x|)| ≤
        Real.arctan (|F32.val x|) / 2 ^ 30 := by
  obtain ⟨fa, va, -⟩ := ofWM_spec m hx
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h1 := word_lt_one_iff hx
  have hb := word_gt_one hx
  have hb2 := F32.abs_val_lt x hx
  have hA0 := abs_nonneg (F32.val x)
  unfold atanKerM
  split_ifs with hc
  · have hQ : QOkM (ofWM m (wordOf x &&& 0x7fffffff#32)) |F32.val x| :=
      ⟨fa, va ▸ hA0, va ▸ h1.1 hc, by rw [va, sub_self, abs_zero]; positivity, hA0, h1.1 hc,
        fun h => va.trans h⟩
    exact outK_rel m hI hQ (Or.inr (by linarith only [h12]))
  · rw [word_abs_toNat _ hw, show (0x3f800001#32).toNat = 0x3f800001 from rfl] at hc
    have hA := hb (by omega)
    have hA2 : |F32.val x| ≤ 2 ^ 128 := hb2.le.trans_eq (by norm_num)
    set A := |F32.val x| with hAd
    obtain ⟨fOne, vOne⟩ := wOne_spec
    have hApos : 0 < A := by linarith only [hA]
    have hQ1 : 1 / A ≤ 1 - 1 / 2 ^ 24 := by
      rw [div_le_iff₀ hApos]; linarith only [hA]
    have hQ0 : 0 < 1 / A := by positivity
    have hqr : |val (f64w wOne) / val (ofWM m (wordOf x &&& 0x7fffffff#32))| ≤ 2 ^ (1023 : ℤ) := by
      rw [vOne, va, abs_of_pos hQ0, big1023]; linarith only [hQ1]
    obtain ⟨qf, eq⟩ := divM_err m fOne fa (by rw [va]; exact hApos.ne') hqr
    have qn := divM_nonneg m fOne fa (by rw [vOne]; norm_num) (by rw [va]; exact hApos) hqr
    replace eq := wM eq
    rw [vOne, va, abs_of_pos hQ0] at eq
    have hq1 : val (div64M m (f64w wOne) (ofWM m (wordOf x &&& 0x7fffffff#32))) ≤ 1 := by
      have := (abs_le.1 eq).2; linarith only [this, hQ1]
    have hF : Real.arctan A = Real.pi / 2 - Real.arctan (1 / A) := by
      have := Real.arctan_inv_of_pos hApos
      rw [one_div, this]; ring
    have hT := Mathri.Real.arctan_le_pi_div_four (by linarith only [hQ1] : 1 / A ≤ 1)
    have hT0 := Real.arctan_nonneg.2 hQ0.le
    have hp3 := Real.pi_gt_three
    have hp4 := Real.pi_le_four
    obtain ⟨fC, hC⟩ := wPI2_spec
    exact outM_sub m hI qf qn hq1 hQ0.le (by linarith only [hQ1]) (by linarith only [eq, hQ0])
      fC (by linarith only [hC]) (by linarith only [hp4]) hF
      (by linarith only [hF, hT, hp3]) (by linarith only [hF, hT0, hp4])

/-- **The `asin` kernel in any mode**, for `2^-12 ≤ |x| ≤ 1`. -/
theorem asinKerM_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1)
    (h12 : 1 / 2 ^ 12 ≤ |F32.val x|) :
    Fin64 (asinKerM m W (wordOf x &&& 0x7fffffff#32)) ∧
      |val (asinKerM m W (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
        Real.arcsin (|F32.val x|) / 2 ^ 30 := by
  obtain ⟨fa, va, hg⟩ := ofWM_spec m hx
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  have hA0 := abs_nonneg (F32.val x)
  unfold asinKerM
  split_ifs with ht
  · have hlo := thr_lo hx ht
    have hQ := small_qM m fa hg (va ▸ hA0) (va ▸ hlo)
    rw [va] at hQ
    rw [Mathri.Real.arcsin_eq_atan_div hA0 (by linarith only [hlo])]
    have hA2 : |F32.val x| ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ hA0 hlo 2).trans (by norm_num)
    have hS0 : 0 < √(1 - |F32.val x| ^ 2) := Real.sqrt_pos.2 (by linarith only [hA2])
    have hS1 : √(1 - |F32.val x| ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith only [sq_nonneg (|F32.val x|)])
    have hQA := le_div_self hA0 hS0 hS1
    exact outK_rel m hI hQ (Or.inr (by linarith only [hQA, h12]))
  · have hhi := thr_hi hx ht
    obtain ⟨qf, q0, q1, hq, hQ0, hQ1, -⟩ := large_qM m fa hg (va ▸ hhi) (va ▸ h1)
    rw [va] at hq hQ0 hQ1
    rw [Mathri.Real.arcsin_eq_pi_div_two_sub (by linarith only [hhi])]
    have hT := Mathri.Real.arctan_le_pi_div_four hQ1
    have hT0 := Real.arctan_nonneg.2 hQ0
    obtain ⟨fC, hC⟩ := wPI2_spec
    exact outM_sub m hI qf q0 q1 hQ0 hQ1 hq fC (by linarith only [hC]) (by linarith only [hp4])
      rfl (by linarith only [hT, hp3]) (by linarith only [hT0, hp4])

/-- **The `acos` kernel in any mode**, for `|x| ≤ 1`. -/
theorem acosKerM_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1) :
    Fin64 (acosKerM m W (wordOf x)) ∧
      |val (acosKerM m W (wordOf x)) - Real.arccos (F32.val x)| ≤
        Real.arccos (F32.val x) / 2 ^ 30 := by
  obtain ⟨fa, va, hg⟩ := ofWM_spec m hx
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  have hA0 := abs_nonneg (F32.val x)
  obtain ⟨fC, hC⟩ := wPI2_spec
  unfold acosKerM; dsimp only
  split_ifs with ht hs hs
  · have hlo := thr_lo hx ht
    obtain ⟨qf, q0, q1, hq, hQ0, hQ1, -⟩ := small_qM m fa hg (va ▸ hA0) (va ▸ hlo)
    rw [va] at hq hQ0 hQ1
    rw [← abs_of_nonneg (sign_nonneg hs),
      Mathri.Real.arccos_eq_pi_div_two_sub hA0 (by linarith only [hlo])]
    have hT := Mathri.Real.arctan_le_pi_div_four hQ1
    have hT0 := Real.arctan_nonneg.2 hQ0
    exact outM_sub m hI qf q0 q1 hQ0 hQ1 hq fC (by linarith only [hC]) (by linarith only [hp4])
      rfl (by linarith only [hT, hp3]) (by linarith only [hT0, hp4])
  · have hlo := thr_lo hx ht
    obtain ⟨qf, q0, q1, hq, hQ0, hQ1, -⟩ := small_qM m fa hg (va ▸ hA0) (va ▸ hlo)
    rw [va] at hq hQ0 hQ1
    have e : F32.val x = -|F32.val x| := by rw [abs_of_nonpos (sign_nonpos hs), neg_neg]
    rw [e, Real.arccos_neg,
      Mathri.Real.arccos_eq_pi_div_two_sub hA0 (by linarith only [hlo]),
      show Real.pi - (Real.pi / 2 - Real.arctan (|F32.val x| / √(1 - |F32.val x| ^ 2))) =
        Real.pi / 2 + Real.arctan (|F32.val x| / √(1 - |F32.val x| ^ 2)) by ring]
    have hT := Mathri.Real.arctan_le_pi_div_four hQ1
    have hT0 := Real.arctan_nonneg.2 hQ0
    exact outM_add m hI qf q0 q1 hQ0 hQ1 hq fC (by linarith only [hC]) (by linarith only [hp4])
      rfl (by linarith only [hT0, hp3]) (by linarith only [hT, hp3, hp4])
  · have hhi := thr_hi hx ht
    have hQ := large_qM m fa hg (va ▸ hhi) (va ▸ h1)
    rw [va] at hQ
    rw [← abs_of_nonneg (sign_nonneg hs), Mathri.Real.arccos_eq_atan_div (by linarith only [hhi])]
    refine outK_rel m hI hQ ?_
    rcases eq_or_lt_of_le h1 with h | h
    · left; rw [h]; simp
    · right
      have hA2 : 1 / 2 ≤ |F32.val x| := le_trans (by norm_num) hhi
      have hl := f32_lt_one (by rw [← F32.val_abs hx]; exact F32.onGrid_val (F32.abs_fin hx))
        hA2 h
      have hsq : |F32.val x| ^ 2 ≤ |F32.val x| := by nlinarith only [hA0, h1]
      have hW : 1 / 2 ^ 24 ≤ 1 - |F32.val x| ^ 2 := by linarith only [hsq, hl]
      have hS : 1 / 2 ^ 12 ≤ √(1 - |F32.val x| ^ 2) :=
        Real.le_sqrt_of_sq_le (by
          rw [show ((1 : ℝ) / 2 ^ 12) ^ 2 = 1 / 2 ^ 24 by norm_num]; exact hW)
      have hQA := le_div_self (by linarith only [hS]) (by linarith only [hA2]) h1
      linarith only [hQA, hS]
  · have hhi := thr_hi hx ht
    obtain ⟨qf, q0, q1, hq, hQ0, hQ1, -⟩ := large_qM m fa hg (va ▸ hhi) (va ▸ h1)
    rw [va] at hq hQ0 hQ1
    have e : F32.val x = -|F32.val x| := by rw [abs_of_nonpos (sign_nonpos hs), neg_neg]
    rw [e, Real.arccos_neg, Mathri.Real.arccos_eq_atan_div (by linarith only [hhi])]
    have hT := Mathri.Real.arctan_le_pi_div_four hQ1
    have hT0 := Real.arctan_nonneg.2 hQ0
    obtain ⟨fP, hP⟩ := wPI_spec
    exact outM_sub m hI qf q0 q1 hQ0 hQ1 hq fP hP (by linarith only [hp4])
      rfl (by linarith only [hT, hp3]) (by linarith only [hT0, hp4])

end

end Mathri.Atan
