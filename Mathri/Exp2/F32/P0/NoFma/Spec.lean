/-
The FMA-free binary32 `exp2` of `Mathri.Exp2.F32.P0.NoFma.Fn` is faithful in every rounding mode,
with no axiom (`e2nFn_faithful`): its kernel is within `2^-25·2^x` of `2^x` on `-150 < x < 128`
(`e2nKerM_spec`, from the reduction `e2nRedM` and the core `e2nCoreM_spec`), which is half an ulp,
and the last rounding `Mathri.F32.rndBF` is at least as close as `RN`.
-/
module

public import Mathri.Exp2.F32.P0.NoFma.Core
public import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.F32.Decode
import Mathri.F32.RndB
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- A value within `2^-25` of `2^X` is in binary32's finite range. -/
theorem e2_range25 {X y : ℝ} (hX : X ≤ 128 - 1 / 2 ^ 17)
    (hy : |y - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 25 * (2 : ℝ) ^ X) :
    |y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
  rw [F32.posMax_eq]
  have h1 : (2 : ℝ) ^ X ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) := by
    calc (2 : ℝ) ^ X ≤ 2 ^ ((128 : ℝ) + -(1 / 2 ^ 17)) := Mathri.Real.two_rpow_le (by linarith)
      _ = 2 ^ (128 : ℝ) * 2 ^ (-(1 / 2 ^ 17 : ℝ)) := Mathri.Real.two_rpow_add _ _
      _ ≤ 2 ^ (128 : ℝ) * (1 - 1 / 2 ^ 20) :=
          mul_le_mul_of_nonneg_left two_rpow_m17 (by positivity)
  have e : (2 : ℝ) ^ (128 : ℝ) = 2 ^ (128 : ℕ) := by
    rw [show (128 : ℝ) = ((128 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e] at h1
  have h0 := Mathri.Real.two_rpow_pos X
  have hy1 := (abs_le.1 hy).1
  have hy2 := (abs_le.1 hy).2
  have hy0 : 0 ≤ y := by
    have : 1 / 2 ^ 25 * (2 : ℝ) ^ X ≤ 2 ^ X := by
      have : (1 : ℝ) / 2 ^ 25 ≤ 1 := by norm_num
      nlinarith
    linarith
  rw [abs_of_nonneg hy0]
  norm_num at h1 hy2 ⊢
  linarith

/-- From the core's bound against `2^(k/128 + r)` to `2^-25` against `2^X`, for `r` within
`2^-56` of `X - k/128`. -/
theorem e2nKer_close {X K r y : ℝ} (hd : |K + r - X| ≤ 1 / 2 ^ 56)
    (hc : |y - (2 : ℝ) ^ (K + r)| ≤ 240 / 2 ^ 33 * (2 : ℝ) ^ (K + r)) :
    |y - (2 : ℝ) ^ X| ≤ 1 / 2 ^ 25 * (2 : ℝ) ^ X := by
  set A := (2 : ℝ) ^ (K + r) with hAd
  set B := (2 : ℝ) ^ X with hBd
  have hB0 : 0 < B := Mathri.Real.two_rpow_pos _
  have hAB : A = B * 2 ^ (K + r - X) := by
    rw [hBd, hAd, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hε := two_rpow_sub_one_small56 hd
  set ε := (2 : ℝ) ^ (K + r - X) - 1 with hεd
  have hAB' : A - B = B * ε := by rw [hAB, hεd]; ring
  have hA : A ≤ B * (1 + 14 / 10 / 2 ^ 56) := by
    have : A = B + B * ε := by linarith
    rw [this]
    have : B * ε ≤ B * (14 / 10 / 2 ^ 56) :=
      mul_le_mul_of_nonneg_left ((le_abs_self ε).trans hε) hB0.le
    linarith
  have h2 : |A - B| ≤ B * (14 / 10 / 2 ^ 56) := by
    rw [hAB', abs_mul, abs_of_pos hB0]; exact mul_le_mul_of_nonneg_left hε hB0.le
  have h3 : 240 / 2 ^ 33 * A ≤ 240 / 2 ^ 33 * (B * (1 + 14 / 10 / 2 ^ 56)) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h4 := abs_sub_le y A B
  have h5 : (240 : ℝ) / 2 ^ 33 * (1 + 14 / 10 / 2 ^ 56) + 14 / 10 / 2 ^ 56 ≤ 1 / 2 ^ 25 := by
    norm_num
  have h6 : 240 / 2 ^ 33 * (B * (1 + 14 / 10 / 2 ^ 56)) + B * (14 / 10 / 2 ^ 56) ≤
      1 / 2 ^ 25 * B := by
    have := mul_le_mul_of_nonneg_right h5 hB0.le
    linarith only [this]
  linarith only [h4, hc, h2, h3, h6]

/-- **The kernel in any mode**: within `2^-25·2^x` of `2^x` for `-150 < x < 128`. -/
theorem e2nKerM_spec (m : Mode) {W : E2nWords} {c1 c2 : ℚ} (hI : E2nInst W c1 c2)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x) (hhi : F32.val x < 128) :
    Fin64 (e2nKerM m W x) ∧
      |val (e2nKerM m W x) - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 25 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := e2nRedM m hx hlo.le hhi
  obtain ⟨hf, hc⟩ := e2nCoreM_spec m hI (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, e2nKer_close ?_ hc⟩
  have e : (k : ℝ) / 128 +
      val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH7)) (f64w wSH7))) -
      F32.val x = val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH7))
        (f64w wSH7))) - (F32.val x - k / 128) := by ring
  rw [e]; exact hrd.trans (by norm_num)

/-- **Faithful in every rounding mode**, with no axiom. -/
theorem e2nFn_faithful {W : E2nWords} {c1 c2 : ℚ} (hI : E2nInst W c1 c2) (name : String)
    (m : Mode) : Exp2Spec32 ((e2nFn W name).runM m) 0 := by
  rw [show (e2nFn W name).runM m = _ from funext (e2nFn_runM m W name)]
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHi32 wLo32 (fun x => F32.rndBF m (e2nKerM m W x))
  refine ⟨?_, ⟨fun x hx h => e2FGW_hi _ hHf hx (by rw [hHv]; exact h),
    fun x hx h => e2FGW_lo _ hHf hLf hx (by rw [hHv]; linarith) (by rw [hLv]; linarith), hn, hi,
    hni⟩⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) := by
    rw [hHv]; exact hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    have hl : F32.val x ≤ -150 := f32_le_m150 hx (by rw [hLv] at h2; exact h2)
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (2 : ℝ) ^ F32.val x) (s := (2 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge ((2 : ℝ) ^ F32.val x))])
    rw [roundAt_two_rpow_tiny hl] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hlo : -150 < F32.val x := by rw [hLv] at h2; linarith
    obtain ⟨hf, hb⟩ := e2nKerM_spec m hI hx hlo hhi
    obtain ⟨f', hw⟩ := F32.rndBF_spec m hf (e2_range25 (f32_lt_128 hx hhi) hb)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel ((2 : ℝ) ^ F32.val x)
    rw [abs_of_pos (Mathri.Real.two_rpow_pos (F32.val x))] at h
    have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
    rw [e] at h
    exact h

end Mathri.Exp2
