/-
The reduction of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` (`Mathri.Sinh.hcpRedM`) in
any rounding mode `m`: for a positive binary32 `a` with `2^-12 ≤ a` and `T = a·IH < 130`,

    t = a·IH                exact
    k = ⌊64T⌋, r0 = T - k/64   exactly, in every mode: the shifter gives the multiple of 1/64 on
                            either side of T, and the program steps back when it is above
    r = r0 + a·IL           two roundings: within `2^-52·w + 2^-72` of `w = r0 + a·IL`

(`hcpRedM_spec`). `IH = 1/log 2` to 29 bits and `IL` the rest (doubled for `tanh`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Fn
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The exponent of `IH = 387270501·2^e`. -/
def hcpIHe : HKind → ℤ
  | .tanh => -27
  | _ => -28

/-- `IH` and `IL` as rationals. -/
def hcpIHq (kind : HKind) : ℚ := 387270501 * 2 ^ hcpIHe kind

def hcpILq : HKind → ℚ
  | .tanh => 6123725912795264 / 2 ^ 82
  | _ => 6123725912795264 / 2 ^ 83

theorem hcpIH_spec (kind : HKind) :
    Fin64 (f64w (hcpIH kind)) ∧ val (f64w (hcpIH kind)) = ((hcpIHq kind : ℚ) : ℝ) := by
  cases kind <;>
  · refine of_decodes ?_
    decide +kernel

theorem hcpIL_spec (kind : HKind) :
    Fin64 (f64w (hcpIL kind)) ∧ val (f64w (hcpIL kind)) = ((hcpILq kind : ℚ) : ℝ) := by
  cases kind <;>
  · refine of_decodes ?_
    decide +kernel

theorem hcpIHq_le (kind : HKind) : ((hcpIHq kind : ℚ) : ℝ) ≤ 3 := by
  cases kind <;> · unfold hcpIHq hcpIHe; push_cast; norm_num

theorem hcpIHq_ge (kind : HKind) : 1 ≤ ((hcpIHq kind : ℚ) : ℝ) := by
  cases kind <;> · unfold hcpIHq hcpIHe; push_cast; norm_num

theorem hcpILq_pos (kind : HKind) : 0 < ((hcpILq kind : ℚ) : ℝ) := by
  cases kind <;> · unfold hcpILq; push_cast; norm_num

theorem hcpILq_le (kind : HKind) : ((hcpILq kind : ℚ) : ℝ) ≤ 1 / 2 ^ 29 := by
  cases kind <;> · unfold hcpILq; push_cast; norm_num

private theorem w_spec (w : Nat) (q : ℚ) (h : decodes w q = true) :
    Fin64 (f64w w) ∧ val (f64w w) = (q : ℝ) := of_decodes h

/-- `t = a·IH` is a grid point. -/
private theorem onGrid_t (kind : HKind) {a : Binary32} (ha : F32.Fin32 a) :
    OnGrid (F32.val a * ((hcpIHq kind : ℚ) : ℝ)) := by
  obtain ⟨mm, e, hXm, hm, he⟩ := F32.onGrid_val ha
  refine ⟨mm * 387270501, e + hcpIHe kind, ?_, ?_, ?_⟩
  · rw [hXm, zpow_add₀ (by norm_num)]; unfold hcpIHq; push_cast; ring
  · rw [abs_mul]
    have : |mm| ≤ 2 ^ 24 - 1 := by omega
    calc |mm| * |(387270501 : ℤ)| ≤ (2 ^ 24 - 1) * 387270501 := by
          rw [show |(387270501 : ℤ)| = 387270501 by norm_num]
          exact mul_le_mul_of_nonneg_right this (by norm_num)
      _ < 2 ^ 53 := by norm_num
  · cases kind <;> simp only [hcpIHe] <;> omega

/-- `r = r0 + p`, for an exact `r0 ∈ [0, 1/64)` and `p` within `2^-52` relative of `X`. -/
private theorem red_add (m : Mode) {p r0 : Binary64} {X R : ℝ} (hpf : Fin64 p)
    (ep : |val p - X| ≤ 1 / 2 ^ 52 * X) (hX0 : 1 / 2 ^ 96 ≤ X) (hX1 : X ≤ 1 / 2 ^ 21)
    (hr0f : Fin64 r0) (hr0v : val r0 = R) (hr00 : 0 ≤ R) (hr01 : R < 1 / 64) :
    Fin64 (add64M m r0 p) ∧ |val (add64M m r0 p) - (R + X)| ≤ 1 / 2 ^ 52 * (R + X) + 1 / 2 ^ 72 ∧
      0 < val (add64M m r0 p) ∧ val (add64M m r0 p) ≤ 1 / 63 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have ep' := abs_le.1 ep
  have hp0 : (1 : ℝ) / 2 ^ 96 * (1 - 1 / 2 ^ 52) ≤ val p := by linarith only [ep'.1, hX0]
  have hpa : val p ≤ 1 / 2 ^ 20 := by linarith only [ep'.2, hX1, hX0]
  have hs0 : 0 < val r0 + val p := by rw [hr0v]; linarith only [hp0, hr00]
  have hsn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r0 + val p| := by
    rw [abs_of_pos hs0, hr0v]
    have hK : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 96 * (1 - 1 / 2 ^ 52) := by norm_num
    exact (hK.trans hp0).trans (by linarith only [hr00])
  obtain ⟨hrf, hrv⟩ := addM_spec m hr0f hpf (by
    rw [abs_of_pos hs0, hr0v]
    calc R + val p ≤ 1 / 64 + 1 / 2 ^ 20 := by linarith only [hr01, hpa]
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have er : |val (add64M m r0 p) - (val r0 + val p)| ≤ 1 / 2 ^ 52 * (val r0 + val p) := by
    rw [hrv]; have := roundAtM_relErr m hsn; rwa [hu, abs_of_pos hs0] at this
  rw [hr0v] at er
  have er' := abs_le.1 er
  refine ⟨hrf, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [hpa, er', ep', hX0]
  · linarith only [hs0, hr0v, er', hpa]
  · linarith only [hr01, hpa, er']

set_option maxHeartbeats 4000000 in
/-- **The reduction in any mode.** -/
theorem hcpRedM_spec (m : Mode) (kind : HKind) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a * ((hcpIHq kind : ℚ) : ℝ) < 130) :
    ∃ K : ℕ, K < 8320 ∧ (hcpRedM m kind (extM m a)).1 = BitVec.ofNat 64 K ∧
      (K : ℝ) ≤ 64 * (F32.val a * ((hcpIHq kind : ℚ) : ℝ)) ∧
      64 * (F32.val a * ((hcpIHq kind : ℚ) : ℝ)) < K + 1 ∧
      Fin64 (hcpRedM m kind (extM m a)).2 ∧
      |val (hcpRedM m kind (extM m a)).2 - (F32.val a * ((hcpIHq kind : ℚ) : ℝ) - K / 64 +
          F32.val a * ((hcpILq kind : ℚ) : ℝ))| ≤
        1 / 2 ^ 52 * (F32.val a * ((hcpIHq kind : ℚ) : ℝ) - K / 64 +
          F32.val a * ((hcpILq kind : ℚ) : ℝ)) + 1 / 2 ^ 72 ∧
      0 < val (hcpRedM m kind (extM m a)).2 ∧ val (hcpRedM m kind (extM m a)).2 ≤ 1 / 63 := by
  set A := F32.val a with hAd
  set IH : ℝ := ((hcpIHq kind : ℚ) : ℝ) with hIHd
  set IL : ℝ := ((hcpILq kind : ℚ) : ℝ) with hILd
  obtain ⟨hadf, hadv⟩ := extM_spec m ha
  obtain ⟨fIH, vIH⟩ := hcpIH_spec kind
  obtain ⟨fIL, vIL⟩ := hcpIL_spec kind
  obtain ⟨fSH, vSH⟩ := w_spec wHSH 105553116266496 (by decide +kernel)
  obtain ⟨f2m6, v2m6⟩ := w_spec wH2m6 (1 / 64) (by decide +kernel)
  obtain ⟨f0, v0⟩ := w_spec wH0 0 (by decide +kernel)
  push_cast at vSH v2m6 v0
  have hIH1 := hcpIHq_ge kind
  have hIH3 := hcpIHq_le kind
  have hIL0 := hcpILq_pos kind
  have hIL1 := hcpILq_le kind
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hA1 : A * 1 ≤ A * IH := mul_le_mul_of_nonneg_left hIH1 hA0.le
  rw [mul_one] at hA1
  have hA90 : A ≤ 130 := by linarith only [hA1, h1]
  -- t, exactly
  obtain ⟨htf, htv0⟩ := mulM_exact m hadf fIH (by
    rw [hadv, vIH, abs_mul, abs_of_pos hA0, abs_of_pos (by linarith only [hIH1])]
    calc A * IH ≤ 130 * 3 := mul_le_mul hA90 hIH3 (by linarith only [hIH1]) (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num) (by rw [hadv, vIH]; exact onGrid_t kind ha)
  rw [hadv, vIH] at htv0
  set t := mul64M m (extM m a) (f64w (hcpIH kind)) with htd
  set T := A * IH with hTd
  have hT0 : 0 < T := mul_pos hA0 (by linarith only [hIH1])
  have hTA : A ≤ T := by rw [hTd]; exact hA1
  -- p = a·IL and r = r0 + p, for any exact r0 in [0, 1/64)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hAIL : 0 < A * IL := mul_pos hA0 hIL0
  have hAIL1 : A * IL ≤ 1 / 2 ^ 21 := by
    calc A * IL ≤ 130 * (1 / 2 ^ 29) := mul_le_mul hA90 hIL1 hIL0.le (by norm_num)
      _ ≤ 1 / 2 ^ 21 := by norm_num
  have hAILn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |A * IL| := by
    rw [abs_of_pos hAIL]
    have : (1 : ℝ) / 2 ^ 12 * (1 / 2 ^ 84) ≤ A * IL := by
      have hIL2 : (1 : ℝ) / 2 ^ 84 ≤ IL := by
        rw [hILd]; cases kind <;> · unfold hcpILq; push_cast; norm_num
      exact mul_le_mul h0 hIL2 (by norm_num) hA0.le
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 12 * (1 / 2 ^ 84) := by norm_num
      _ ≤ A * IL := this
  have hpv := mulM_spec m hadf fIL (by
    rw [hadv, vIL, abs_of_pos hAIL]; exact hAIL1.trans (by norm_num))
  obtain ⟨hpf, hpv⟩ := hpv
  rw [hadv, vIL] at hpv
  set p := mul64M m (extM m a) (f64w (hcpIL kind)) with hpd
  have ep : |val p - A * IL| ≤ 1 / 2 ^ 52 * (A * IL) := by
    rw [hpv]; have := roundAtM_relErr m hAILn; rwa [hu, abs_of_pos hAIL] at this
  have hX96 : (1 : ℝ) / 2 ^ 96 ≤ A * IL := by
    have hIL2 : (1 : ℝ) / 2 ^ 84 ≤ IL := by
      rw [hILd]; cases kind <;> · unfold hcpILq; push_cast; norm_num
    calc (1 : ℝ) / 2 ^ 96 = 1 / 2 ^ 12 * (1 / 2 ^ 84) := by norm_num
      _ ≤ A * IL := mul_le_mul h0 hIL2 (by norm_num) hA0.le
  have hfinish : ∀ (K : ℕ) (r0 : Binary64), Fin64 r0 → val r0 = T - K / 64 → 0 ≤ T - K / 64 →
      T - K / 64 < 1 / 64 →
      Fin64 (add64M m r0 p) ∧
        |val (add64M m r0 p) - (T - K / 64 + A * IL)| ≤
          1 / 2 ^ 52 * (T - K / 64 + A * IL) + 1 / 2 ^ 72 ∧
        0 < val (add64M m r0 p) ∧ val (add64M m r0 p) ≤ 1 / 63 :=
    fun _ r0 hr0f hr0v hr00 hr01 => red_add m hpf ep hX96 hAIL1 hr0f hr0v hr00 hr01
  -- the floor reduction
  have hsmall : decide (t < f64w wH2m6) = decide (T < 1 / 64) := by
    rw [decide_eq_decide, lt_iff htf f2m6, htv0, v2m6]
  by_cases hTs : T < 1 / 64
  · -- `k = 0`, `r0 = t`
    have hK : ⌊64 * T⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith only [hTs])
    obtain ⟨hrf, er, hr0, hr1⟩ := hfinish 0 t htf (by rw [htv0]; simp) (by simp; linarith only [hT0])
      (by simp; linarith only [hTs])
    refine ⟨0, by norm_num, ?_, by simp; linarith only [hT0], by simp; linarith only [hTs], ?_⟩
    · unfold hcpRedM; dsimp only; rw [← htd, hsmall, decide_eq_true hTs]; rfl
    · have he : (hcpRedM m kind (extM m a)).2 = add64M m t p := by
        unfold hcpRedM; dsimp only; rw [← htd, hsmall, decide_eq_true hTs]; rfl
      rw [he]; exact ⟨hrf, by simpa using er, hr0, hr1⟩
  · push Not at hTs
    set SH : ℝ := 105553116266496 with hSHd
    set k0 : ℕ := ⌊64 * T⌋₊ with hk0
    have hk0a : (k0 : ℝ) ≤ 64 * T := Nat.floor_le (by linarith only [hTs])
    have hk0b : 64 * T < k0 + 1 := Nat.lt_floor_add_one _
    have hk01 : 1 ≤ k0 := by
      have : (1 : ℝ) ≤ 64 * T := by linarith only [hTs]
      exact Nat.le_floor (by simpa using this)
    have hk0hi : k0 < 8320 := by
      have : (k0 : ℝ) < 8320 := by linarith only [h1, hk0a]
      exact_mod_cast this
    -- s, between the multiples of 1/64 around T + SH
    obtain ⟨hsf, hsv0⟩ := addM_spec m htf fSH (by
      rw [htv0, vSH, abs_of_pos (by positivity)]
      calc T + 105553116266496 ≤ 130 + 105553116266496 := by linarith only [h1]
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
    rw [htv0, vSH] at hsv0
    have hg0 : OnGrid (SH + (k0 : ℤ) / 64) := by
      refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
      · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
      · rw [abs_lt]; constructor <;> omega
    have hg1 : OnGrid (SH + ((k0 : ℤ) + 1 : ℤ) / 64) := by
      refine ⟨6755399441055744 + (k0 + 1), -6, ?_, ?_, by norm_num⟩
      · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
      · rw [abs_lt]; constructor <;> omega
    obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := T + SH) (by push_cast; linarith only [hk0a])
      (by push_cast; linarith only [hk0b])
    rw [← hsv0] at hb0 hb1
    set s := add64M m t (f64w wHSH) with hsd
    have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val s| := by
      have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
      rw [h46, abs_of_nonneg (by push_cast at hb0; linarith only [hk0b, hb0])]
      push_cast at hb0; linarith only [hk0b, hb0]
    obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 46 hsbig
    rw [show (46 : ℤ) - 52 = -6 by norm_num] at hm
    have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
    set k : ℤ := mm - 6755399441055744 with hkd
    have hsk : val s = SH + k / 64 := by
      rw [hm, h64, hkd, hSHd]; push_cast; ring
    have hkk : (k0 : ℤ) ≤ k ∧ k ≤ k0 + 1 := by
      rw [hsk] at hb0 hb1
      push_cast at hb0 hb1
      have h1 : (k0 : ℝ) ≤ k := by linarith only [hb0]
      have h2 : (k : ℝ) ≤ k0 + 1 := by linarith only [hb1]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    -- kd = s - SH = k/64, exactly
    have hkg : OnGrid ((k : ℝ) / 64) :=
      ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
    have hsSH : val s - val (f64w wHSH) = k / 64 := by rw [hsk, vSH, hSHd]; ring
    have hkr : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 8320 := by
      constructor
      · have : (1 : ℤ) ≤ k := by omega
        exact_mod_cast this
      · have : k ≤ (8320 : ℤ) := by omega
        exact_mod_cast this
    obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf fSH (by
      rw [hsSH, abs_of_pos (by linarith only [hkr])]
      calc (k : ℝ) / 64 ≤ 8320 / 64 := by linarith only [hkr]
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num) (by rw [hsSH]; exact hkg)
    set kd := sub64M m s (f64w wHSH) with hkdd
    have hkdv : val kd = k / 64 := by rw [hkdv0, hsSH]
    -- r0a = t - kd, exactly: `T` is a multiple of `2^-59` and `|T - k/64| ≤ 1/64`
    have hA8 : (2 : ℝ) ^ (-8 : ℤ) ≤ |A| := by
      rw [abs_of_pos hA0]
      have h3 : A * IH ≤ A * 3 := mul_le_mul_of_nonneg_left hIH3 hA0.le
      have : (1 : ℝ) / 64 ≤ A * 3 := by linarith only [h3, hTs, hTd]
      calc (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
        _ ≤ A := by linarith only [this]
    obtain ⟨na, hna⟩ := F32.exists_int_of_le (F32.onGrid_val ha) (-8) hA8
    rw [show (-8 : ℤ) - 23 = -31 by norm_num] at hna
    have hTk : |T - k / 64| ≤ 1 / 64 := by
      rw [abs_le]; constructor
      · have : (k : ℝ) ≤ k0 + 1 := by exact_mod_cast hkk.2
        linarith only [hk0a, this]
      · have : (k0 : ℝ) ≤ k := by exact_mod_cast hkk.1
        linarith only [hk0b, this]
    have hgrid : ∀ K : ℤ, |T - K / 64| ≤ 1 / 64 → OnGrid (T - K / 64) := by
      intro K hK
      have hTn : T - K / 64 = ((na * 387270501 * 2 ^ (28 + hcpIHe kind).toNat - K * 2 ^ 53 : ℤ) : ℝ) *
          2 ^ (-59 : ℤ) := by
        have hna' : A = na * 2 ^ (-31 : ℤ) := hna
        rw [hTd, hIHd, hna']
        unfold hcpIHq
        push_cast
        cases kind <;> · unfold hcpIHe; norm_num; ring
      rw [hTn]
      refine onGrid_of_int_le _ _ ?_ (by norm_num)
      rw [hTn] at hK
      have h59 : (0 : ℝ) < 2 ^ (-59 : ℤ) := by positivity
      rw [abs_mul, abs_of_pos h59] at hK
      have : |((na * 387270501 * 2 ^ (28 + hcpIHe kind).toNat - K * 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 53 := by
        have := (le_div_iff₀ h59).2 hK
        rwa [show (1 / 64 : ℝ) / 2 ^ (-59 : ℤ) = 2 ^ 53 by norm_num] at this
      exact_mod_cast this
    have hr0g := hgrid k hTk
    have hk0T : |T - ((k0 : ℤ) : ℝ) / 64| ≤ 1 / 64 := by
      push_cast; rw [abs_le]; constructor <;> linarith only [hk0a, hk0b]
    have hk0g := hgrid k0 hk0T
    push_cast at hk0g
    obtain ⟨hr0af, hr0av0⟩ := subM_exact m htf hkdf (by
      rw [htv0, hkdv]; exact hTk.trans (by norm_num)) (by rw [htv0, hkdv]; exact hr0g)
    rw [htv0, hkdv] at hr0av0
    set r0a := sub64M m t kd with hr0ad
    -- the word of `s`
    have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-6)
      (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    have hk1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) &&& 0xfffffffffffff#64) -
        0x8000000000000#64 = BitVec.ofNat 64 k.toNat := by
      have hw := toNatBits_lt64 s
      apply BitVec.eq_of_toNat_eq
      have hm : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) &&& 0xfffffffffffff#64).toNat =
          ExecFloat.Binary.toNatBits s % 2 ^ 52 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
        exact Nat.and_two_pow_sub_one_eq_mod _ 52
      have hhalf : (0x8000000000000#64).toNat = 2 ^ 51 := rfl
      rw [BitVec.toNat_sub, hm, hhalf, BitVec.toNat_ofNat]
      have : ExecFloat.Binary.toNatBits s % 2 ^ 52 = 2 ^ 51 + k.toNat := by omega
      rw [this]
      omega
    have hns : decide (t < f64w wH2m6) = false := by
      rw [hsmall, decide_eq_false_iff_not]; exact not_lt.2 hTs
    have hred : ∀ (r0 : Binary64) (k2 : BitVec 64),
        (if decide (r0a < f64w wH0) then add64M m r0a (f64w wH2m6) else r0a) = r0 →
        (if decide (r0a < f64w wH0) then
            BitVec.ofNat 64 k.toNat - 1#64 else BitVec.ofNat 64 k.toNat) = k2 →
        hcpRedM m kind (extM m a) = (k2, add64M m r0 p) := by
      intro r0 k2 h1 h2
      unfold hcpRedM; dsimp only
      rw [← htd, ← hsd, ← hkdd, ← hr0ad, hk1, ← hpd, hns]
      simp only [Bool.false_eq_true, ite_false]
      rw [h1, h2]
    by_cases hback : T < k / 64
    · have hkk1 : k = k0 + 1 := by
        rcases lt_or_eq_of_le hkk.1 with h | h
        · omega
        · exfalso; rw [← h] at hback; push_cast at hback; linarith only [hk0a, hback]
      have hbk : decide (r0a < f64w wH0) = true := by
        rw [decide_eq_true_iff, lt_iff hr0af f0, hr0av0, v0]; linarith only [hback]
      have he1 : T - k / 64 + 1 / 64 = T - k0 / 64 := by rw [hkk1]; push_cast; ring
      obtain ⟨hr0bf, hr0bv⟩ := addM_exact m hr0af f2m6 (by
        rw [hr0av0, v2m6, he1, abs_le]; constructor <;> linarith only [hk0a, hback, he1])
        (by rw [hr0av0, v2m6, he1]; exact hk0g)
      rw [hr0av0, v2m6, he1] at hr0bv
      have hkb : BitVec.ofNat 64 k.toNat - 1#64 = BitVec.ofNat 64 k0 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have : k.toNat = k0 + 1 := by omega
        rw [this, BitVec.toNat_ofNat]
        omega
      have hR := hred (add64M m r0a (f64w wH2m6)) (BitVec.ofNat 64 k0) (by simp [hbk])
        (by simp only [hbk, ite_true]; exact hkb)
      obtain ⟨hrf, er, hr0, hr1⟩ := hfinish k0 _ hr0bf hr0bv (by linarith only [hk0a]) (by linarith only [hback, he1])
      rw [hR]
      exact ⟨k0, hk0hi, rfl, hk0a, hk0b, hrf, er, hr0, hr1⟩
    · push Not at hback
      have hkk0 : k = k0 := by
        have : (k : ℝ) < k0 + 1 := by linarith only [hk0b, hback]
        have : k < (k0 : ℤ) + 1 := by exact_mod_cast this
        omega
      have hbk : decide (r0a < f64w wH0) = false := by
        rw [decide_eq_false_iff_not, lt_iff hr0af f0, hr0av0, v0]; linarith only [hback]
      have hR := hred r0a (BitVec.ofNat 64 k0) (by simp [hbk])
        (by simp only [hbk, Bool.false_eq_true, ite_false]; rw [hkk0]; rfl)
      have hv : val r0a = T - k0 / 64 := by rw [hr0av0, hkk0]; push_cast; ring
      obtain ⟨hrf, er, hr0, hr1⟩ := hfinish k0 r0a hr0af hv (by linarith only [hr0av0, hback, hv]) (by linarith only [hk0b])
      rw [hR]
      exact ⟨k0, hk0hi, rfl, hk0a, hk0b, hrf, er, hr0, hr1⟩

end Mathri.Sinh
