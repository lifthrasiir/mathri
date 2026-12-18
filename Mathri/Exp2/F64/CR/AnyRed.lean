/-
The reduction of `exp2_cr`'s fast path in the caller's mode (`Mathri.Exp2.a2Z`): for a finite
binary64 `x` with `|x| < 1021` and any mode `m`, `s = x + SH` is `SH + k/4096` with
`|x - k/4096| ≤ 1/4096` (`s` lands on either multiple of `1/4096` next to `x`), `s - SH` is
`k/4096` exactly, and `z` is `x - k/4096` rounded once (`a2Red_spec`).
-/
module

public import Mathri.Exp2.F64.CR.AnyFn
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem wSH64_spec' : Fin64 (d64 wSH64) ∧ val (d64 wSH64) = 1649267441664 := by
  have := of_decodes (w := wSH64) (q := 1649267441664) (by decide +kernel)
  exact_mod_cast this

private theorem big1023 {a : ℝ} (h : |a| ≤ 2 ^ 60) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem a2Red_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1021) :
    ∃ k : ℤ, -4403200 ≤ k ∧ k ≤ 4194304 ∧
      (ExecFloat.Binary.toNatBits (a2S m x) : ℤ) % 4503599627370496 = 2251799813685248 + k ∧
      Fin64 (a2Z m x) ∧ |val (a2Z m x) - (val x - k / 4096)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 199 ∧
      |val x - k / 4096| ≤ 1 / 4096 := by
  set X := val x with hXd
  obtain ⟨hSf, hSv⟩ := wSH64_spec'
  set SH : ℝ := 1649267441664 with hSHd
  have hXa := abs_lt.1 hxa
  obtain ⟨hsf, hsv⟩ := addM_spec m hx hSf (by
    rw [hSv]; refine big1023 ((abs_add_le _ _).trans ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1649267441664)]; linarith only [hxa])
  rw [hSv] at hsv
  have hs : a2S m x = ExecFloat.Binary.add x (d64 wSH64) m := rfl
  rw [← hs] at hsf hsv
  -- the multiples of 1/4096 around `x`
  set k0 : ℤ := ⌊4096 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 4096 * X := Int.floor_le _
  have hk0b : 4096 * X < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -4182017 < k0 := by
    have : (-4182017 : ℝ) < k0 := by linarith only [hk0b, hXa.1]
    exact_mod_cast this
  have hk0hi : k0 < 4182017 := by
    have : (k0 : ℝ) < 4182017 := by linarith only [hk0a, hXa.2]
    exact_mod_cast this
  have h12 : (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
  have g0 : OnGrid (SH + k0 / 4096) := by
    refine ⟨6755399441055744 + k0, -12, ?_, ?_, by norm_num⟩
    · rw [hSHd, h12]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have g1 : OnGrid (SH + ((k0 + 1 : ℤ) : ℝ) / 4096) := by
    refine ⟨6755399441055744 + (k0 + 1), -12, ?_, ?_, by norm_num⟩
    · rw [hSHd, h12]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hs0, hs1⟩ := roundAtM_between m g0 g1
    (by linarith only [hk0a] : SH + (k0 : ℝ) / 4096 ≤ X + SH)
    (by push_cast; linarith only [hk0b])
  rw [← hsv] at hs0 hs1
  have hk0r1 : (-4182017 : ℝ) < k0 := by exact_mod_cast hk0lo
  have hsbig : (2 : ℝ) ^ (40 : ℤ) ≤ |val (a2S m x)| := by
    rw [abs_of_nonneg (by rw [hSHd] at hs0; linarith only [hs0, hk0r1])]
    rw [hSHd] at hs0; norm_num; linarith only [hs0, hk0r1]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hsf) 40 hsbig
  rw [show (40 : ℤ) - 52 = -12 by norm_num] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (a2S m x) = SH + k / 4096 := by
    rw [hn, h12, hkd, hSHd]; push_cast; ring
  have hk0k : (k0 : ℝ) ≤ k := by rw [hsk] at hs0; linarith only [hs0]
  have hkk0 : (k : ℝ) ≤ k0 + 1 := by rw [hsk] at hs1; push_cast at hs1; linarith only [hs1]
  have hkX : |X - k / 4096| ≤ 1 / 4096 := by
    rw [abs_le]; constructor <;> linarith only [hk0k, hkk0, hk0a, hk0b]
  have hk1 : -4403200 ≤ k := by
    have : (-4403200 : ℝ) ≤ k := by linarith only [hk0k, hk0r1]
    exact_mod_cast this
  have hk2 : k ≤ 4194304 := by
    have hk0r2 : (k0 : ℝ) < 4182017 := by exact_mod_cast hk0hi
    have : (k : ℝ) ≤ 4194304 := by linarith only [hkk0, hk0r2]
    exact_mod_cast this
  -- kd = s - SH = k/4096, exactly
  have hkg : OnGrid ((k : ℝ) / 4096) :=
    ⟨k, -12, by rw [h12]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have e : val (a2S m x) - val (d64 wSH64) = k / 4096 := by rw [hsk, hSv, hSHd]; ring
  have hka : |(k : ℝ) / 4096| ≤ 2 ^ 60 := by
    have : |X| ≤ 1021 := hxa.le
    have := abs_le_of_sub (show |(k : ℝ) / 4096 - X| ≤ 1 / 4096 by rw [abs_sub_comm]; exact hkX)
    linarith only [this, ‹|X| ≤ 1021›]
  obtain ⟨hkdf, hkdv⟩ := subM_exact m hsf hSf (by rw [e]; exact big1023 hka) (by rw [e]; exact hkg)
  rw [e] at hkdv
  have hkdd : a2Kd m x = ExecFloat.Binary.sub (a2S m x) (d64 wSH64) m := rfl
  rw [← hkdd] at hkdf hkdv
  -- z = x - kd, rounded once
  obtain ⟨hzf, ez⟩ := subM_err m hx hkdf (by
    rw [hkdv]; exact big1023 (hkX.trans (by norm_num)))
  have hzd : a2Z m x = ExecFloat.Binary.sub x (a2Kd m x) m := rfl
  rw [← hzd] at hzf ez
  rw [hkdv] at ez
  have ez' := weakM ez
  have b := mul_le_mul_of_nonneg_left hkX (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  have hbits := toNatBits_mod_normal (a2S m x) hsf n (-12) (by rw [hn]) (by omega) (by omega)
    (by norm_num)
  refine ⟨k, hk1, hk2, ?_, hzf, by linarith only [ez', b], hkX⟩
  rw [hbits]; omega

end Mathri.Exp2
