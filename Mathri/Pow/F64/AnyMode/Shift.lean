/-
Adding `1.5·2^44` in any rounding mode rounds `t` to `k/256`, a multiple of `1/256` next to it on one side or the other:
the rest of `t` is at most a whole step, `1/256`, and the word of the sum gives `k` (`shiftM`).
-/
module

public import Mathri.F64.Mode
public import Mathri.Exp2.F64.P1.Fn
public import Mathri.Pow.F64.CR.FastFn
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (wSH44)

set_option exponentiation.threshold 2000

theorem eta_tiny : (η : ℝ) ≤ 1 / 2 ^ 900 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem shift_spec : Fin64 (d64 wSH44) ∧ val (d64 wSH44) = 26388279066624 := by
  have := of_decodes (w := wSH44) (q := 26388279066624) (by decide +kernel)
  push_cast at this; exact this

/-- The reduction `t - (v - 1.5·2^44)`, `v = t + 1.5·2^44`, in any mode: `k/256` is a multiple of `1/256` next to `t`. -/
theorem shiftM (m : Mode) {t : Binary64} (ft : Fin64 t) (hlo : -1000 ≤ val t) (hhi : val t ≤ 1000) :
    ∃ k : ℤ, |k| ≤ 256256 ∧ |val t - k / 256| ≤ 1 / 256 ∧ Fin64 (sub64M m t (sub64M m (add64M m t (d64 wSH44)) (d64 wSH44))) ∧
      |val (sub64M m t (sub64M m (add64M m t (d64 wSH44)) (d64 wSH44)))| ≤ 1 / 256 ∧
      |val (sub64M m t (sub64M m (add64M m t (d64 wSH44)) (d64 wSH44))) - (val t - k / 256)| ≤ 1 / 2 ^ 56 ∧
      (ExecFloat.Binary.toNatBits (add64M m t (d64 wSH44)) : ℤ) % 4503599627370496 = 2251799813685248 + k := by
  set X := val t with hXd
  obtain ⟨hSf, hSv⟩ := shift_spec
  set SH : ℝ := 26388279066624 with hSHd
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨hsf, hsv0⟩ := addM_spec m ft hSf (by
    rw [hSv, ← hXd]
    refine le_trans ?_ big
    rw [abs_le, hSHd]; constructor <;> linarith only [hlo, hhi])
  rw [hSv, ← hXd] at hsv0
  set k0 : ℤ := ⌊256 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 256 * X := Int.floor_le _
  have hk0b : 256 * X < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -256256 < k0 := by
    have : (-256256 : ℝ) < k0 := by linarith only [hk0b, hlo]
    exact_mod_cast this
  have hk0hi : k0 < 256256 := by
    have : (k0 : ℝ) < 256256 := by linarith only [hk0a, hhi]
    exact_mod_cast this
  have h8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
  have hg0 : OnGrid (SH + k0 / 256) := by
    refine ⟨6755399441055744 + k0, -8, ?_, ?_, by norm_num⟩
    · rw [hSHd, h8]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hg1 : OnGrid (SH + (k0 + 1 : ℤ) / 256) := by
    refine ⟨6755399441055744 + (k0 + 1), -8, ?_, ?_, by norm_num⟩
    · rw [hSHd, h8]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := X + SH) (by linarith only [hk0a])
    (by push_cast; linarith only [hk0b])
  rw [← hsv0] at hb0 hb1
  change SH + k0 / 256 ≤ val (add64M m t (d64 wSH44)) at hb0
  change val (add64M m t (d64 wSH44)) ≤ SH + (k0 + 1 : ℤ) / 256 at hb1
  change Fin64 (add64M m t (d64 wSH44)) at hsf
  set s := add64M m t (d64 wSH44) with hsd
  have k0r : (-256256 : ℝ) < k0 := by exact_mod_cast hk0lo
  have hsbig : (2 : ℝ) ^ (44 : ℤ) ≤ |val s| := by
    have h44 : (2 : ℝ) ^ (44 : ℤ) = 17592186044416 := by norm_num
    rw [hSHd] at hb0
    rw [h44, abs_of_nonneg (by linarith only [hb0, k0r])]
    linarith only [hb0, k0r]
  obtain ⟨mm, hm⟩ := exists_int_of_le (onGrid_val hsf) 44 hsbig
  rw [show (44 : ℤ) - 52 = -8 by norm_num] at hm
  set k : ℤ := mm - 6755399441055744 with hkd
  have hsk : val s = SH + k / 256 := by rw [hm, h8, hkd, hSHd]; push_cast; ring
  rw [hsk] at hb0 hb1
  push_cast at hb1
  have j1 : (k0 : ℝ) ≤ k := by linarith only [hb0]
  have j2 : (k : ℝ) ≤ k0 + 1 := by linarith only [hb1]
  have i1 : k0 ≤ k := by exact_mod_cast j1
  have i2 : k ≤ k0 + 1 := by exact_mod_cast j2
  have hkX : |X - k / 256| ≤ 1 / 256 := by
    rw [abs_le]; constructor <;> linarith only [j1, j2, hk0a, hk0b]
  have hkg : OnGrid ((k : ℝ) / 256) :=
    ⟨k, -8, by rw [h8]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hsSH : val s - val (d64 wSH44) = k / 256 := by rw [hsk, hSv, hSHd]; ring
  have k1r : (-256256 : ℝ) ≤ k := k0r.le.trans j1
  have k2r : (k : ℝ) ≤ 256256 := by exact_mod_cast (by omega : k ≤ 256256)
  obtain ⟨hkdf, hkdv0⟩ := subM_exact m hsf hSf (by
    rw [hsSH]
    refine le_trans ?_ big
    rw [abs_le]; constructor <;> linarith only [k1r, k2r]) (by rw [hsSH]; exact hkg)
  set kd := sub64M m s (d64 wSH44) with hkdd
  have hkdv : val kd = k / 256 := hkdv0.trans hsSH
  have hXk : |val t - val kd| ≤ 1 / 256 := by rw [hkdv, ← hXd]; exact hkX
  obtain ⟨hrf, vr⟩ := subM_spec m ft hkdf (hXk.trans (le_trans (by norm_num) big))
  obtain ⟨-, er⟩ := subM_err m ft hkdf (hXk.trans (le_trans (by norm_num) big))
  have g256 : OnGrid (1 / 256 : ℝ) := ⟨1, -8, by rw [h8]; norm_num, by norm_num, by norm_num⟩
  have gm : OnGrid (-(1 / 256) : ℝ) := onGrid_neg g256
  obtain ⟨z1, z2⟩ := abs_le.1 hXk
  obtain ⟨b1, b2⟩ := roundAtM_between m gm g256 z1 z2
  rw [← vr] at b1 b2
  rw [hkdv, ← hXd] at er
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at er
  refine ⟨k, by rw [abs_le]; constructor <;> omega, hkX, hrf, abs_le.2 ⟨b1, b2⟩, er.trans ?_, ?_⟩
  · have a : 1 / 2 ^ 52 * |X - k / 256| ≤ 1 / 2 ^ 52 * (1 / 256) := mul_le_mul_of_nonneg_left hkX (by norm_num)
    have e9 := eta_tiny
    have c : (1 : ℝ) / 2 ^ 52 * (1 / 256) + 2 * (1 / 2 ^ 900) ≤ 1 / 2 ^ 56 := by norm_num
    linarith only [a, e9, c]
  · have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) (-8)
      (by rw [hsk, h8, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
    rw [hbits]; ring

end Mathri.Pow.F64.AnyMode
