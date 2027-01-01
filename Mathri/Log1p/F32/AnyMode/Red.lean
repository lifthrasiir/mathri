/-
The reduction of `log1pf_pN` with FMA (`Mathri.Log1p.l1p32RedIR`) in any rounding mode `m`, for every `x > -1` below
`2^126`: `kk` and `s` from the word of `1 + x` rounded in `m` (`redM`), and `f` (`fM_spec`), which is
`x` at `k = 0`. `kk - 128` is in `Mathri.Log1p.F32.AnyMode.Cvt`.
-/
module

public import Mathri.Log1p.F32.PnFn
public import Mathri.IR.Mode
import Mathri.Log2.F32.PnErr
import Mathri.Log1p.F32.PnCore
import Mathri.F32.ModeErr
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (LP32Words baseL d32 wOne32 wAdd32 w128f hornR baseL_bounds wOff32)

set_option exponentiation.threshold 2000

/-! ## The model -/

def kkM (m : IR.Mode) (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (d32 wOne32) x m)) + wAdd32) >>> 23

def sM (m : IR.Mode) (x : Binary32) : Binary32 := ExecFloat.Binary.ofNatBits (wInfW32 - (kkM m x <<< 23)).toNat

/-! ## The reduction -/

set_option maxHeartbeats 1000000 in
/-- **The reduction in the mode `m`.** -/
theorem redM (m : IR.Mode) {x : Binary32} (hx : Fin32 x) (hhi : |val x| < 2 ^ 126) (h1 : -1 < val x) :
    ∃ q : ℕ, (kkM m x).toNat = q ∧ 104 ≤ q ∧ q ≤ 254 ∧
      Fin32 (sM m x) ∧ val (sM m x) = 2 ^ ((128 : ℤ) - q) ∧
      359 / 512 - 1 / 2 ^ 21 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q) ∧
      (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 21 := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  push_cast at v1
  have hX := abs_lt.1 hhi
  have hge := one_add_ge hx h1
  have hs : |val (d32 wOne32) + val x| ≤ 2 ^ (127 : ℤ) := by
    rw [v1, abs_le]; constructor <;> norm_num at hX ⊢ <;> linarith only [hX.2, hge]
  obtain ⟨fu, eu, -⟩ := addM_big m f1 hx hs
  have hkd : kkM m x = (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add (d32 wOne32) x m)) +
    wAdd32) >>> 23 := rfl
  have hsm : sM m x = ExecFloat.Binary.ofNatBits (wInfW32 - (kkM m x <<< 23)).toNat := rfl
  set u := ExecFloat.Binary.add (d32 wOne32) x m with hud
  rw [v1, abs_of_pos (show (0 : ℝ) < 1 + val x by linarith only [hge])] at eu
  have hu1 := abs_le.1 eu
  have hulo' : (1 - 1 / 2 ^ 20) / 2 ^ 24 ≤ val u := by linarith only [hu1.1, hge]
  have hulo : 1 / 2 ^ 25 ≤ val u := by linarith only [hulo']
  have huhi : val u ≤ 2 ^ 126 * (1 + 1 / 2 ^ 20) := by linarith only [hu1.2, hX.2]
  have hb := F32.bits32_lt u
  obtain ⟨-, hs1, -, -⟩ := val_word_sign u fu
  have hwpos : ExecFloat.Binary.toNatBits u < 2 ^ 31 := by
    by_contra k; have := hs1 (by omega); linarith only [this, hulo]
  have hwm : ExecFloat.Binary.toNatBits u % 2 ^ 31 = ExecFloat.Binary.toNatBits u :=
    Nat.mod_eq_of_lt hwpos
  have hw1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits u := by
    by_contra k
    have w0 : F32.wordAbs32 (2 ^ 23) = 2 ^ (-126 : ℤ) := by unfold F32.wordAbs32; norm_num
    have := (word_cmp32 fu (c := 2 ^ 23) le_rfl).1 (by omega)
    rw [w0, abs_of_pos (by linarith only [hulo]), show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by norm_num]
      at this
    linarith only [this, hulo]
  have hw2 : ExecFloat.Binary.toNatBits u < 0x7f800000 := by
    have := F32.fin_ax fu; rw [F32.ax_toNat, hwm] at this; exact this
  obtain ⟨q, j, zw, -, hq3, hj, hz1, hz2, hkk, -, -, hzx⟩ :=
    Log2.lq32_red_word (ExecFloat.Binary.toNatBits u) hw1 hw2
  obtain ⟨-, huv⟩ := Log2.f32_self hw1 hw2
  rw [← huv] at hzx
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨hzlo, hzhi⟩ := Log2.lp32_zrange (zw := zw) (by omega) (by omega)
  set z := Log2.wordAbs32 zw
  have hkk' : (kkM m x).toNat = q := by rw [hkd]; exact hkk
  set P2 : ℝ := 2 ^ ((q : ℤ) - 128) with hP2
  have hP0 : 0 < P2 := zpow_pos (by norm_num) _
  have hq1 : 104 ≤ q := by
    by_contra k
    have hp : P2 ≤ 1 / 2 ^ 25 := by
      have : P2 ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rwa [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at this
    have h2 : z * P2 ≤ 359 / 256 * (1 / 2 ^ 25) := mul_le_mul hzhi hp hP0.le (by norm_num)
    linarith only [hzx, h2, hulo']
  have hq2 : q ≤ 254 := by
    by_contra k
    have hp : (2 : ℝ) ^ 127 ≤ P2 := by
      have : (2 : ℝ) ^ (127 : ℤ) ≤ P2 := zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using this
    have h2 : 359 / 512 * 2 ^ 127 ≤ z * P2 := mul_le_mul hzlo hp (by norm_num)
      (by linarith only [hzlo])
    linarith only [hzx, h2, huhi]
  refine ⟨q, hkk', hq1, hq2, ?_⟩
  have hsw : (wInfW32 - (kkM m x <<< 23)).toNat = (255 - q) * 2 ^ 23 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, hkk', Nat.shiftLeft_eq,
      show wInfW32.toNat = 0x7f800000 from rfl]
    have : q * 2 ^ 23 % 2 ^ 32 = q * 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  obtain ⟨fS, vS⟩ := wordS hq1 hq2
  rw [← hsw, ← hsm] at fS vS
  refine ⟨fS, vS, ?_⟩
  set S : ℝ := 2 ^ ((128 : ℤ) - q) with hSdef
  have hS0 : 0 < S := zpow_pos (by norm_num) _
  have hPS : P2 * S = 1 := by
    rw [hP2, hSdef, ← zpow_add₀ (by norm_num)]; norm_num
  have hzM : z = val u * S := by rw [← hzx, mul_assoc, hPS, mul_one]
  have hS25 : S ≤ 2 ^ 24 := by
    have : S ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  set M := (1 + val x) * S
  have hM0 : 0 ≤ M := mul_nonneg (by linarith only [hge]) hS0.le
  have hzd : |z - M| ≤ 2 / 2 ^ 24 * M + 1 / 2 ^ 125 := by
    rw [hzM, show val u * S - M = (val u - (1 + val x)) * S by ring, abs_mul, abs_of_pos hS0]
    have := mul_le_mul_of_nonneg_right eu hS0.le
    have h3 : 2 * (1 / 2 ^ 150) * S ≤ 2 * (1 / 2 ^ 150) * 2 ^ 24 :=
      mul_le_mul_of_nonneg_left hS25 (by norm_num)
    have h4 : (2 / 2 ^ 24 * (1 + val x) + 2 * (1 / 2 ^ 150)) * S = 2 / 2 ^ 24 * M + 2 * (1 / 2 ^ 150) * S := by ring
    linarith only [this, h3, h4]
  have hzd' := abs_le.1 hzd
  constructor <;> linarith only [hzd'.1, hzd'.2, hzlo, hzhi, hM0]

/-- `f` in the mode `m`: within `2^-22` of `M - 1`, and `x` at `q = 128`. -/
theorem fM_spec (m : IR.Mode) {x s : Binary32} {q : ℕ} (hx : Fin32 x) (hq1 : 104 ≤ q) (hq2 : q ≤ 254)
    (fS : Fin32 s) (vS : val s = 2 ^ ((128 : ℤ) - q))
    (hM1 : 359 / 512 - 1 / 2 ^ 21 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q))
    (hM2 : (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 21) :
    Fin32 (ExecFloat.Binary.fma x s (ExecFloat.Binary.sub s (d32 wOne32) m) m) ∧
      |val (ExecFloat.Binary.fma x s (ExecFloat.Binary.sub s (d32 wOne32) m) m) -
        ((1 + val x) * 2 ^ ((128 : ℤ) - q) - 1)| ≤ 1 / 2 ^ 22 ∧
      (q = 128 → val (ExecFloat.Binary.fma x s (ExecFloat.Binary.sub s (d32 wOne32) m) m) = val x) := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  push_cast at v1
  set S : ℝ := 2 ^ ((128 : ℤ) - q) with hSd
  have hS0 : 0 < S := zpow_pos (by norm_num) _
  have hS24 : S ≤ 2 ^ 24 := by
    have : S ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  obtain ⟨fT, eT, xT⟩ := subM_big m fS f1 (by
    rw [vS, v1, abs_le]; constructor <;> norm_num at hS24 ⊢ <;> linarith only [hS0, hS24])
  rw [vS, v1] at eT xT
  set t := ExecFloat.Binary.sub s (d32 wOne32) m
  have eT' : |val t - (S - 1)| ≤ 2 / 2 ^ 24 + 2 * (1 / 2 ^ 150) := by
    by_cases h : q ≤ 152
    · rw [xT (onGrid_s1 hq1 h), sub_self, abs_zero]; positivity
    · have hS1 : S ≤ 1 := by
        have : S ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      have hSa : |S - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hS0, hS1]
      exact eT.trans (by linarith only [hSa])
  have e : val x * val s + val t - ((1 + val x) * S - 1) = val t - (S - 1) := by rw [vS]; ring
  have h1 : |val x * val s + val t - ((1 + val x) * S - 1)| ≤ 2 / 2 ^ 24 + 2 * (1 / 2 ^ 150) := by rw [e]; exact eT'
  have h2 : |val x * val s + val t| ≤ 42 / 100 := by
    have := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hM1, hM2]
  obtain ⟨fr, er, xr⟩ := fmaM_step m hx fS fT (h2.trans (by norm_num))
  have := abs_sub_le (val (ExecFloat.Binary.fma x s t m)) (val x * val s + val t) ((1 + val x) * S - 1)
  refine ⟨fr, by linarith only [this, er, h1, h2], fun hq => ?_⟩
  have e0 : val x * val s + val t = val x := by
    have hS1 : S = 1 := by rw [hSd, hq]; norm_num
    rw [vS, xT (onGrid_s1 hq1 (by omega)), hS1]; ring
  rw [xr (by rw [e0]; exact onGrid_val hx), e0]

end Mathri.Log1p
