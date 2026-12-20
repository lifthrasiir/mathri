/-
The binary64 approximations of `cbrt_cr`: `r0 = G[128i + j]·Q(s·R[j] - 1)` within `4·2^-51` of
`∛(2^i·s)`, relatively, in every mode (`r0_err`: `Mathri.Cbrt.F32.core_err` and one more rounding),
and `qd = (1/3)/(r0·r0)` within `2^-50` of `1/(3·r0²)`, relatively (`qd_err`).
-/
module

public import Mathri.Cbrt.F64.CR.Fn
public import Mathri.Cbrt.F32.Tab
public import Mathri.Real.Cbrt
import Mathri.Cbrt.F32.Err
import Mathri.Cbrt.F32.Dec
import Mathri.F64.ModeDiv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Real (cbrt)
open Mathri.Cbrt.F32 (cbSig cbR cbPolyM CbR CbG)

set_option exponentiation.threshold 2000

/-- **`G[128i + j]`.** -/
theorem cbG_eq {w i : ℕ} (hw : w < 2 ^ 64) (hi : i < 3) :
    cbG (BitVec.ofNat 64 w) (BitVec.ofNat 64 i) =
      ExecFloat.Binary.ofNatBits (F32.Data.G.getD (128 * i + w % 2 ^ 52 / 2 ^ 45) 0).toNat := by
  obtain ⟨-, hG, -⟩ := F32.cbTabOK_spec F32.Data.tabOK
  unfold cbG
  have hidx : (((BitVec.ofNat 64 i <<< 7) + ((BitVec.ofNat 64 w >>> 45) &&& 127#64)).setWidth 32).toNat %
      F32.Data.G.length = 128 * i + w % 2 ^ 52 / 2 ^ 45 := by
    rw [hG, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, F32.idxJ hw,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    have : w % 2 ^ 52 / 2 ^ 45 < 128 := by omega
    rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    omega
  rw [hidx]

/-- **`r0` near `∛(2^i·s)`**, `s = 1 + F/2^52` the significand of the word `w`. -/
theorem r0_err (m : Mode) {w i : ℕ} (hw : w < 2 ^ 64) (hi : i < 3) :
    Fin64 (cbR0 m (BitVec.ofNat 64 w) (BitVec.ofNat 64 i)) ∧
      |val (cbR0 m (BitVec.ofNat 64 w) (BitVec.ofNat 64 i)) -
        cbrt (2 ^ i * (((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52))| ≤
        4 / 2 ^ 51 * cbrt (2 ^ i * (((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) / 2 ^ 52)) := by
  obtain ⟨hRl, -, ht⟩ := F32.cbTabOK_spec F32.Data.tabOK
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, hti⟩ := ht j hj
  obtain ⟨-, fg, hG⟩ := hti i hi
  unfold cbR0
  rw [F32.cbR_eq hw hRl, cbG_eq hw hi]
  obtain ⟨fs, vs⟩ := F32.cbSig_spec hw
  have hF1 : j * 2 ^ 45 ≤ w % 2 ^ 52 := by omega
  have hF2 : w % 2 ^ 52 ≤ (j + 1) * 2 ^ 45 := by omega
  have hM1 : 1 + (j : ℝ) / 128 ≤ val (cbSig (BitVec.ofNat 64 w)) := by
    have h : ((2 ^ 52 + j * 2 ^ 45 : ℕ) : ℝ) ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + j * 2 ^ 45 ≤ 2 ^ 52 + w % 2 ^ 52)
    rw [vs, le_div_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hM2 : val (cbSig (BitVec.ofNat 64 w)) ≤ 1 + ((j : ℝ) + 1) / 128 := by
    have h : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 52 + (j + 1) * 2 ^ 45 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 ≤ 2 ^ 52 + (j + 1) * 2 ^ 45)
    rw [vs, div_le_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  obtain ⟨fQ, q1, q2, hcore⟩ := F32.core_err m fs fr hR hG hM1 hM2
  rw [← vs]
  set Qc := cbPolyM m (sub64M m (mul64M m (cbSig (BitVec.ofNat 64 w))
    (ExecFloat.Binary.ofNatBits (F32.Data.R.getD j 0).toNat)) (f64w wOne64))
  set g := (ExecFloat.Binary.ofNatBits (F32.Data.G.getD (128 * i + j) 0).toNat : Binary64)
  set c := cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w)))
  -- `c ∈ [1, 2]`
  have hs1 : 1 ≤ val (cbSig (BitVec.ofNat 64 w)) := by
    have : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
    linarith only [hM1, this]
  have hc1 : 1 ≤ c := by
    rw [show (1 : ℝ) = cbrt 1 from (Mathri.Real.cbrt_eq_of_pow3 (by norm_num)).symm]
    exact Mathri.Real.cbrt_le_cbrt (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hs1)
  have hc2 : c ≤ 2 := by
    have hs2 : val (cbSig (BitVec.ofNat 64 w)) ≤ 2 := by
      have : (j : ℝ) ≤ 127 := by exact_mod_cast (by omega : j ≤ 127)
      linarith only [hM2, this]
    have hi2 : (2 : ℝ) ^ i ≤ 4 := by
      calc (2 : ℝ) ^ i ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    rw [show (2 : ℝ) = cbrt (2 ^ 3) from (Mathri.Real.cbrt_eq_of_pow3 rfl).symm]
    exact Mathri.Real.cbrt_le_cbrt (by nlinarith only [hs2, hi2, hs1])
  -- the product
  have hgQ := abs_le.1 hcore
  have hp1 : 1 / 2 ≤ val g * val Qc := by nlinarith only [hgQ.1, hc1, hc2]
  have hp2 : val g * val Qc ≤ 3 := by nlinarith only [hgQ.2, hc1, hc2]
  obtain ⟨fp, vp⟩ := mulM_spec m fg fQ (by
    rw [abs_of_pos (by linarith only [hp1])]; exact hp2.trans (by norm_num))
  refine ⟨fp, ?_⟩
  have hrel := roundAtM_relErr m (z := val g * val Qc) (by
    rw [abs_of_pos (by linarith only [hp1])]; exact le_trans (by norm_num) hp1)
  rw [← vp, abs_of_pos (show (0 : ℝ) < val g * val Qc by linarith only [hp1])] at hrel
  have hu : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at hrel
  have h3 := abs_le.1 hrel
  rw [abs_le]; constructor <;> nlinarith only [h3.1, h3.2, hgQ.1, hgQ.2, hc1]

/-- `1/3` rounded: `(1 - 2^-54)/3`. -/
private theorem third : Fin64 (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) = (1 - 1 / 2 ^ 54) / 3 := by
  have h := val_ofNatBits_normal false 1021 0x5555555555555 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h.2]; exact ⟨h.1, by norm_num⟩

/-- **`qd = (1/3)/(r0·r0)`** within `2^-50` of `1/(3·r0²)`, relatively, and in `[1/16, 1/2)`. -/
theorem qd_err (m : Mode) {r : Binary64} (hr : Fin64 r) (h1 : 9 / 10 ≤ val r) (h2 : val r ≤ 21 / 10) :
    Fin64 (cbQd m r) ∧ |val (cbQd m r) * (3 * val r ^ 2) - 1| ≤ 1 / 2 ^ 50 ∧
      1 / 16 ≤ val (cbQd m r) ∧ val (cbQd m r) < 1 / 2 := by
  obtain ⟨ft, vt⟩ := third
  have hu : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have hr0 : 0 < val r := by linarith only [h1]
  have hsq1 : 81 / 100 ≤ val r * val r := by nlinarith only [h1]
  have hsq2 : val r * val r ≤ 441 / 100 := by nlinarith only [h1, h2]
  obtain ⟨fp, vp⟩ := mulM_spec m hr hr (by
    rw [abs_of_pos (by positivity)]; exact hsq2.trans (by norm_num))
  have ep := roundAtM_relErr m (z := val r * val r) (by
    rw [abs_of_pos (by positivity)]; exact le_trans (by norm_num) hsq1)
  rw [← vp, hu, abs_of_pos (show (0 : ℝ) < val r * val r by positivity)] at ep
  set p := mul64M m r r
  have ep' := abs_le.1 ep
  have hp1 : 8 / 10 ≤ val p := by nlinarith only [ep'.1, hsq1]
  have hp2 : val p ≤ 45 / 10 := by nlinarith only [ep'.2, hsq2]
  have hp0 : 0 < val p := by linarith only [hp1]
  have hd1 : 1 / 14 ≤ val (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) / val p := by
    rw [vt, le_div_iff₀ hp0]; nlinarith only [hp2]
  have hd2 : val (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) / val p ≤ 5 / 12 := by
    rw [vt, div_le_iff₀ hp0]; nlinarith only [hp1]
  obtain ⟨fq, vq⟩ := divM_spec m ft fp hp0.ne' (by
    rw [abs_of_pos (by linarith only [hd1])]; exact hd2.trans (by norm_num))
  have eq := roundAtM_relErr m (z := val (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) / val p) (by
    rw [abs_of_pos (by linarith only [hd1])]; exact le_trans (by norm_num) hd1)
  rw [← vq, hu, abs_of_pos (show (0 : ℝ) < val (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) / val p by linarith only [hd1])] at eq
  unfold cbQd
  refine ⟨fq, ?_, ?_, ?_⟩
  · -- `qd·3r² = (1 - 2^-54)·(1 + δ2)·r²/p`, `p = r²·(1 + δ1)`
    set q := val (div64M m (ExecFloat.Binary.ofNatBits 0x3fd5555555555555) p)
    rw [vt] at eq hd1 hd2
    set a := val r * val r
    set d := (1 - 1 / 2 ^ 54) / 3 / val p
    have hd : d * val p = (1 - 1 / 2 ^ 54) / 3 := by simp only [d]; field_simp
    have eq' := abs_le.1 eq
    have hsq : 3 * val r ^ 2 = 3 * a := by simp only [a]; ring
    rw [hsq]
    -- `q·3a - 1 = 3a·(q - d) + 3d·(a - p) + (3·d·p - 1)`
    have hid : q * (3 * a) - 1 = 3 * a * (q - d) + 3 * d * (a - val p) + (3 * (d * val p) - 1) := by ring
    rw [hid, hd]
    have t1 : |3 * a * (q - d)| ≤ 3 * a * (1 / 2 ^ 52 * d) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith only [eq'.1], by linarith only [eq'.2]⟩) (by positivity)
    have t2 : |3 * d * (a - val p)| ≤ 3 * d * (1 / 2 ^ 52 * a) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_sub_comm]; exact mul_le_mul_of_nonneg_left ep (by positivity)
    have t3 : |3 * ((1 - 1 / 2 ^ 54 : ℝ) / 3) - 1| = 1 / 2 ^ 54 := by norm_num
    have hda : d * a ≤ 1 / 2 := by
      -- `d·a ≤ d·p·(1 + 2^-51) = (1 - 2^-54)/3·(1 + 2^-51)`
      have : a ≤ val p * (1 + 1 / 2 ^ 51) := by nlinarith only [ep'.1, hsq1]
      have h' := mul_le_mul_of_nonneg_left this (show 0 ≤ d by positivity)
      nlinarith only [h', hd]
    have s1 := abs_add_le (3 * a * (q - d) + 3 * d * (a - val p)) (3 * ((1 - 1 / 2 ^ 54 : ℝ) / 3) - 1)
    have s2 := abs_add_le (3 * a * (q - d)) (3 * d * (a - val p))
    rw [t3] at s1
    have e1 : 3 * a * (1 / 2 ^ 52 * d) = 3 / 2 ^ 52 * (d * a) := by ring
    have e2 : 3 * d * (1 / 2 ^ 52 * a) = 3 / 2 ^ 52 * (d * a) := by ring
    rw [e1] at t1; rw [e2] at t2
    linarith only [s1, s2, t1, t2, hda]
  · have eq' := abs_le.1 eq; nlinarith only [eq'.1, hd1]
  · have eq' := abs_le.1 eq
    have : val (ExecFloat.Binary.ofNatBits 0x3fd5555555555555 : Binary64) / val p ≤ 5 / 12 := hd2
    nlinarith only [eq'.2, this]

end Mathri.Cbrt.F64
