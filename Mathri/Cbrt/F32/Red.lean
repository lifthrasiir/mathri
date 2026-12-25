/-
The reduction of `mathri_cbrtf_cr` with FMA (`uG`, `uSig`, `uR` of `Mathri.Cbrt.F32.CR.FastD3`) on a
normal `x`: `∛x = g·(1 + W)` with `(1 + W)³` within `2^-51` of `M·R[j]` (`u_red`), for any polynomial.
-/
module

public import Mathri.Cbrt.F32.CR.FastD3
public import Mathri.Cbrt.Red
import Mathri.Cbrt.F32.CR.D3Word
import Mathri.Cbrt.F32.Ker
import Mathri.Cbrt.Err
import Mathri.F64.Err
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The range test of a normal `x`. -/
def uNormal (u : BitVec 32) : Prop :=
  ((u &&& 0x7fffffff#32) - 0x800000#32).toNat < (0x7f000000#32).toNat

instance (u : BitVec 32) : Decidable (uNormal u) := inferInstanceAs (Decidable (_ < _))

/-- The range test holds on normal finite `x` only. -/
theorem uNormal_spec {x : Binary32} (h : uNormal (bits32 x)) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ Mathri.F32.Fin32 x ∧ Mathri.F32.val x ≠ 0 := by
  have hw := Mathri.F32.bits32_lt x
  have ha : (bits32 x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.ax_toNat x
  unfold uNormal at h
  rw [BitVec.toNat_sub, ha, show (0x800000#32).toNat = 0x800000 from rfl,
    show (0x7f000000#32).toNat = 0x7f000000 from rfl] at h
  have hx : Mathri.F32.Fin32 x := (Mathri.F32.fin_iff_word x).2 (by omega)
  exact ⟨by omega, hx, (Mathri.F32.val_word_sign x hx).2.2.1 (by omega)⟩

/-- **The reduction.** -/
theorem u_red {x : Binary32} (hn : uNormal (bits32 x)) :
    ∃ W : ℝ, Fin64 (uG (bits32 x)) ∧ Fin64 (uSig (bits32 x)) ∧ Fin64 (uR (bits32 x)) ∧
      (2 : ℝ) ^ (-52 : ℤ) ≤ |val (uG (bits32 x))| ∧ |val (uG (bits32 x))| ≤ 2 ^ 43 ∧
      cbrt (Mathri.F32.val x) = val (uG (bits32 x)) * (1 + W) ∧ |W| ≤ 16 / 10000 ∧
      1 ≤ val (uSig (bits32 x)) ∧ val (uSig (bits32 x)) ≤ 2 ∧
      1 / 2 < val (uR (bits32 x)) ∧ val (uR (bits32 x)) ≤ 1 ∧
      (∃ n : ℤ, val (uR (bits32 x)) = n / 2 ^ 9) ∧
      (∃ n : ℤ, val (uSig (bits32 x)) = n / 2 ^ 23) ∧
      |val (uSig (bits32 x)) * val (uR (bits32 x)) - 1| ≤ 299 / 65536 ∧
      |(1 + W) ^ 3 - val (uSig (bits32 x)) * val (uR (bits32 x))| ≤ 1 / 2 ^ 51 := by
  obtain ⟨h1, hx, h0⟩ := uNormal_spec hn
  have hfin := (Mathri.F32.fin_iff_word x).1 hx
  have hwx := ext_word .nearest hx h1
  obtain ⟨w1, w2, w3⟩ := d3_words (Mathri.F32.bits32_lt x) h1 (by omega) hwx
  rw [w1, w2, w3]
  clear w1 w2 w3
  obtain ⟨hw, hE1, hE2, -, hv⟩ := dec .nearest hx h0
  set w := ExecFloat.Binary.toNatBits (extM .nearest x)
  obtain ⟨hRl, hGl, ht⟩ := cbTabOK_spec Data.tabOK
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, hti⟩ := ht j hj
  set i := (E - 573) % 3 with hid
  obtain ⟨hgE, fg, hG⟩ := hti i (by omega)
  set q := (E - 573) / 3 with hqd
  have hq1 : 100 ≤ q := by omega
  have hq2 : q ≤ 192 := by omega
  rw [cbR_eq hw hRl, cbScale_eq hw hE1 hE2 hGl hgE]
  obtain ⟨fs, vs⟩ := cbSig_spec hw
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
  have hM3 : val (cbSig (BitVec.ofNat 64 w)) ≤ 2 := by
    have : ((j : ℝ) + 1) ≤ 128 := by exact_mod_cast hj
    linarith only [hM2, this]
  have hM0 : 1 ≤ val (cbSig (BitVec.ofNat 64 w)) := by
    have : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
    linarith only [hM1, this]
  obtain ⟨hMr, hW3, hW1⟩ := red_real hR hG hM1 hM2
  set gw := (Data.G.getD (128 * i + j) 0).toNat
  have hs : (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 ∨ (if w < 2 ^ 63 then 0 else 2 ^ 63) = 2 ^ 63 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  obtain ⟨fsc, vsc⟩ := scale_val (s := if w < 2 ^ 63 then 0 else 2 ^ 63) hgE hq1 hq2 hs
  have hσ : (if (if w < 2 ^ 63 then 0 else 2 ^ 63) = 0 then (1 : ℝ) else -1) =
      if w < 2 ^ 63 then 1 else -1 := by
    by_cases h : w < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_right h]
  rw [hσ, ← (g_val hgE).2] at vsc
  set σ : ℝ := if w < 2 ^ 63 then 1 else -1
  set sc := (ExecFloat.Binary.ofNatBits (gw + q * 2 ^ 52 - 150 * 2 ^ 52 + if w < 2 ^ 63 then 0 else 2 ^ 63) :
    Binary64)
  set G := val (ExecFloat.Binary.ofNatBits gw : Binary64)
  set M := val (cbSig (BitVec.ofNat 64 w))
  set K : ℝ := 2 ^ ((q : ℤ) - 150)
  have hK : 2 ^ (-50 : ℤ) ≤ K := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK2 : K ≤ 2 ^ 42 := by
    rw [show (2 : ℝ) ^ 42 = 2 ^ (42 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hK0 : 0 < K := (two_zpow_pos _).trans_le hK
  have hσ1 : |σ| = 1 := abs_sgn _
  have hg0 := hG.g0
  have hsc : |val sc| = G * K := by
    rw [vsc, abs_mul, hσ1, one_mul, abs_of_nonneg (mul_nonneg hg0.le hK0.le)]
  have hc1 : 1 ≤ cbrt (2 ^ i * M) := by
    rw [← cbrt_eq_of_pow3 (by norm_num : (1 : ℝ) ^ 3 = 1)]
    refine cbrt_le_cbrt ?_
    have a1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have := mul_le_mul a1 hM0 zero_le_one (by linarith only [a1])
    linarith only [this]
  have hG1 : 1 / 4 ≤ G := by
    have h2 := (abs_le.1 hW1).2
    have h3 : cbrt (2 ^ i * M) ≤ G * (1 + 16 / 10000) := by
      have h4 : cbrt (2 ^ i * M) / G ≤ 1 + 16 / 10000 := by linarith only [h2]
      rw [div_le_iff₀ hg0] at h4; linarith only [h4]
    linarith only [h3, hc1]
  refine ⟨cbrt (2 ^ i * M) / G - 1, fsc, fs, fr, ?_, ?_, ?_, hW1, hM0, hM3, hR.r1, hR.r2, hR.rM, ?_,
    hMr, by rwa [add_sub_cancel]⟩
  · rw [hsc]
    have := mul_le_mul hG1 hK (two_zpow_pos _).le hg0.le
    exact le_trans (by norm_num) this
  · rw [hsc]
    have := mul_le_mul hG.g2 hK2 hK0.le (by norm_num)
    linarith only [this]
  · rw [hv, wordAbs_split3 hE1, ← vs, cbrt_sgn, cbrt_mul, cbrt_two_zpow_three, vsc, add_sub_cancel]
    have h5 : G * (cbrt (2 ^ i * M) / G) = cbrt (2 ^ i * M) := mul_div_cancel₀ _ hg0.ne'
    linear_combination (-σ * K) * h5
  · refine ⟨2 ^ 23 + (ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ), ?_⟩
    have h52 : w % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 23 * 2 ^ 29 := by
      rw [show w = _ from hwx]; split_ifs <;> omega
    rw [vs, h52]
    generalize ExecFloat.Binary.toNatBits x % 2 ^ 23 = n
    push_cast
    ring

end Mathri.Cbrt.F32
