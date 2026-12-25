/-
The reduction of `mathri_cbrt_cr` with FMA (`dG`, `dL`, `cbSig`, `cbR`, `Mathri.Cbrt.F64.CR.FastD6`) on
a normal `x`: `∛x = g·(1 + W) = g·(1 + lam)·(1 + V)`, with `(1 + W)³` within `2^-51` of `M·R[j]` and
`(1 + V)³` within `2^-90` (`w_red`), for any polynomial.
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.Cbrt.Red
import Mathri.Cbrt.F64.CR.D6Word
import Mathri.Cbrt.Err
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.Cbrt Mathri.F64 FloatLib.Floats Mathri.Real

set_option exponentiation.threshold 2000

/-- What the reduction gives on the word `u` of a normal number, `v = ∛x`. -/
structure Red (u : BitVec 64) (v W V : ℝ) : Prop where
  fg : Fin64 (dG u)
  g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val (dG u)|
  g2 : |val (dG u)| ≤ 2 ^ (400 : ℤ)
  v : v = val (dG u) * (1 + W)
  w : |W| ≤ 16 / 10000
  fs : Fin64 (cbSig u)
  fr : Fin64 (cbR u)
  r1 : 1 / 2 < val (cbR u)
  r2 : val (cbR u) ≤ 1
  rM : ∃ n : ℤ, val (cbR u) = n / 2 ^ 9
  t : |val (cbSig u) * val (cbR u) - 1| ≤ 299 / 65536
  wc : |(1 + W) ^ 3 - val (cbSig u) * val (cbR u)| ≤ 1 / 2 ^ 51
  fl : Fin64 (dL u)
  l : |val (dL u)| ≤ 1 / 2 ^ 53
  wv : 1 + W = (1 + val (dL u)) * (1 + V)
  vs : |V| ≤ 16 / 10000
  vc : |(1 + V) ^ 3 - val (cbSig u) * val (cbR u)| ≤ 1 / 2 ^ 90

private theorem w_red' {w : ℕ} (hw : w < 2 ^ 64) (h1 : 2 ^ 52 ≤ w % 2 ^ 63)
    (h2 : w % 2 ^ 63 < 2047 * 2 ^ 52) :
    ∃ W V : ℝ, Red (BitVec.ofNat 64 w) (cbrt ((if w < 2 ^ 63 then 1 else -1) * wordAbs (w % 2 ^ 63))) W V := by
  obtain ⟨hRl, hGl, ht⟩ := cbTabOK_spec Data.tabOK
  obtain ⟨hTl, hL⟩ := d6TabOK_spec D6Data.tabOK
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, hti⟩ := ht j hj
  set i := E % 3 with hid
  have hi : i < 3 := by omega
  obtain ⟨hgE, fg, hG⟩ := hti i hi
  obtain ⟨hTg, fl, hl⟩ := hL j hj i hi
  obtain ⟨fG, vG⟩ := dG_val hw h1 h2 hTl hTg hgE
  obtain ⟨fs, vs⟩ := cbSig_spec hw
  have eL := dL_eq hw hTl
  have eR := cbR_eq hw hRl
  rw [← hEd, ← hid, ← hjd] at eL
  rw [← hjd] at eR
  rw [← hEd] at vG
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
  obtain ⟨hMr, hW3, hW1⟩ := red_real hR hG hM1 hM2
  have hsplit : wordAbs (w % 2 ^ 63) = 2 ^ i * val (cbSig (BitVec.ofNat 64 w)) *
      2 ^ (3 * (((E / 3 : ℕ) : ℤ) - 341)) := by
    unfold wordAbs
    rw [vs, show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega,
      show ((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 = (i : ℤ) + 3 * (((E / 3 : ℕ) : ℤ) - 341) - 52 by
        omega, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
    ring
  have k1 : (2 : ℝ) ^ (-341 : ℤ) ≤ 2 ^ (((E / 3 : ℕ) : ℤ) - 341) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have k2 : (2 : ℝ) ^ (((E / 3 : ℕ) : ℤ) - 341) ≤ 2 ^ (399 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have k0 := two_zpow_pos (((E / 3 : ℕ) : ℤ) - 341)
  have r0 : 0 < val (ExecFloat.Binary.ofNatBits (Data.R.getD j 0).toNat : Binary64) := by
    linarith only [hR.r1]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have M1 : 1 ≤ val (cbSig (BitVec.ofNat 64 w)) := by linarith only [hM1, hj0]
  have a1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have g0 := hG.g0
  have g2 := hG.g2
  have ls := abs_le.1 hl.small
  have l0 : 0 < 1 + val (ExecFloat.Binary.ofNatBits
      (D6Data.T.getD (2 * (128 * i + j) + 1) 0).toNat : Binary64) := by linarith only [ls.1]
  have hV3 := ratio_cube (e := 1 / 2 ^ 100) (M := val (cbSig (BitVec.ofNat 64 w)))
    (mul_pos g0 l0) r0 (by linarith only [a1]) hMr
    (hl.cube.trans (by linarith only [a1])) (by norm_num)
  have hsg : |(if w < 2 ^ 63 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
  have r1 := hR.r1
  have r2 := hR.r2
  have rM := hR.rM
  rw [← eR] at hMr hW3 hV3 r1 r2 rM
  rw [← eL] at fl hV3 ls l0
  have hls := hl.small
  rw [← eL] at hls
  rw [← eR] at fr
  have hy0 : 0 < cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w))) :=
    cbrt_pos (mul_pos (by linarith only [a1]) (by linarith only [M1]))
  have hc1 : 1 ≤ cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w))) := by
    rw [← cbrt_eq_of_pow3 (by norm_num : (1 : ℝ) ^ 3 = 1)]
    refine cbrt_le_cbrt ?_
    have := mul_le_mul a1 M1 zero_le_one (by linarith only [a1])
    linarith only [this]
  have hσ : ∀ a : ℝ, cbrt ((if w < 2 ^ 63 then (1 : ℝ) else -1) * a) =
      (if w < 2 ^ 63 then (1 : ℝ) else -1) * cbrt a := fun a => by
    split_ifs
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, cbrt_neg]
  rw [hsplit, hσ, cbrt_mul, cbrt_two_zpow_three]
  clear_value i j E
  clear hσ hTg hgE hti ht hL hl hG hR hsplit
  generalize val (ExecFloat.Binary.ofNatBits (Data.G.getD (128 * i + j) 0).toNat : Binary64) = G at *
  generalize (2 : ℝ) ^ (((E / 3 : ℕ) : ℤ) - 341) = K at *
  generalize (if w < 2 ^ 63 then (1 : ℝ) else -1) = σ at *
  generalize cbrt (2 ^ i * val (cbSig (BitVec.ofNat 64 w))) = Y at *
  have hG1 : 1 / 4 ≤ G := by
    have h2 := (abs_le.1 hW1).2
    have h4 : Y / G ≤ 1 + 16 / 10000 := by linarith only [h2]
    rw [div_le_iff₀ g0] at h4; linarith only [h4, hc1]
  have hab : |val (dG (BitVec.ofNat 64 w))| = G * K := by
    rw [vG, abs_mul, hsg, one_mul, abs_of_pos (mul_pos g0 k0)]
  have vc := hV3.trans (show _ ≤ (1 : ℝ) / 2 ^ 90 by norm_num)
  refine ⟨Y / G - 1, Y / (G * (1 + val (dL (BitVec.ofNat 64 w)))) - 1, fG, ?_, ?_, ?_, hW1, fs, fr, r1, r2, rM,
    hMr, by rwa [add_sub_cancel], fl, hls, ?_,
    small_of_cube (div_pos hy0 (mul_pos g0 l0)) hMr (vc.trans (by norm_num)), by rwa [add_sub_cancel]⟩
  · rw [hab]
    have := mul_le_mul hG1 k1 (two_zpow_pos _).le g0.le
    exact le_trans (by norm_num) this
  · rw [hab]
    exact (mul_le_mul g2 k2 k0.le (by norm_num)).trans (by norm_num)
  · rw [vG, add_sub_cancel]
    have h5 : G * (Y / G) = Y := mul_div_cancel₀ _ g0.ne'
    linear_combination (-σ * K) * h5
  · rw [add_sub_cancel, add_sub_cancel]
    have := g0.ne'
    have := l0.ne'
    field_simp

/-- **The reduction** on a normal `x`. -/
theorem w_red {x : Binary64} (h : dNormal (bits64 x)) :
    Fin64 x ∧ val x ≠ 0 ∧ ∃ W V : ℝ, Red (bits64 x) (cbrt (val x)) W V := by
  have hw := toNatBits_lt64 x
  obtain ⟨h1, h2⟩ := (dNormal_iff hw).1 h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨fx, (val_word_sign x fx).2.2.1 (by omega), ?_⟩
  rw [val_word fx h1]
  exact w_red' hw h1 h2

end Mathri.Cbrt.F64
