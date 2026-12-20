/-
The fast path of the binary32 `atan2pi` programs: on `r` within `atB G = 12·2^-53·G` of the
magnitude `G ∈ [2^-302, 4]` of `atan2(y, x)`, the product `s = r·RN(1/π)` is within `16·2^-53·v` of
`v = G/π` (`fast_spec`). Then

* Ziv's test of `atan2f_cr` on `s` (`r·(1 ∓ 2^-47)` round alike) gives `RN(v)` (`ziv_pass'`);
* the gate of `atan2f_in` on `s` (`s` more than `2^-46·s` from `RN32(s)`) gives ends that enclose
  `v` strictly (`gate_enclX`).
-/
module

public import Mathri.Atanpi.F32.Atan2Ends
public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atan2.F32.CR.Fn
public import Mathri.Atan2.F32.IN.Gate
import Mathri.Atan2.F32.CR.Ziv
import Mathri.Atan2.F32.Tiny
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.Atan (atB)
open Mathri.Atan2 (wZlo wZhi a2fGate)
open Mathri.F32 (k46 m63)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The fast value -/

/-- **`s = r·RN(1/π)` is within `16·2^-53·v` of `v = G/π`.** -/
theorem fast_spec {r : Binary64} (hr : Fin64 r) {G : ℝ} (hG0 : 1 / 2 ^ 302 ≤ G) (hG4 : G ≤ 4)
    (he : |val r - G| ≤ atB G) :
    Fin64 (r * f64w wAtpInvPi) ∧ 1 / 2 ^ 304 ≤ G * (1 / π) ∧ G * (1 / π) ≤ 2 ∧
      |val (r * f64w wAtpInvPi) - G * (1 / π)| ≤ 16 / 2 ^ 53 * (G * (1 / π)) := by
  obtain ⟨fp, ep⟩ := invPi_word
  have hpi := pi_gt_three
  have hpi4 := pi_lt_four
  have hip1 : 1 / π < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi
  have hip2 : 1 / 4 < 1 / π := one_div_lt_one_div_of_lt (by positivity) hpi4
  have hA : 0 < G := lt_of_lt_of_le (by norm_num) hG0
  have hε : (12 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 49 := by norm_num
  have ey : |val r - G| ≤ 12 / 2 ^ 53 * G := he
  have ep' := abs_le.1 ep
  have ey' := abs_le.1 ey
  have hy0 : G / 2 ≤ val r := by linarith only [ey'.1, hA]
  have hy1 : val r ≤ 2 * G := by linarith only [ey'.2, hA]
  set p := val (f64w wAtpInvPi)
  have hp0 : 1 / 5 ≤ p := by linarith only [ep'.1, hip2]
  have hp1 : p ≤ 1 / 2 := by linarith only [ep'.2, hip1]
  have h1 : G / 10 ≤ val r * p := by nlinarith only [hy0, hp0, hA]
  have h2 : val r * p ≤ 2 * G * (1 / 2) :=
    mul_le_mul hy1 hp1 (by linarith only [hp0]) (by linarith only [hA])
  have hyp0 : 0 < val r * p := by linarith only [h1, hA]
  have hfm : Fin64 (r * f64w wAtpInvPi) := mul_fin hr fp (by
    rw [abs_of_pos hyp0]; linarith only [h2, hG4, show (4 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val r * p| := by
    rw [abs_of_pos hyp0]
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 302 / 10 := by norm_num
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 302 / 10 := this
      _ ≤ G / 10 := by linarith only [hG0]
      _ ≤ _ := h1
  have er := roundAtM_relErr .nearest hlo
  rw [← mul_val hfm, abs_of_pos hyp0, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at er
  have := Mathri.Atanpi.mul_invPi_err hA hε ey ep er
  refine ⟨hfm, ?_, ?_, ?_⟩
  · have : 1 / 2 ^ 302 * (1 / 4) ≤ G * (1 / π) :=
      mul_le_mul hG0 hip2.le (by norm_num) hA.le
    linarith only [this]
  · have : G * (1 / π) ≤ 4 * (1 / 3) := mul_le_mul hG4 hip1.le (by positivity) (by norm_num)
    linarith only [this]
  · rwa [show (12 : ℝ) / 2 ^ 53 + 2 / 2 ^ 52 = 16 / 2 ^ 53 by norm_num] at this

/-! ## Ziv's test -/

private theorem wZlo_spec : Fin64 (f64w wZlo) ∧ val (f64w wZlo) = 1 - 1 / 2 ^ 47 := by
  obtain ⟨f, v⟩ := of_decodes (w := wZlo) (q := 140737488355327 / 140737488355328) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wZhi_spec : Fin64 (f64w wZhi) ∧ val (f64w wZhi) = 1 + 1 / 2 ^ 47 := by
  obtain ⟨f, v⟩ := of_decodes (w := wZhi) (q := 140737488355329 / 140737488355328) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- `s·c` for `c = 1 ± 2^-47`: finite, and within `u` (relative) and `η` of `val s · c`. -/
private theorem zmul {r c : Binary64} (hr : Fin64 r) (hc : Fin64 c) {cv : ℝ} (hcv : val c = cv)
    (hc0 : 0 < cv) (hc2 : cv ≤ 2) (hr0 : 0 ≤ val r) (hr5 : val r ≤ 5) :
    Fin64 (r * c) ∧ val r * cv - (u * (val r * cv) + η) ≤ val (r * c) ∧
      val (r * c) ≤ val r * cv + (u * (val r * cv) + η) := by
  have hp0 : 0 ≤ val r * cv := mul_nonneg hr0 hc0.le
  have hf : Fin64 (r * c) := mul_fin hr hc (by
    rw [hcv, abs_of_nonneg hp0]
    have : val r * cv ≤ 5 * 2 := mul_le_mul hr5 hc2 hc0.le (by norm_num)
    linarith only [this, show (10 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])
  have he := roundAt_err (val r * cv)
  rw [← hcv, ← mul_val hf, hcv, abs_of_nonneg hp0] at he
  rw [abs_le] at he
  exact ⟨hf, by linarith only [he.1], by linarith only [he.2]⟩

/-- **The sandwich**: `s·(1 - 2^-47) ≤ v ≤ s·(1 + 2^-47)`, both finite and below `3`. -/
private theorem ziv_sand {s : Binary64} (hs : Fin64 s) {v : ℝ} (hv0 : 1 / 2 ^ 400 ≤ v) (hv2 : v ≤ 2)
    (he : |val s - v| ≤ 16 / 2 ^ 53 * v) :
    Fin64 (s * f64w wZlo) ∧ Fin64 (s * f64w wZhi) ∧ 0 ≤ val (s * f64w wZlo) ∧
      val (s * f64w wZlo) ≤ v ∧ v ≤ val (s * f64w wZhi) ∧ val (s * f64w wZhi) ≤ 3 ∧
      val (s * f64w wZhi) ≤ val s * (1 + 1 / 2 ^ 46) := by
  obtain ⟨fL, vL⟩ := wZlo_spec
  obtain ⟨fH, vH⟩ := wZhi_spec
  have he' := abs_le.1 he
  have hr0 : 0 ≤ val s := by linarith only [he'.1, hv0]
  have hr5 : val s ≤ 5 := by linarith only [he'.2, hv2]
  obtain ⟨mL, lL, uL⟩ := zmul hs fL vL (by norm_num) (by norm_num) hr0 hr5
  obtain ⟨mH, lH, uH⟩ := zmul hs fH vH (by norm_num) (by norm_num) hr0 hr5
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu] at lL uL lH uH
  have hs0 : 1 / 2 ^ 401 ≤ val s := by linarith only [he'.1, hv0]
  have hη' : η ≤ val s / 2 ^ 500 := by
    refine hη.trans ?_
    rw [le_div_iff₀ (by norm_num)]; linarith only [hs0]
  refine ⟨mL, mH, by linarith only [lL, hr0, hη'], by linarith only [uL, he'.2, hη', hr0],
    by linarith only [lH, he'.1, hη', hr0], by linarith only [uH, hr0, he'.2, hv2, hη'], ?_⟩
  linarith only [uH, hη', hr0]

/-- **Ziv's test passes**: `hi` is `RN(v)`. -/
theorem ziv_pass' {s : Binary64} (hs : Fin64 s) {v : ℝ} (hv0 : 1 / 2 ^ 400 ≤ v) (hv2 : v ≤ 2)
    (he : |val s - v| ≤ 16 / 2 ^ 53 * v)
    (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (s * f64w wZhi))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (s * f64w wZlo)))) :
    F32.Fin32 (rndF (s * f64w wZhi)) ∧
      F32.val (rndF (s * f64w wZhi)) = Model.roundAt F32.fmt v := by
  obtain ⟨mL, mH, l0, lv, vh, h3, -⟩ := ziv_sand hs hv0 hv2 he
  obtain ⟨zL, zLv⟩ := rnd_spec mL (by
    rw [abs_of_nonneg l0]; linarith only [lv, hv2, show (2 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  obtain ⟨zH, zHv⟩ := rnd_spec mH (by
    rw [abs_of_nonneg (by linarith only [vh, hv0])]
    linarith only [h3, show (3 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num])
  have e := Mathri.Atan2.val_of_word_eq h
  have l : F32.val (rndF (s * f64w wZlo)) ≤ Model.roundAt F32.fmt v := by
    rw [zLv]; exact Model.roundAt_mono _ lv
  have u' : Model.roundAt F32.fmt v ≤ F32.val (rndF (s * f64w wZhi)) := by
    rw [zHv]; exact Model.roundAt_mono _ vh
  rw [← e] at l
  exact ⟨zH, le_antisymm l u'⟩

/-! ## The gate -/

/-- A normal word less `46·2^52`: the value divided by `2^46`. -/
private theorem wordAbs_sub46 {a : ℕ} (ha : 47 * 2 ^ 52 ≤ a) :
    wordAbs (a - 46 * 2 ^ 52) = wordAbs a / 2 ^ 46 := by
  unfold wordAbs
  have h1 : (a - 46 * 2 ^ 52) % 2 ^ 52 = a % 2 ^ 52 := by omega
  have h2 : (a - 46 * 2 ^ 52) / 2 ^ 52 = a / 2 ^ 52 - 46 := by omega
  rw [h1, h2, show (((a / 2 ^ 52 - 46 : ℕ) : ℤ) - 1075) = (((a / 2 ^ 52 : ℕ) : ℤ) - 1075) - 46 by
    omega, zpow_sub₀ (by norm_num)]
  norm_num
  ring

/-- **The gate**: when it passes on a binary64 `r ≥ 2^-900`, `r` is more than `2^-46·r` from
`RN32(r)`. -/
private theorem gate_spec {r : Binary64} (rf : Fin64 r) (hr : (2 : ℝ) ^ (-900 : ℤ) ≤ val r)
    (hc : F32.Fin32 (rndF r)) (hcv : F32.val (rndF r) = Model.roundAt F32.fmt (val r))
    (hg : a2fGate r = true) : val r / 2 ^ 46 < |val r - F32.val (rndF r)| := by
  obtain ⟨hs, hE, hv⟩ := Mathri.Atan2.word_pos rf (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hr)
  set a := ExecFloat.Binary.toNatBits r with had
  have hE47 : 47 * 2 ^ 52 ≤ a := by
    by_contra h
    have hb := (wordAbs_bounds a).2
    rw [← hv] at hb
    have : (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-900 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (lt_of_le_of_lt hr (lt_of_lt_of_le hb this))
  obtain ⟨fe, ve⟩ := F32.sub_rn_exact rf hc hcv
  set e := r - F64.extF (rndF r) with hed
  have hk : (k46).toNat = 46 * 2 ^ 52 := rfl
  have ha64 : (BitVec.ofNat 64 a &&& m63).toNat = a := by
    rw [show m63 = 0x7fffffffffffffff#64 from rfl, F64.and_mask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 r), Nat.mod_eq_of_lt hs]
  have hW : ((BitVec.ofNat 64 a &&& m63) - k46).toNat = a - 46 * 2 ^ 52 := by
    rw [BitVec.toNat_sub, ha64, hk]; omega
  have hEm : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) &&& m63).toNat =
      ExecFloat.Binary.toNatBits e % 2 ^ 63 := by
    rw [show m63 = 0x7fffffffffffffff#64 from rfl, F64.and_mask, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (toNatBits_lt64 e)]
  unfold a2fGate at hg
  rw [decide_eq_true_eq, hW, hEm] at hg
  have hEn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits e % 2 ^ 63 := by omega
  have hve := val_word fe hEn
  have hae : |val e| = wordAbs (ExecFloat.Binary.toNatBits e % 2 ^ 63) := by
    rw [hve, abs_mul, abs_of_pos (wordAbs_pos _)]
    split_ifs <;> simp
  have hlt := wordAbs_lt (show 2 ^ 52 ≤ a - 46 * 2 ^ 52 by omega) hg
  rw [wordAbs_sub46 hE47, ← hv, ← hae, ve] at hlt
  exact hlt

/-- **The fast ends enclose `v` strictly** when the gate passes on `s`. -/
theorem gate_enclX {s : Binary64} (sf : Fin64 s) {v : ℝ} (hv0 : 1 / 2 ^ 400 ≤ v) (hv2 : v ≤ 2)
    (he : |val s - v| ≤ 16 / 2 ^ 53 * v) (hg : a2fGate s = true) :
    F32.EnclX (F32.tailF s).1 (F32.tailF s).2.1 v := by
  have re' := abs_le.1 he
  have hv0' : 0 < v := lt_of_lt_of_le (by norm_num) hv0
  have hr0 : v / 2 ≤ val s := by nlinarith only [re'.1, hv0']
  have hs0 : 0 < val s := by linarith only [hr0, hv0']
  have hr4 : val s ≤ 3 := by nlinarith only [re'.2, hv2]
  obtain ⟨hc, hcv⟩ := rnd_spec sf (by rw [abs_of_pos hs0]; exact hr4.trans (by norm_num))
  by_cases hc0 : F32.val (rndF s) = 0
  · -- `s ≤ 2^-150`: `[+0, 2^-149]`
    rw [tailF_zero sf hs0 hc hcv hc0]
    have hp150 : val s ≤ 2 ^ (-150 : ℤ) := by
      by_contra h; push Not at h
      exact F32.rn_ne_zero (by rwa [abs_of_pos hs0]) (hcv ▸ hc0)
    refine enclX_zero1 hv0' ?_
    have e1 : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
    have e2 : (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 := by norm_num
    rw [e1] at hp150; rw [e2]
    nlinarith only [re'.1, hp150, hv2, hv0']
  have hr900 : (2 : ℝ) ^ (-900 : ℤ) ≤ val s :=
    le_trans (by norm_num) (le_trans (by linarith only [hv0] : (1 : ℝ) / 2 ^ 401 ≤ v / 2) hr0)
  have hgap := gate_spec sf hr900 hc hcv hg
  have hs : ∀ y : Binary32, F32.Fin32 y → 16 / 2 ^ 53 * v < |F32.val y - v| := by
    intro y hy
    have hn := F32.round_nearest (F32.onGrid_val hy) (val s)
    rw [← hcv, abs_sub_comm] at hn
    have t := abs_sub_abs_le_abs_sub (F32.val y - val s) (v - val s)
    rw [show F32.val y - val s - (v - val s) = F32.val y - v by ring, abs_sub_comm v] at t
    nlinarith only [t, hn, hgap, he, hr0, hv0']
  exact F32.tail_enclX sf hc hcv (.inr hc0) he hs

end Mathri.Atanpi
