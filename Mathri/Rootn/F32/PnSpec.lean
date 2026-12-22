/-
The binary32 `rootnf` within `2^N` ulp (`Mathri.Rootn.rzCore`) against its promise.

`rzY_spec`: `y = 1/(float)n` is within `2.1·2^-24` of `1/n`, relatively, for any `n ≠ 0`: `(float)n`
and the quotient are each within `2^-24 + 2^-50`. On the fast path `Mathri.Pow.pz_fastR` then bounds
`2^(y·log2 x)` against `x^(1/n)` (`τ = 2^-22` covers the roundings of `y` and of the product); the
other inputs run the faithful core, within an ulp.
-/
module

public import Mathri.Rootn.F32.PnFn
public import Mathri.Rootn.F32.P0.Spec
public import Mathri.Pow.F32.PnSpecR
import Mathri.Asinh.F32.P2.Ops
import Mathri.F32.InTiny
import Mathri.Pow.F32.P0.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.F32 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `1/(float)n` is finite and within `2.1·2^-24` of `1/n`, relatively. -/
theorem rzY_spec {n : BitVec 64} (hn : n ≠ 0) :
    Fin32 (rzY n) ∧
      |val (rzY n) - 1 / (n.toInt : ℝ)| ≤ 21 / 10 / 2 ^ 24 * |1 / (n.toInt : ℝ)| := by
  obtain ⟨hcf, hcv⟩ := cvt_spec n
  obtain ⟨hof, hov⟩ := one32_spec
  have hm0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  set m : ℝ := (n.toInt : ℝ) with hm
  have ha1 : 1 ≤ |m| := by
    rw [hm, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  have ha2 : |m| ≤ 2 ^ 63 := by
    have h1 := BitVec.toInt_lt (x := n)
    have h2 := BitVec.le_toInt (x := n)
    rw [hm, ← Int.cast_abs]
    have : |n.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
    exact_mod_cast this
  have hv : Mathri.Asinh.vr = 1 / 2 ^ 24 + 1 / 2 ^ 50 := Mathri.Asinh.vr_eq
  set v := Mathri.Asinh.vr with hvd
  set c := val (cvtF n) with hc
  have hrc : |c - m| ≤ v * |m| := by
    rw [hcv]; exact Mathri.Asinh.rel32 (by
      have : (1 : ℝ) / 2 ^ 100 ≤ 1 := by norm_num
      linarith only [this, ha1])
  have hc1 : (1 - v) * |m| ≤ |c| := by
    have := abs_sub_abs_le_abs_sub m c
    rw [abs_sub_comm] at this
    linarith only [this, hrc]
  have hc2 : |c| ≤ (1 + v) * |m| := by
    have := abs_sub_abs_le_abs_sub c m
    linarith only [this, hrc]
  have hv1 : v ≤ 1 / 2 ^ 23 := by rw [hv]; norm_num
  have hv0 : 0 < v := by rw [hv]; norm_num
  have hcpos : 0 < |c| := by
    have : 0 < (1 - v) * |m| := mul_pos (by linarith only [hv1]) (by linarith only [ha1])
    linarith only [this, hc1]
  have hc0 : c ≠ 0 := abs_pos.1 hcpos
  have hcb : |c| ≤ 2 ^ 64 := by
    have : (1 + v) * |m| ≤ (1 + 1 / 2 ^ 23) * 2 ^ 63 :=
      mul_le_mul (by linarith only [hv1]) ha2 (by linarith only [ha1]) (by norm_num)
    linarith only [this, hc2]
  have hchalf : 1 / 2 ≤ |c| := by
    have h1 : (1 - v) * 1 ≤ (1 - v) * |m| :=
      mul_le_mul_of_nonneg_left ha1 (by linarith only [hv1])
    linarith only [h1, hc1, hv1]
  have hq : |val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) / c| ≤ 2 ^ (127 : ℤ) := by
    rw [hov, abs_div, abs_one, div_le_iff₀ hcpos]
    have h127 : (1 : ℝ) ≤ 2 ^ (127 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    nlinarith only [hchalf, h127]
  have hyf : Fin32 (rzY n) := Mathri.Asinh.div_fin32 hof hcf hc0 hq
  refine ⟨hyf, ?_⟩
  have hyv : val (rzY n) = Model.roundAt fmt (1 / c) := by
    have := Mathri.Asinh.div_val32 (a := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) hcf hyf
    rw [hov] at this
    exact this
  have h1c : |1 / c| = 1 / |c| := by rw [abs_div, abs_one]
  have hz : 1 / 2 ^ 100 ≤ |1 / c| := by
    rw [h1c, div_le_div_iff₀ (by norm_num) hcpos]
    linarith only [hcb, show (2 : ℝ) ^ 64 ≤ 2 ^ 100 by norm_num]
  have hry := Mathri.Asinh.rel32 hz
  have h2 : |1 / c - 1 / m| ≤ v / |c| := by
    have e : 1 / c - 1 / m = (m - c) / (c * m) := by
      have : m ≠ 0 := fun h => by rw [h] at ha1; norm_num at ha1
      field_simp
    rw [e, abs_div, abs_mul, abs_sub_comm, div_le_div_iff₀ (mul_pos hcpos (by linarith only [ha1])) hcpos]
    calc |c - m| * |c| ≤ v * |m| * |c| := mul_le_mul_of_nonneg_right hrc (abs_nonneg c)
      _ = v * (|c| * |m|) := by ring
  rw [hyv]
  have h3 : |Model.roundAt fmt (1 / c) - 1 / m| ≤ 2 * v / |c| := by
    have := abs_sub_le (Model.roundAt fmt (1 / c)) (1 / c) (1 / m)
    rw [h1c] at hry
    have e : v * (1 / |c|) = v / |c| := by ring
    rw [e] at hry
    have e2 : 2 * v / |c| = v / |c| + v / |c| := by ring
    linarith only [this, hry, h2, e2]
  refine h3.trans ?_
  rw [abs_div, abs_one, div_le_iff₀ hcpos]
  have e3 : 21 / 10 / 2 ^ 24 * (1 / |m|) * |c| = 21 / 10 / 2 ^ 24 * (|c| / |m|) := by ring
  rw [e3]
  have h4 : (1 - v) ≤ |c| / |m| := by
    rw [le_div_iff₀ (by linarith only [ha1])]; exact hc1
  have h5 : 21 / 10 / 2 ^ 24 * (1 - v) ≤ 21 / 10 / 2 ^ 24 * (|c| / |m|) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num)
  have h6 : 2 * v ≤ 21 / 10 / 2 ^ 24 * (1 - v) := by rw [hv]; norm_num
  linarith only [h5, h6]

/-- **The core within `2^N` ulp**, around a faithful core `slow`. -/
theorem rzCore_spec {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : PzLog Lg ρ)
    (hK : PzKer K ε) (hB : PzBoundT (1 / 2 ^ 22) ρ ε N)
    {slow : BitVec 32 → BitVec 64 → BitVec 32}
    (hs : ∀ n : BitVec 64, n ≠ 0 → ∀ ax, Fin32 (ofW32 ax) → 0 < val (ofW32 ax) →
      (slow ax n).toNat < 2 ^ 31 ∧
        Close32 (ofW32 (slow ax n)) (val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) 0)
    {n : BitVec 64} (hn : n ≠ 0) {ax : BitVec 32} (hf : Fin32 (ofW32 ax)) (h0 : 0 < val (ofW32 ax)) :
    (rzCore Lg K slow ax n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (rzCore Lg K slow ax n)) (val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) N := by
  have hsl : (slow ax n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (slow ax n)) (val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) N := by
    obtain ⟨h1, h2⟩ := hs n hn ax hf h0
    exact ⟨h1, close32_mono h2 hB.N0⟩
  unfold rzCore
  by_cases ht : pzTestNW ax = true
  · rw [ite_eq_left ht]
    have hw : wordOf (ofW32 ax) = ax := by
      have := ofW32_wordOf (ofW32 ax)
      simp only [wordOf, toNatBits_ofW32] at this ⊢
      exact BitVec.ofNat_toNat _ _ ▸ (BitVec.setWidth_eq ax)
    obtain ⟨h1, h2, h3⟩ := pzTestNW_bits (x := ofW32 ax) (by rw [hw]; exact ht)
    rw [toNatBits_ofW32] at h1 h2 h3
    by_cases hg : pzGate (rzY n * Lg (ofW32 ax)) = true
    · rw [ite_eq_left hg]
      have hne := pz_ne_one hf (by rw [toNatBits_ofW32]; omega) (by rw [toNatBits_ofW32]; exact h3) h0
      obtain ⟨fL, hLb⟩ := hL (ofW32 ax) (by rw [toNatBits_ofW32]; exact h1)
        (by rw [toNatBits_ofW32]; exact h2) hne
      obtain ⟨fy, hy⟩ := rzY_spec hn
      obtain ⟨fE, hpos, hb⟩ := pz_fastR hK hB (X := val (ofW32 ax)) (Y := 1 / (n.toInt : ℝ))
        (L := Lg (ofW32 ax)) (y := rzY n) h0 hLb hy (δ := 21 / 10 / 2 ^ 24) (by norm_num) hg
      rw [ofW32_wordOf]
      exact ⟨by rw [wordOf_toNat]; exact word_lt_of_pos fE hpos, Or.inl ⟨fE, hb⟩⟩
    · rw [ite_eq_right hg]; exact hsl
  · rw [ite_eq_right ht]; exact hsl

/-- **`rootnf` within `2^N` ulp**: the shell around `rzCore`, with the fast path. -/
theorem rootnfQ_pn {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : PzLog Lg ρ)
    (hK : PzKer K ε) (hB : PzBoundT (1 / 2 ^ 22) ρ ε N)
    {slow : BitVec 32 → BitVec 64 → BitVec 32}
    (hs : ∀ n : BitVec 64, n ≠ 0 → ∀ ax, Fin32 (ofW32 ax) → 0 < val (ofW32 ax) →
      (slow ax n).toNat < 2 ^ 31 ∧
        Close32 (ofW32 (slow ax n)) (val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) 0) :
    RootnSpec32 (rootnfQGN (rzCore Lg K slow)) N := by
  rw [rootnfQGN_eq]
  refine ⟨fun x n hd => ?_, rootnfGN_ends _⟩
  refine (rootnfGN_dom _ (fun z r => r ≠ 0 ∧ Close32 z r N)
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun hn ax h1 h2 => ?_) hd).2
  obtain ⟨hm, hc⟩ := rzCore_spec hL hK hB hs hn h1 h2
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

end Mathri.Rootn
