/-
The binary32 `compoundnf` within `2^N` ulp (`Mathri.Compoundn.czCore`) against its promise.

On the fast path (`2^-24 ≤ |x| < 2^23`) the kernel `Lg` is within `ρ·|log2(1 + x)|` of `log2(1 + x)`
(`CzLog`, from a bound in ulps by `czLog_of_ulp`: there `|log2(1 + x)| ≥ 2^-49`), `y = (float)n` is
within `2^-24 + 2^-50` of `n` relatively (`czY_spec`), and `Mathri.Pow.pz_fastR` bounds
`2^(y·Lg x)` against `(1 + x)^n` (`τ = 2^-22` covers the roundings of `y` and of the product); the
other inputs run the faithful core, within an ulp.
-/
module

public import Mathri.Compoundn.F32.PnFn
public import Mathri.Compoundn.F32.P0.Spec
public import Mathri.Pow.F32.PnSpecR
import Mathri.Log1p.F32.PnCore
import Mathri.Asinh.F32.P2.Ops
import Mathri.Log2.P1.Table

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F32 Mathri.Pow Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-! ## The `log2(1 + x)` kernel -/

/-- The kernel of `log2(1 + x)`, relatively within `ρ` on the fast path's domain. -/
def CzLog (Lg : Binary32 → Binary32) (ρ : ℝ) : Prop :=
  ∀ x : Binary32, Fin32 x → 1 / 2 ^ 24 ≤ |val x| → |val x| < 2 ^ 23 → -1 < val x →
    Fin32 (Lg x) ∧
      |val (Lg x) - Real.log (1 + val x) / Real.log 2| ≤
        ρ * |Real.log (1 + val x) / Real.log 2|

/-- On the fast path's domain, `|log2(1 + x)| ≥ 2^-49`. -/
theorem abs_log2p1_ge {w : ℝ} (hlo : 1 / 2 ^ 24 ≤ |w|) (hhi : |w| < 2 ^ 23) (h1 : -1 < w) :
    (2 : ℝ) ^ (-126 : ℤ) ≤ |Real.log (1 + w) / Real.log 2| := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2' := Real.log_two_lt_d9
  have hp : 0 < 1 + w := by linarith only [h1]
  have hl : 1 / 2 ^ 48 ≤ |Real.log (1 + w)| := by
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw] at hlo hhi
      have h := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
      rw [Real.log_inv] at h
      have hq : w / (1 + w) ≤ Real.log (1 + w) := by
        have e : (1 + w)⁻¹ - 1 = -(w / (1 + w)) := by field_simp; ring
        linarith only [h, e]
      have hq2 : 1 / 2 ^ 48 ≤ w / (1 + w) := by
        rw [le_div_iff₀ hp]
        have : 1 / 2 ^ 48 * (1 + w) ≤ 1 / 2 ^ 48 * (2 ^ 23 + 2 ^ 23) :=
          mul_le_mul_of_nonneg_left (by linarith only [hhi, hlo]) (by norm_num)
        have : (1 : ℝ) / 2 ^ 48 * (2 ^ 23 + 2 ^ 23) ≤ 1 / 2 ^ 24 := by norm_num
        linarith only [this, hlo, ‹1 / 2 ^ 48 * (1 + w) ≤ 1 / 2 ^ 48 * (2 ^ 23 + 2 ^ 23)›]
      have hpos : 0 ≤ Real.log (1 + w) := le_trans (by positivity) (hq2.trans hq)
      rw [abs_of_nonneg hpos]
      linarith only [hq, hq2]
    · rw [abs_of_neg hw] at hlo
      have h := Real.log_le_sub_one_of_pos hp
      have hneg : Real.log (1 + w) ≤ w := by linarith only [h]
      rw [abs_of_nonpos (by linarith only [hneg, hw])]
      have : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2 ^ 24 := by norm_num
      linarith only [this, hlo, hneg]
  rw [abs_div, abs_of_pos hL2, le_div_iff₀ hL2]
  have e : (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 := by norm_num
  have : (1 : ℝ) / 2 ^ 126 * Real.log 2 ≤ 1 / 2 ^ 48 := by
    have h1 : (1 : ℝ) / 2 ^ 126 * Real.log 2 ≤ 1 / 2 ^ 126 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hL2']) (by norm_num)
    have : (1 : ℝ) / 2 ^ 126 * 1 ≤ 1 / 2 ^ 48 := by norm_num
    linarith only [h1, this]
  rw [e]
  linarith only [this, hl]

/-- A bound in ulps on `log2(1 + x)` is a relative one, `2^NL·2^-23`. -/
theorem czLog_of_ulp {Lg : Binary32 → Binary32} {NL : ℕ}
    (h : ∀ x : Binary32, Fin32 x → 1 / 2 ^ 24 ≤ |val x| → |val x| < 2 ^ 23 → -1 < val x →
      Fin32 (Lg x) ∧ |val (Lg x) - Real.log (1 + val x) / Real.log 2| ≤
        2 ^ (NL : ℤ) * ulp (Real.log (1 + val x) / Real.log 2)) :
    CzLog Lg (2 ^ (NL : ℤ) * 2 ^ (-23 : ℤ)) := by
  intro x hx hlo hhi h1
  obtain ⟨hf, hb⟩ := h x hx hlo hhi h1
  refine ⟨hf, hb.trans ?_⟩
  have hu := ulp_le_rel32 (abs_log2p1_ge hlo hhi h1)
  calc 2 ^ (NL : ℤ) * ulp (Real.log (1 + val x) / Real.log 2)
      ≤ 2 ^ (NL : ℤ) * (2 ^ (-23 : ℤ) * |Real.log (1 + val x) / Real.log 2|) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 2 ^ (NL : ℤ) * 2 ^ (-23 : ℤ) * |Real.log (1 + val x) / Real.log 2| := by ring

/-! ## `(float)n` -/

/-- `(float)n` is finite and within `2^-24 + 2^-50` of `n`, relatively. -/
theorem czY_spec {n : BitVec 64} (hn : n ≠ 0) :
    Fin32 (cvtF n) ∧ |val (cvtF n) - (n.toInt : ℝ)| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 50) * |(n.toInt : ℝ)| := by
  obtain ⟨hcf, hcv⟩ := cvt_spec n
  have hm0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have ha1 : 1 ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  refine ⟨hcf, ?_⟩
  rw [hcv, ← Mathri.Asinh.vr_eq]
  exact Mathri.Asinh.rel32 (by
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 := by norm_num
    linarith only [this, ha1])

/-! ## The core -/

/-- **The core within `2^N` ulp**, around a faithful core `slow`. -/
theorem czCore_spec {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : CzLog Lg ρ)
    (hK : PzKer K ε) (hB : PzBoundT (1 / 2 ^ 22) ρ ε N)
    {slow : Binary32 → BitVec 64 → BitVec 32}
    (hs : ∀ x n, CompoundnDom32 x n → (slow x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (slow x n)) ((1 + val x) ^ n.toInt) 0)
    {x : Binary32} {n : BitVec 64} (hd : CompoundnDom32 x n) :
    (czCore Lg K slow x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (czCore Lg K slow x n)) ((1 + val x) ^ n.toInt) N := by
  have hsl : (slow x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (slow x n)) ((1 + val x) ^ n.toInt) N := by
    obtain ⟨h1, h2⟩ := hs x n hd
    exact ⟨h1, close32_mono h2 hB.N0⟩
  unfold czCore
  by_cases ht : l1p32Test x = 1#32
  · rw [ite_eq_left ht]
    by_cases hg : pzGate (cvtF n * Lg x) = true
    · rw [ite_eq_left hg]
      obtain ⟨hxf, hlo, hhi, h1⟩ := l1p32_dom ht
      obtain ⟨fL, hLb⟩ := hL x hxf hlo hhi h1
      obtain ⟨fy, hy⟩ := czY_spec hd.2.2.2
      obtain ⟨fE, hpos, hb⟩ := pz_fastR hK hB (X := 1 + val x) (Y := (n.toInt : ℝ))
        (L := Lg x) (y := cvtF n) (by linarith only [h1]) hLb hy
        (δ := 1 / 2 ^ 24 + 1 / 2 ^ 50) (by norm_num) hg
      rw [ofW32_wordOf, Real.rpow_intCast] at *
      exact ⟨by rw [wordOf_toNat]; exact word_lt_of_pos fE hpos, Or.inl ⟨fE, hb⟩⟩
    · rw [ite_eq_right hg]; exact hsl
  · rw [ite_eq_right ht]; exact hsl

/-- **`compoundnf` within `2^N` ulp**: the shell around `czCore`. -/
theorem compoundnf_pn {Lg K : Binary32 → Binary32} {ρ ε : ℝ} {N : ℤ} (hL : CzLog Lg ρ)
    (hK : PzKer K ε) (hB : PzBoundT (1 / 2 ^ 22) ρ ε N)
    {slow : Binary32 → BitVec 64 → BitVec 32}
    (hs : ∀ x n, CompoundnDom32 x n → (slow x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (slow x n)) ((1 + val x) ^ n.toInt) 0) :
    CompoundnSpec32 (cmfG (czCore Lg K slow)) N := by
  refine ⟨fun x n hd => ?_, cmfG_ends _⟩
  rw [cmfG_dom _ hd]
  exact (czCore_spec hL hK hB hs hd).2

end Mathri.Compoundn
