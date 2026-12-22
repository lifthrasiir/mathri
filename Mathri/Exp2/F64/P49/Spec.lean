/-
The binary64 `exp2_p49` (`Mathri.Exp2.e64sFn`) against its promise: within `2^49` ulp.

On `|x| < 1012` (read off the word, which also excludes NaN and ±∞) the fast path is within `1/16`
of `2^x` relatively (`e2sFast64_ratio`), so within `2^49` ulp: `ulp v ≥ 2^-53·|v|`. Elsewhere the
result is `p0`'s, which keeps the ends of `Exp2SpecEnds64` and is within 1 ulp (`slow`, `p0` with or without FMA).
-/
module

public import Mathri.Exp2.F64.P49.Fn
public import Mathri.Exp2.F64.P1.Spec
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The fast path** with the multiplier `a`, `val a = C`: within `1/16` of `2^z` for every `z` within
`1/128 - 10^-4` of `x·C/2^16`, on `|x| ≤ 1012`, `|x·C| ≤ 66.8·10^6`. -/
theorem e2sFast64_ratio {a x : Binary64} {C : ℝ} (hx : Fin64 x) (ha : Fin64 a) (hav : val a = C)
    (hX : |val x| ≤ 1012) (hC : |C| ≤ 217707) (hXC : |val x * C| ≤ 66800000) {z : ℝ}
    (hz : |val x * C / 65536 - z| ≤ 1 / 128 - 1 / 10000) :
    Fin64 (e2sFast64 a x) ∧ |val (e2sFast64 a x) - (2 : ℝ) ^ z| ≤ 1 / 16 * (2 : ℝ) ^ z := by
  obtain ⟨k, hk, hkX, -, -, hkb⟩ := sch64_s hx ha rfl hav hX hC (hXC.trans (by norm_num))
  have hkX' := abs_le.1 hkX
  have hXC' := abs_le.1 hXC
  have hz' := abs_le.1 hz
  have hk2 : |k| ≤ 66900000 := by
    have h1 : (k : ℝ) ≤ 66900000 := by
      have : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 := by norm_num
      linarith only [hkX'.2, hXC'.2, this]
    have h2 : (-66900000 : ℝ) ≤ k := by
      have : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 := by norm_num
      linarith only [hkX'.1, hXC'.1, this]
    rw [abs_le]; constructor <;> [exact_mod_cast h2; exact_mod_cast h1]
  unfold e2sFast64
  exact e2sWord64_spec hk2 hkb (by
    rw [abs_le]
    have e : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 := by norm_num
    constructor <;> nlinarith only [hkX'.1, hkX'.2, hz'.1, hz'.2, e])

/-- **The fast path of `exp2_p49`**: within `2^49` ulp. -/
theorem e2sFast64_exp2 {x : Binary64} (hx : Fin64 x) (h : |val x| < 1012) :
    Fin64 (e2sFast64 (d64 wSchA2) x) ∧
      |val (e2sFast64 (d64 wSchA2) x) - (2 : ℝ) ^ val x| ≤
        2 ^ (49 : ℤ) * ulp ((2 : ℝ) ^ val x) := by
  have ha : Fin64 (d64 wSchA2) ∧ val (d64 wSchA2) = 65536 := by
    have := of_decodes (w := wSchA2) (q := 65536) (by decide +kernel)
    exact_mod_cast this
  have hXC : |val x * 65536| ≤ 66800000 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)]
    have := mul_le_mul_of_nonneg_right h.le (by norm_num : (0 : ℝ) ≤ 65536)
    linarith only [this]
  obtain ⟨hf, hb⟩ := e2sFast64_ratio hx ha.1 ha.2 h.le (by rw [abs_of_pos (by norm_num)]; norm_num)
    hXC (z := val x) (by
      rw [mul_div_assoc, div_self (by norm_num), mul_one, sub_self, abs_zero]; norm_num)
  refine ⟨hf, hb.trans ?_⟩
  have hT : 0 < (2 : ℝ) ^ val x := Real.rpow_pos_of_pos (by norm_num) _
  have hu := ulp_ge ((2 : ℝ) ^ val x)
  rw [abs_of_pos hT] at hu
  have h1 : 1 / 16 * (2 : ℝ) ^ val x = 2 ^ (49 : ℤ) * (2 ^ (-53 : ℤ) * (2 : ℝ) ^ val x) := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  rw [h1]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

/-- **Within `2^49` ulp**, with no axiom. -/
theorem e64sFn_spec {slow : Mathri.IR.Fn1D} (hs : Exp2Spec64 slow.run 0) (name : String) :
    Exp2Spec64 (e64sFn slow wSchA2 name).run 49 := by
  rw [show (e64sFn slow wSchA2 name).run = e64sF slow.run (d64 wSchA2) from
    funext (e64sFn_run slow wSchA2 name)]
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hs
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 1012) →
      e64sF slow.run (d64 wSchA2) x = slow.run x := by
    intro x hx
    unfold e64sF
    rw [ite_eq_right_iff.2 (fun h => absurd (p1_cond h) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        wP1.toNat
    · have he : e64sF slow.run (d64 wSchA2) x = e2sFast64 (d64 wSchA2) x := by
        unfold e64sF; rw [ite_eq_left hc]
      rw [he]
      exact e2sFast64_exp2 hx (p1_cond hc).2
    · have he : e64sF slow.run (d64 wSchA2) x = slow.run x := by unfold e64sF; rw [ite_eq_right hc]
      rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h1024
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((2 : ℝ) ^ val x))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (49 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h])]
    exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h])]
    exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

end Mathri.Exp2
