/-
The trivial results of the binary64 `exp10m1`, correctly rounded, by the rounding test of
`Mathri.F64.quickEnds` in front of the slow path:

* `2^-950 ≤ |x| < 2^-68`: `x·log 10`, where both roundings agree;
* `x ≥ 309`: `2^600·2^600`, `+∞`;
* `x ≤ -309`: `2^600·(-2^-600) + 2^-652`, which rounds to `-1`.
-/
module

public import Mathri.F64.QuickLin
public import Mathri.F64.QuickEnds
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.F64.CR.Shell
import Mathri.Exp10m1.Real
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `ch = RN(log 10)`, `lo` and `hi` around `log 10 - ch`; `2^600` and `2^600`, or `2^600` and `-2^-600`, for a
large `x`; `2^-950`, `2^-68` and `309`. -/
def exp10m1Lin : LinQ :=
  { ch := 0x40026bb1bbb55516, lo := 0xbcaf49ad494f23ea, hi := 0xbcaf47ad494e23e9,
    hP := 0x6570000000000000, uP := 0x6570000000000000, hN := 0x6570000000000000,
    uN := 0x9a70000000000000, L := 0x0490000000000000, S := 0x3bb0000000000000, B := 0x4073500000000000 }

theorem exp10m1Lin_ok : exp10m1Lin.Ok := ⟨by decide, by decide, by decide⟩

private theorem vch : Fin64 (d64 exp10m1Lin.ch) ∧
    val (d64 exp10m1Lin.ch) = 2592480341699211 / 1125899906842624 := by
  have := of_decodes (w := exp10m1Lin.ch) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (d64 exp10m1Lin.lo) ∧
    val (d64 exp10m1Lin.lo) = -(4403366443061749 / 2 ^ 104) := by
  have := of_decodes (w := exp10m1Lin.lo) (q := -(4403366443061749 / 2 ^ 104)) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vhi : Fin64 (d64 exp10m1Lin.hi) ∧
    val (d64 exp10m1Lin.hi) = -(8804533862802409 / 2 ^ 105) := by
  have := of_decodes (w := exp10m1Lin.hi) (q := -(8804533862802409 / 2 ^ 105)) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem log10_lo : (2592480341699211 : ℝ) / 1125899906842624 + -(4403366443061749 / 2 ^ 104) +
    1 / 2 ^ 65 ≤ Real.log 10 := by
  have h := ln10_256.1
  unfold l10N l54N Mathri.Real.ln2N256 at h
  push_cast at h
  norm_num at h ⊢
  linarith only [h]

private theorem log10_hi : Real.log 10 + 1 / 2 ^ 65 ≤
    (2592480341699211 : ℝ) / 1125899906842624 + -(8804533862802409 / 2 ^ 105) := by
  have h := ln10_256.2
  unfold l10N l54N Mathri.Real.ln2N256 at h
  push_cast at h
  norm_num at h ⊢
  linarith only [h]

/-- `10^X - 1` against `X·log 10` for a tiny `X`. -/
theorem exp10m1_tiny {X : ℝ} (h : |X| < 1 / 2 ^ 68) :
    |e10m1 X - Real.log 10 * X| ≤ |X| * (15 / 16 / 2 ^ 65) := by
  have l1 := ln10_gt
  have l2 : Real.log 10 ≤ 2303 / 1000 := by
    have := log10_hi
    norm_num at this ⊢; linarith only [this]
  have aX := abs_nonneg X
  have hz : |X * Real.log 10| ≤ |X| * (2303 / 1000) := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 10)]
    exact mul_le_mul_of_nonneg_left l2 aX
  have hz1 : |X * Real.log 10| ≤ 1 := by
    refine hz.trans ?_
    norm_num at h ⊢; linarith only [h, aX]
  have hb := Real.exp_bound hz1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at hb
  norm_num at hb
  have ev : e10m1 X = Real.exp (X * Real.log 10) - 1 := by
    unfold e10m1; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have e : Real.exp (X * Real.log 10) - 1 - Real.log 10 * X =
      Real.exp (X * Real.log 10) - (1 + X * Real.log 10) := by ring
  rw [ev, e]
  refine hb.trans ?_
  have h2 : (|X| * |Real.log 10|) ^ 2 ≤ |X| * (2303 / 1000) * ((1 / 2 ^ 68) * (2303 / 1000)) := by
    rw [← abs_mul, sq]
    exact mul_le_mul hz (hz.trans (mul_le_mul_of_nonneg_right h.le (by norm_num))) (abs_nonneg _)
      (by positivity)
  norm_num at h2 ⊢; linarith only [h2, aX]

/-- **What the block returns** on the inputs it takes. -/
theorem exp10m1Lin_at {x : Binary64} (h : LinTakes exp10m1Lin x) :
    Fin64 x ∧ val x ≠ 0 ∧ (e10m1 (val x) < 2 ^ 1024 → Fin64 (linY exp10m1Lin x) ∧
        val (linY exp10m1Lin x) = Model.roundAt fmt (e10m1 (val x))) ∧
      (2 ^ 1024 ≤ e10m1 (val x) → linY exp10m1Lin x = inf64) := by
  obtain ⟨hx, c⟩ := linTakes_spec exp10m1Lin_ok (by decide) h
  have wL : wordAbs exp10m1Lin.L = 1 / 2 ^ 950 := by unfold wordAbs exp10m1Lin; norm_num
  have wS : wordAbs exp10m1Lin.S = 1 / 2 ^ 68 := by unfold wordAbs exp10m1Lin; norm_num
  have wB : wordAbs exp10m1Lin.B = 309 := by unfold wordAbs exp10m1Lin; norm_num
  -- below `1` the result is below the overflow threshold
  have small : ∀ X : ℝ, X ≤ 1 → ¬ 2 ^ 1024 ≤ e10m1 X := by
    intro X hX hc
    have h1 : (10 : ℝ) ^ X ≤ 10 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hX
    rw [Real.rpow_one] at h1
    have h2 : (10 : ℝ) ≤ 2 ^ 1024 :=
      le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    unfold e10m1 at hc
    linarith only [h1, h2, hc]
  rcases c with ⟨t, h0, h1⟩ | ⟨f, hB⟩
  · rw [wL] at h0
    rw [wS] at h1
    have h1' : |val x| ≤ 1 := h1.le.trans (by norm_num)
    have r := linY_tiny (p := exp10m1Lin) exp10m1Lin_ok (c := Real.log 10) (v := e10m1 (val x)) vch vlo vhi
      (by norm_num) (by norm_num) (by norm_num) log10_lo log10_hi hx t h0 h1' (exp10m1_tiny h1) h.2
    refine ⟨hx, fun e => ?_, fun _ => r, fun hc => ?_⟩
    · rw [e, abs_zero] at h0; norm_num at h0
    · exact absurd hc (small _ (abs_le.1 h1').2)
  · rw [wB] at hB
    have e := linY_far exp10m1Lin_ok f
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by decide) f.1
    have hsgn := sign_word hx h0
    refine ⟨hx, fun ev => by rw [ev, abs_zero] at hB; norm_num at hB, ?_⟩
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [abs_of_pos (hsgn.1 hp)] at hB
      have hov : 2 ^ 1024 ≤ e10m1 (val x) := by
        have h1 : (10 : ℝ) ^ (309 : ℝ) ≤ 10 ^ val x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
        rw [show (309 : ℝ) = ((309 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h2 : (2 : ℝ) ^ 1024 + 1 ≤ 10 ^ 309 := by norm_num
        unfold e10m1
        linarith only [h1, h2]
      refine ⟨fun hc => absurd hov (not_le.2 hc), fun _ => ?_⟩
      rw [e, ite_eq_left hp]
      decide +kernel
    · have hn := hsgn.2 (by have := toNatBits_lt64 x; omega)
      rw [abs_of_neg hn] at hB
      refine ⟨fun _ => ?_, fun hc => absurd hc (small _ (by linarith only [hn]))⟩
      rw [e, ite_eq_right hp, show ExecFloat.Binary.fma (d64 exp10m1Lin.hN) (d64 exp10m1Lin.uN)
        (d64 exp10m1Lin.uN * d64 exp10m1Lin.lo) = d64 0xbff0000000000000 by decide +kernel]
      have m := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
      refine ⟨m.1, m.2.trans ?_⟩
      have l1 := Real.log_two_gt_d9
      have l2 := Real.log_two_lt_d9
      have l3 := ln10_gt
      have hr : 1 ≤ Real.log 10 / Real.log 2 := by
        rw [le_div_iff₀ (by linarith only [l1])]; linarith only [l2, l3]
      have hm : val x * (Real.log 10 / Real.log 2) ≤ val x * 1 := mul_le_mul_of_nonpos_left hr hn.le
      rw [roundAt_lo10 (by linarith only [hm, hB])]; norm_num

theorem exp10m1Ends_ok : EndsOk exp10m1Lin wInf64 wMOne64 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A correctly rounded `exp10m1` stays one** with the block in front of its slow path. -/
theorem exp10m1Lin_sound {f : Fn1D} (name : String) (h : Exp10m1Spec64CR f.run) :
    Exp10m1Spec64CR (quickEndsFn exp10m1Lin wInf64 wMOne64 name f).run := by
  have key := quickEnds_run exp10m1Ends_ok name f
  have nt : ∀ x, ¬ Fin64 x ∨ val x = 0 → (quickEndsFn exp10m1Lin wInf64 wMOne64 name f).run x = f.run x := by
    intro x hx
    refine (key x).resolve_right fun c => ?_
    have r := exp10m1Lin_at c.1
    exact hx.elim (absurd r.1) (absurd · r.2.1)
  obtain ⟨hm, hhi, hnan, hinf, hninf, h0⟩ := h
  refine ⟨fun x hx hl => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_, fun x hx hv => ?_⟩
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact hm x hx hl
    · rw [e]; exact (exp10m1Lin_at c).2.2.1 hl
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact hhi x hx hv
    · rw [e]; exact (exp10m1Lin_at c).2.2.2 hv
  · rw [nt x (.inl (F64.nan_not_fin hx))]; exact hnan x hx
  · rw [nt inf64 (.inl (by decide))]; exact hinf
  · rw [nt F64.ninf64 (.inl (by decide))]; exact hninf
  · rw [nt x (.inr hv)]; exact h0 x hx hv

end Mathri.Exp10m1
