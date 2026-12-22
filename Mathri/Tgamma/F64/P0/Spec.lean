/-
The binary64 `tgamma_p0` keeps its promise: `tgW` is within an ulp of `Γ(x)` (or `±∞` past the
largest finite value) on every input without a pole, and follows ISO C Annex F on the others
(`tgW_spec`). In round-to-nearest, no axiom.
-/
module

public import Mathri.Tgamma.F64.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Tgamma.Promise
public import Mathri.Log2.F64.Spec
public import Mathri.Exp2.F64.Spec
import Mathri.Tgamma.F64.Tiny
import Mathri.Tgamma.F64.Big
import Mathri.Tgamma.F64.Mid
import Mathri.Pow.F64.Word
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Big
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Abs
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Pow
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Exp2 (E64Words E64Inst)

private theorem add_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (x + x) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

/-- A negative non-integer passes the integer test. -/
private theorem notInt {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0)
    (hni : ∀ j : ℤ, val x ≠ j) : yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = true := by
  rw [yNotIntD_eq]
  have := isInt_valD_iff fx h0 _ (ax_toNatD x)
  cases h : yIntD (word64 x &&& 0x7fffffffffffffff#64)
  · rfl
  · obtain ⟨j, hj⟩ := this.1 h
    exact absurd hj (hni j)

/-- A negative integer fails it. -/
private theorem isInt {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) {j : ℤ} (hj : val x = j) :
    yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = false := by
  rw [yNotIntD_eq, (isInt_valD_iff fx h0 _ (ax_toNatD x)).2 ⟨j, hj⟩]
  rfl

private theorem w85_spec : Fin64 (f64w w85) ∧ val (f64w w85) = ((17 / 2 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem w172_spec : Fin64 (f64w w172) ∧ val (f64w w172) = ((172 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

/-- `|x| < 8.5` from the test on the word of `|x|`. -/
private theorem lt85 {x : Binary64} (fx : Fin64 x) :
    decide (ofW64 (word64 x &&& 0x7fffffffffffffff#64) < f64w w85) = true ↔ |val x| < 17 / 2 := by
  obtain ⟨f8, v8⟩ := w85_spec
  rw [ofW64_ax, lt_dec (abs_fin fx) f8, val_abs fx, v8]
  push_cast; rfl

/-- The sign bit: `x ≥ 0` below `2^63`, `x ≤ 0` from it up. -/
private theorem sgn_word {x : Binary64} (fx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|) :
    ((word64 x).toNat < (0x8000000000000000#64).toNat ↔ 0 < val x) := by
  have hl := toNatBits_lt64 x
  have e : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    simp only [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  rw [e, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  have hT : 967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 := by
    by_contra hc
    have := abs_lt_of_word fx (T := 967) (by norm_num) (by omega)
    have e2 : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
    rw [e2] at this
    linarith only [this, h1]
  obtain ⟨-, s1, s2⟩ := le_abs_of_word fx (T := 967) (by norm_num) hT
  have h0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith only [h1, (by positivity : (0 : ℝ) < 1 / 2 ^ 56)]
  constructor
  · intro h; exact lt_of_le_of_ne (s1 h) (Ne.symm h0)
  · intro h; by_contra hc; have := s2 (by omega); linarith only [this, h]

/-- **The finite inputs**, for a middle path `mid` within `2^N` ulp of `Γ(x)` on `2^-56 ≤ |x| < 8.5`
(the other paths are within an ulp). -/
theorem tgWm_fin (mid : Binary64 → Binary64) (N : ℤ) (hN : 0 ≤ N)
    (hmid : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 56 ≤ |val x| → |val x| < 17 / 2 →
      (∀ j : ℤ, j ≤ 0 → val x ≠ j) →
      Fin64 (mid x) ∧ |val (mid x) - _root_.Real.Gamma (val x)| ≤ 2 ^ N * ulp (_root_.Real.Gamma (val x)))
    (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {x : Binary64} (fx : Fin64 x)
    (hr : Reg (val x)) : Close64 (tgWm mid nf L E x) (_root_.Real.Gamma (val x)) N := by
  have h0 : val x ≠ 0 := fun h => hr 0 (by rw [h]; simp)
  have hni : ∀ j : ℤ, j ≤ 0 → val x ≠ j := fun j hj h => hr j.natAbs (by
    have e' : ((j.natAbs : ℕ) : ℝ) = -(j : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hj)]
    rw [h, e', neg_neg])
  have hax := ax_toNatD x
  have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    have := sp64_fin_lt fx; omega
  unfold tgWm
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000
  · rw [ite_eq_left (by rw [decide_eq_true_iff, hax]; exact ht)]
    have hz : ¬ (word64 x &&& 0x7fffffffffffffff#64 = 0#64) := fun h => by
      have := congrArg BitVec.toNat h
      rw [hax] at this
      exact h0 (zero_of_magword this).2
    rw [ite_eq_right (by simpa only [decide_eq_true_iff] using hz)]
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0004000000000001
    · rw [ite_eq_left (by rw [decide_eq_true_iff, hax]; exact hs)]
      exact close64_mono (tgInf_spec h0 hs) hN
    · rw [ite_eq_right (by rw [decide_eq_true_iff, hax]; exact hs)]
      exact close64_mono (tgDiv_spec fx (by omega) ht) hN
  rw [ite_eq_right (by rw [decide_eq_true_iff, hax]; exact ht),
    ite_eq_left (by rw [decide_eq_true_iff, hax]; exact hfin)]
  have h56 : 1 / 2 ^ 56 ≤ |val x| := by
    have := (le_abs_of_word fx (T := 967) (by norm_num) (by omega)).1
    have e2 : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
    rwa [e2] at this
  have hsg := sgn_word fx h56
  by_cases h8 : |val x| < 17 / 2
  · rw [ite_eq_left ((lt85 fx).2 h8)]
    have hm := hmid x fx h56 h8 hni
    have hc : Close64 (mid x) (_root_.Real.Gamma (val x)) N := Or.inl hm
    by_cases hp : 0 < val x
    · rw [ite_eq_left (by rw [decide_eq_true_iff]; exact hsg.2 hp)]; exact hc
    · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact fun h => hp (hsg.1 h)),
        ite_eq_left (notInt fx h0 (fun j h => hni j (by
          by_contra hj; push Not at hj
          have : (0 : ℝ) < j := by exact_mod_cast hj
          exact hp (h ▸ this)) h))]
      exact hc
  · rw [ite_eq_right (fun h => h8 ((lt85 fx).1 h))]
    push Not at h8
    by_cases hp : 0 < val x
    · rw [ite_eq_left (by rw [decide_eq_true_iff]; exact hsg.2 hp)]
      rw [abs_of_pos hp] at h8
      obtain ⟨f1, v1⟩ := w172_spec
      by_cases h172 : val x < 172
      · rw [ite_eq_left ((lt_dec fx f1).2 (by rw [v1]; push_cast; exact h172))]
        exact close64_mono (tgPos_spec nf hL hE fx h8 h172) hN
      · have hn : decide (x < f64w w172) = false := by
          rw [Bool.eq_false_iff]; intro h
          have := (lt_dec fx f1).1 h
          rw [v1] at this; push_cast at this; exact h172 this
        rw [ite_eq_right (by rw [hn]; decide)]
        push Not at h172
        exact close64_mono (close64_inf (gamma_ge_172 h172)) hN
    · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact fun h => hp (hsg.1 h))]
      have hneg : val x ≤ -(17 / 2) := by
        rw [abs_of_nonpos (not_lt.1 hp)] at h8; linarith only [h8]
      have hni' : ∀ j : ℤ, val x ≠ j := fun j h => hni j (by
        by_contra hj; push Not at hj
        have : (0 : ℝ) < j := by exact_mod_cast hj
        linarith only [this, h, hneg]) h
      rw [ite_eq_left (notInt fx h0 hni')]
      exact close64_mono (tgNeg_spec nf hL hE fx hneg hni') hN

private theorem nan_tgNaN : ExecFloat.Binary.isNaN tgNaN = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`tgamma` on the middle path `mid`**: within `2^N` ulp of `Γ(x)`, and the ends of ISO C
Annex F. -/
theorem tgWm_spec (mid : Binary64 → Binary64) (N : ℤ) (hN : 0 ≤ N)
    (hmid : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 56 ≤ |val x| → |val x| < 17 / 2 →
      (∀ j : ℤ, j ≤ 0 → val x ≠ j) →
      Fin64 (mid x) ∧ |val (mid x) - _root_.Real.Gamma (val x)| ≤ 2 ^ N * ulp (_root_.Real.Gamma (val x)))
    (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    TgammaSpec64 (tgWm mid nf L E) N := by
  refine ⟨fun x fx hr => tgWm_fin mid N hN hmid nf hL hE fx hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hw := sp64_nan_word hx
    have hax := ax_toNatD x
    have k1 : (0x3c70000000000000#64).toNat = 0x3c70000000000000 := rfl
    have k2 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
    unfold tgWm
    rw [ite_eq_right (by rw [decide_eq_true_iff, hax, k1]; omega),
      ite_eq_right (by rw [decide_eq_true_iff, hax, k2]; omega)]
    have hne : ¬ (word64 x = 0xfff0000000000000#64) := fun h => by
      have e : (0xfff0000000000000#64 &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 := by
        decide
      rw [← h, hax] at e
      omega
    rw [ite_eq_right (by simpa only [decide_eq_true_iff] using hne)]
    exact add_nan hx
  · unfold tgWm
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    decide +kernel
  · unfold tgWm
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    decide +kernel
  · unfold tgWm
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
      ite_eq_right (by decide +kernel)]
    decide +kernel
  · unfold tgWm
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel)]
    exact nan_tgNaN
  · intro x fx n hn hv
    have h1 : (1 : ℝ) ≤ |val x| := by
      rw [hv, abs_neg, Nat.abs_cast]; exact_mod_cast hn
    have h0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith only [h1]
    have hax := ax_toNatD x
    have ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000 := fun h => by
      have := abs_lt_of_word fx (T := 967) (by norm_num) (by omega)
      have e2 : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
      rw [e2] at this
      linarith only [this, h1]
    have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      have := sp64_fin_lt fx; omega
    have hneg : ¬ ((word64 x).toNat < (0x8000000000000000#64).toNat) := fun h => by
      have := (sgn_word fx (le_trans (by norm_num) h1)).1 h
      rw [hv] at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hi := isInt fx h0 (j := -n) (by rw [hv]; push_cast; ring)
    unfold tgWm
    rw [ite_eq_right (by rw [decide_eq_true_iff, hax]; exact ht),
      ite_eq_left (by rw [decide_eq_true_iff, hax]; exact hfin)]
    have hn' : ¬ (decide ((word64 x).toNat < (0x8000000000000000#64).toNat) = true) := by
      rw [decide_eq_true_iff]; exact hneg
    have hi' : ¬ (yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = true) := by rw [hi]; decide
    by_cases h8 : decide (ofW64 (word64 x &&& 0x7fffffffffffffff#64) < f64w w85) = true
    · rw [ite_eq_left h8, ite_eq_right hn', ite_eq_right hi']; exact nan_tgNaN
    · rw [ite_eq_right h8, ite_eq_right hn', ite_eq_right hi']; exact nan_tgNaN

/-- **`tgamma_p0`**: within an ulp of `Γ(x)`, and the ends of ISO C Annex F. -/
theorem tgW_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    TgammaSpec64 (tgW nf L E) 0 :=
  tgWm_spec (tgMid nf) 0 le_rfl (fun x fx h0 h8 hni => by
    have hm := tgMid_spec nf fx h0 h8 hni
    exact ⟨hm.1, by rw [zpow_zero, one_mul]; exact hm.2⟩) nf hL hE

end Mathri.Tgamma
