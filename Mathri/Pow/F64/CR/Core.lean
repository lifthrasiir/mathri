/-
The core of the correctly rounded binary64 `pow` on `|y| < 2^64`, with no axiom: unless it fails, its
word rounds `x^y` to nearest (`pcCoreW_cr`), for an accurate path `acW`, `acF` that rounds correctly
where it does not fail (`PcAcOK`) on `953 ≤ be(y) ≤ 1086` and `|y·log2 x| ≤ 1100`.

* `be(y) < 953`: `1` (`pc_one`);
* `th ≥ 1025`: `+∞`, `th ≤ -1076`: `+0` (`pc_inf`, `pc_zero`);
* `-1021 < th < 1023` and Ziv's bounds agree: the fast word (`pcFast_spec`);
* otherwise the accurate path.
-/
import Mathri.Pow.F64.CR.Fn
import Mathri.Pow.F64.CR.Fast
import Mathri.Pow.F64.CR.Edge

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
theorem pcConst_spec : (Fin64 (d64 w1025) ∧ val (d64 w1025) = 1025) ∧
    (Fin64 (d64 wM1076) ∧ val (d64 wM1076) = -1076) ∧
    (Fin64 (d64 wM1021) ∧ val (d64 wM1021) = -1021) ∧
    (Fin64 (d64 w1023) ∧ val (d64 w1023) = 1023) := by
  have h1 := of_decodes (w := w1025) (q := 1025) (by decide +kernel)
  have h2 := of_decodes (w := wM1076) (q := -1076) (by decide +kernel)
  have h3 := of_decodes (w := wM1021) (q := -1021) (by decide +kernel)
  have h4 := of_decodes (w := w1023) (q := 1023) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, ⟨h2.1, by rw [h2.2]; norm_num⟩,
    ⟨h3.1, by rw [h3.2]; norm_num⟩, ⟨h4.1, by rw [h4.2]; norm_num⟩⟩

/-- A word below `2^64` in magnitude has `be ≤ 1086`. -/
theorem be_le_1086 {n : ℕ} (h : n % 2 ^ 63 < 0x43f0000000000000) : n / 2 ^ 52 % 2048 ≤ 1086 := by
  have e : n % 2 ^ 63 = n % 2 ^ 52 + 2 ^ 52 * (n / 2 ^ 52 % 2048) := by
    rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2048 by norm_num, Nat.mod_mul]
  omega

set_option maxRecDepth 100000 in
theorem pcTiny_iff (y : Binary64) :
    pcTiny y = true ↔ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 953 := by
  unfold pcTiny
  rw [decide_eq_true_iff, BitVec.toNat_and, BitVec.toNat_ushiftRight, ux_toNatD,
    show (2047#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rfl

/-- What the core needs of the accurate path: where it does not fail, on `953 ≤ be(y) ≤ 1086` and
`|y·log2 x| ≤ 1100`, its word rounds `x^y` to nearest. -/
def PcAcOK (acW : BitVec 64 → Binary64 → BitVec 64) (acF : BitVec 64 → Binary64 → Bool) : Prop :=
  ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
    953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
    ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
    |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100 → acF ax y = false →
    RN64 (ofW64 (acW ax y)) (val (ofW64 ax) ^ val y)

set_option maxRecDepth 100000 in
/-- **The core rounds to nearest** on `|y| < 2^64`, unless it fails. -/
theorem pcCoreW_cr {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acW : BitVec 64 → Binary64 → BitVec 64} {acF : BitVec 64 → Binary64 → Bool}
    (hAc : PcAcOK acW acF) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hyw : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x43f0000000000000)
    (hf : pcCoreFails L E acF ax y = false) :
    RN64 (ofW64 (pcCoreW L E acW ax y)) (val (ofW64 ax) ^ val y) := by
  unfold pcCoreW
  unfold pcCoreFails at hf
  by_cases ht : pcTiny y = true
  · rw [ite_eq_left ht]
    exact pc_one hx hpos fy ((pcTiny_iff y).1 ht)
  rw [ite_eq_right ht] at hf ⊢
  have hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 :=
    not_lt.1 fun h => ht ((pcTiny_iff y).2 h)
  have hbe2 := be_le_1086 hyw
  have hy : |val y| ≤ 2 ^ 64 := by
    have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hyw
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [h2] at h1; exact h1.le
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, ⟨fc, vc⟩, ⟨fd, vd⟩⟩ := pcConst_spec
  have hacc : -1076 < val (pdTh L ax y) → val (pdTh L ax y) < 1025 →
      acF ax y = false →
      RN64 (ofW64 (acW ax y)) (val (ofW64 ax) ^ val y) := by
    intro h1 h2 hF
    refine hAc ax y hx hpos fy hbe1 hbe2 ?_ hF
    have h3 : |val (pdTh L ax y)| ≤ 1076 := abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
    obtain ⟨h4, h5⟩ := abs_le.1 hcr
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, h5]
  unfold pcBodyW
  unfold pcBodyFails at hf
  by_cases c1 : val (pdTh L ax y) < 1025
  · have e1 := (lt_dec fth fa).2 (by rw [va]; exact c1)
    rw [ite_eq_left e1] at hf ⊢
    by_cases c2 : -1076 < val (pdTh L ax y)
    · have e2 := (lt_dec fb fth).2 (by rw [vb]; exact c2)
      rw [ite_eq_left e2] at hf ⊢
      by_cases c3 : -1021 < val (pdTh L ax y)
      · have e3 := (lt_dec fc fth).2 (by rw [vc]; exact c3)
        rw [ite_eq_left e3] at hf ⊢
        by_cases c4 : val (pdTh L ax y) < 1023
        · have e4 := (lt_dec fth fd).2 (by rw [vd]; exact c4)
          rw [ite_eq_left e4] at hf ⊢
          by_cases c5 : decide (word64 (pcLo E (pdTh L ax y) (pdTl L ax y)) =
              word64 (pcHi E (pdTh L ax y) (pdTl L ax y))) = true
          · rw [ite_eq_left c5]
            have hw := of_decide_eq_true c5
            have heq : pcLo E (pdTh L ax y) (pdTl L ax y) = pcHi E (pdTh L ax y) (pdTl L ax y) := by
              rw [← ofW64_word64 (pcLo E _ _), hw, ofW64_word64]
            exact pcFast_spec hL hE hx hpos fy hy c3.le c4.le (by rw [heq])
          · rw [ite_eq_right c5] at hf ⊢
            exact hacc c2 c1 hf
        · have e4 : ¬ decide (pdTh L ax y < d64 w1023) = true :=
            fun h => c4 (by have := (lt_dec fth fd).1 h; rwa [vd] at this)
          rw [ite_eq_right e4] at hf ⊢
          exact hacc c2 c1 hf
      · have e3 : ¬ decide (d64 wM1021 < pdTh L ax y) = true :=
          fun h => c3 (by have := (lt_dec fc fth).1 h; rwa [vc] at this)
        rw [ite_eq_right e3] at hf ⊢
        exact hacc c2 c1 hf
    · have e2 : ¬ decide (d64 wM1076 < pdTh L ax y) = true :=
        fun h => c2 (by have := (lt_dec fb fth).1 h; rwa [vb] at this)
      rw [ite_eq_right e2]
      rw [pd_rpow hpos]
      exact pc_zero hcr (by linarith only [not_lt.1 c2])
  · have e1 : ¬ decide (pdTh L ax y < d64 w1025) = true :=
      fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this)
    rw [ite_eq_right e1]
    rw [pd_rpow hpos]
    exact pc_inf hcr (not_lt.1 c1)

end Mathri.Pow
