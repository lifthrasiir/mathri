/-
What the families need around the ends of `Mathri.Expm1.F64.M1Wide`: the condition of `m1WIn_spec` and
`m1WP_faithful` from a lower bound on `|Y|` (`m1W_small`, `m1W_sub`), `t` against `b^x` (`m1W_ge`), the inputs
of a fast path with two upper limits (`m1Shell2`), and `-1` for a low `x` (`m1Neg_spec`, `m1Neg_faithful`).
-/
module

public import Mathri.Expm1.F64.M1End
public import Mathri.Expm1.F64.M1WideEnd
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.NbrS
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The condition on `|Y|` -/

/-- `a·t ≤ b·|Y|` wherever `|Y| ≥ c`, from the numbers at `c`. -/
theorem m1W_small {t q : Binary64} {Y ε a b c : ℝ} (h : M1W t q Y ε) (hε : ε ≤ 1 / 2 ^ 50)
    (hc : c ≤ |Y|) (hc0 : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * (1001 / 1000) * (1 + c) ≤ b * c) : a * val t ≤ b * |Y| := by
  have ht0 := (ε_nn h).1
  obtain ⟨-, -, -, -, hq, hV⟩ := h
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have ht : val t ≤ 1001 / 1000 * (Y + 1) := by
    have h1 := (abs_le.1 hm).1
    have h2 := (abs_le.1 hV).2
    norm_num at h1 h2 hε' ⊢; linarith only [h1, h2, hε', ht0]
  have h1 := mul_le_mul_of_nonneg_left ht ha
  refine h1.trans ?_
  rcases le_abs.1 hc with h2 | h2
  · rw [abs_of_nonneg (hc0.le.trans h2)]
    have hk : 0 ≤ b - a * (1001 / 1000) := by
      by_contra hk
      have := mul_neg_of_neg_of_pos (not_le.1 hk) hc0
      linarith only [this, hab, ha]
    have := mul_le_mul_of_nonneg_left h2 hk
    linarith only [this, hab]
  · have h3 : a * (1001 / 1000 * (Y + 1)) ≤ a * (1001 / 1000) := by
      have := mul_nonneg ha (by linarith only [h2, hc0] : 0 ≤ -Y)
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left hc hb
    have h5 := mul_nonneg ha hc0.le
    linarith only [h3, h4, hab, h5]

/-- `|t - 1|` against `|Y|`. -/
theorem m1W_sub {t q : Binary64} {Y ε : ℝ} (h : M1W t q Y ε) (hε : ε ≤ 1 / 2 ^ 50) :
    |Y| - 7 / 10 ^ 4 * val t ≤ |val t - 1| := by
  have ht0 := (ε_nn h).1
  obtain ⟨-, -, -, -, hq, hV⟩ := h
  have hm : |val t * val q| ≤ 679 / 10 ^ 6 * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have h1 : |Y| ≤ |val t - 1| + |val t * val q| + |val t * val q + val t - (Y + 1)| := by
    have a1 := abs_add_le ((val t - 1) + val t * val q) (-(val t * val q + val t - (Y + 1)))
    have a2 := abs_add_le (val t - 1) (val t * val q)
    rw [abs_neg, show (val t - 1) + val t * val q + -(val t * val q + val t - (Y + 1)) = Y by ring]
      at a1
    linarith only [a1, a2]
  linarith only [h1, hm, hε', hV, ht0]

/-- `t` against `b^x = Y + 1`. -/
theorem m1W_ge {t q : Binary64} {Y ε : ℝ} (h : M1W t q Y ε) (hε : ε ≤ 1 / 2 ^ 50) :
    Y + 1 ≤ 1001 / 1000 * val t := by
  have ht0 := (ε_nn h).1
  obtain ⟨-, -, -, -, hq, hV⟩ := h
  have hm := mul_le_mul_of_nonneg_left (abs_le.1 hq).2 ht0.le
  have hε' := mul_le_mul_of_nonneg_right hε ht0.le
  have := (abs_le.1 hV).1
  norm_num at hm hε' ⊢; linarith only [this, hm, hε', ht0]

/-- The shell with two upper limits: `fast` on `Lo ≤ |x| < Hi` where a negative `x` is above `-Hn`,
or `slow`. -/
theorem m1Shell2 {α : Type} {lo hi hn : BitVec 64} {Lo Hi Hn : ℝ} (R : M1Rng lo hi Lo Hi)
    (R' : M1Rng lo hn Lo Hn) (hH : Hn ≤ Hi) (fast slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ Lo ≤ |val x| ∧ |val x| < Hi ∧ -Hn < val x ∧ m1Shell2F lo hi hn fast slow x = fast x ∨
      m1Shell2F lo hi hn fast slow x = slow x := by
  by_cases c : (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat
  · have e : m1Shell2F lo hi hn fast slow x = quickShellF lo hn fast slow x := by
      unfold m1Shell2F quickShellF; rw [ite_eq_left c]
    rw [e]
    exact (m1Shell R' fast slow x).imp (fun ⟨a, b, d, f⟩ => ⟨a, b, d.trans_le hH, (abs_lt.1 d).1, f⟩) id
  · have e : m1Shell2F lo hi hn fast slow x = quickShellF lo hi fast slow x := by
      unfold m1Shell2F quickShellF; rw [ite_eq_right c]
    rw [e]
    refine (m1Shell R fast slow x).imp (fun ⟨a, b, d, f⟩ => ⟨a, b, d, ?_, f⟩) id
    have hw := toNatBits_lt64 x
    rw [show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]] at c
    have h0 := (val_word_sign x a).1 (by
      have : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
      omega)
    have h1 : 0 < Hn := by
      obtain ⟨h1, h2, h3, -, hh⟩ := R'
      rw [← hh]
      unfold wordAbs; positivity
    linarith only [h0, h1]

theorem m1Shell2_out {α : Type} {lo hi hn : BitVec 64} {Lo Hi Hn : ℝ} (R : M1Rng lo hi Lo Hi)
    (R' : M1Rng lo hn Lo Hn) (hH : Hn ≤ Hi) (fast slow : Binary64 → α) {x : Binary64}
    (hx : Fin64 x → |val x| < Lo ∨ Hi ≤ |val x|) : m1Shell2F lo hi hn fast slow x = slow x :=
  (m1Shell2 R R' hH fast slow x).resolve_left fun h =>
    (hx h.1).elim (fun a => absurd h.2.1 (not_le.2 a)) (fun a => absurd h.2.2.1 (not_lt.2 a))

/-- `-1 + 2^-60` rounds to `-1`. -/
theorem m1Neg_one : d64 wM1 + d64 wM60 = d64 wM1 := by decide +kernel

/-- A binary64 that is not finite and not NaN is an infinity. -/
private theorem nonfin_cases {x : Binary64} (hf : ¬ Fin64 x) (hn : ExecFloat.Binary.isNaN x = false) :
    x = inf64 ∨ x = ninf64 := by
  have hw := toNatBits_lt64 x
  have h1 := mt (fin_iff_word64 x).2 hf
  have h2 := word_not_nan hn
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
      ExecFloat.Binary.toNatBits x = 0xfff0000000000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl

/-- `m1NegFn`, for the word `wn` of `-Hn`: `-1` on `x < -Hn` and at `-∞`, or `slow`. -/
theorem m1Neg_spec {wn : ℕ} {h : ℚ} (hD : decodes wn (-h) = true) (hI : ¬ inf64 < d64 wn) (slow : Fn1D) (x : Binary64) :
    (Fin64 x ∧ val x < -h ∨ x = ninf64) ∧ (m1NegFn wn slow).run x = d64 wM1 ∨
      (m1NegFn wn slow).run x = slow.run x := by
  obtain ⟨fw, vw⟩ := of_decodes hD
  have vw : val (d64 wn) = -h := by have : val (d64 wn) = ((-h : ℚ) : ℝ) := vw; rw [this]; push_cast; rfl
  rw [m1NegFn_run, m1Neg_one]
  split_ifs with hc
  · refine .inl ⟨?_, rfl⟩
    by_cases hf : Fin64 x
    · exact .inl ⟨hf, by rw [← vw]; exact (lt_iff hf fw).1 hc⟩
    · right
      have hn : ExecFloat.Binary.isNaN x = false := by
        by_contra h
        exact ExecFloat.Binary.not_lt_of_isNaN (.inl (by simpa using h)) hc
      rcases nonfin_cases (hf) hn with h | h
      · rw [h] at hc; exact absurd hc hI
      · exact h
  · exact .inr rfl

/-- `-1` is faithful for `Y = b^x - 1` with `0 < b^x ≤ 9/10·2^-53`. -/
theorem m1Neg_faithful {Y : ℝ} (h0 : 0 < Y + 1) (h : Y + 1 ≤ 9 / 10 / 2 ^ 53) :
    Fin64 (d64 wM1) ∧ |val (d64 wM1) - Y| ≤ ulp Y := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel); exact_mod_cast this
  refine ⟨f1, ?_⟩
  have hu := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hY : |Y| = -Y := abs_of_nonpos (by norm_num at h; linarith only [h])
  rw [hY] at hu
  rw [v1, show -1 - Y = -(Y + 1) by ring, abs_neg, abs_of_pos h0]
  norm_num at h hu ⊢; linarith only [h, hu]

end Mathri.Expm1
