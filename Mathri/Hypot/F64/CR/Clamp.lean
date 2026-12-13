/-
The outer cases of the correctly rounded binary64 `hypot`: the overflow threshold (`roundAt_ovf`,
`rn_le_max`), values and exponent fields from words (`word_val`, `field_of_val`), exact scaling by
a power of two (`scale_exact`) and the clamp `RN(√(X² + Y²)) = X` for `Y < 2^-26·2^E ≤ X/2^26`
(`clamp_rn`).
-/
module

public import Mathri.Hypot.Spec
public import Mathri.F64.Next
public import Mathri.F64.Ovf
public import Mathri.F64.Scale
public import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The overflow threshold as a real. -/
theorem ovf64_eq : ovf64 = 9007199254740991 * 2 ^ (971 : ℤ) + 2 ^ (970 : ℤ) := by
  rw [ovf64_def, zpow_ofNat, zpow_ofNat,
    show (2 : ℝ) ^ 1024 = 2 ^ 54 * 2 ^ 970 by rw [← pow_add],
    show (2 : ℝ) ^ 971 = 2 * 2 ^ 970 by rw [← pow_succ']]
  generalize (2 : ℝ) ^ 970 = t
  norm_num; ring

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 8000 in
/-- **From the overflow threshold up, rounding passes the largest finite value** (`RN` ties to
the even `2^1024`). -/
private theorem roundAt_ovf {v : ℝ} (h : ovf64 ≤ v) :
    (Model.posMaxFinite fmt).toReal < Model.roundAt fmt v := by
  obtain ⟨fa, va⟩ := of_decodes (w := 0x7fefffffffffffff)
    (q := 9007199254740991 * 2 ^ 971) (by decide +kernel)
  obtain ⟨fb, vb⟩ := of_decodes (w := 0x7c90000000000000) (q := 2 ^ 970) (by decide +kernel)
  have hinf : ¬ Fin64 ((ExecFloat.Binary.ofNatBits 0x7fefffffffffffff : Binary64) +
      ExecFloat.Binary.ofNatBits 0x7c90000000000000) := by decide +kernel
  obtain ⟨d, hd, hdv⟩ := add_dyadic fa fb
  by_contra hc
  push Not at hc
  have hle : |Model.roundAt fmt d.toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    have hv : d.toReal = ovf64 := by
      rw [hdv, va, vb, ovf64_eq, zpow_ofNat, zpow_ofNat]; push_cast; ring
    have hm := Model.roundAt_mono fmt (hv ▸ h)
    rw [abs_of_nonneg (roundAt_nonneg (by
      rw [hv, ovf64_def, sub_nonneg]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))]
    exact hm.trans hc
  exact hinf (by unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]
                 exact ((Model.roundDyadic_spec fmt d).1 hle).1)

/-- Below the overflow threshold, rounding gives at most the largest finite value. -/
theorem rn_le_max {v : ℝ} (h : v < ovf64) :
    Model.roundAt fmt v ≤ (Model.posMaxFinite fmt).toReal := by
  refine rn_le_of_lt (E := 1023) onGrid_posMax ?_ ?_
  · rw [posMax_eq]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (52 : ℤ) * 2 ^ (971 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
  · rw [posMax_eq, show (1023 : ℤ) - 53 = 970 by norm_num, ← ovf64_eq]; exact h

/-- What a result of `hypot` must be: `RN(h)` below the threshold, `+∞` from it up. -/
def Good (r : Binary64) (h : ℝ) : Prop :=
  (Fin64 r ∧ val r = Model.roundAt fmt h ∧ h < ovf64) ∨ (r = inf64 ∧ ovf64 ≤ h)

set_option maxRecDepth 8000 in
/-- A finite `RN(h)` is below the threshold. -/
theorem good_fin {r : Binary64} {h : ℝ} (fr : Fin64 r) (vr : val r = Model.roundAt fmt h) :
    Good r h := by
  refine .inl ⟨fr, vr, lt_of_not_ge fun hc => ?_⟩
  have := roundAt_ovf hc
  rw [← vr] at this
  exact absurd ((le_abs_self _).trans (abs_val_le_max fr)) (not_le.2 this)

set_option maxRecDepth 8000 in
/-- **A nonnegative finite word**: its value lies below `2^(f - 1022)`, `f` the exponent field,
and from `2^(f - 1023)` when it is normal. -/
theorem word_val (b : Binary64) (hw : ExecFloat.Binary.toNatBits b < 0x7ff0000000000000) :
    Fin64 b ∧ 0 ≤ val b ∧
      val b < 2 ^ (((ExecFloat.Binary.toNatBits b / 2 ^ 52 : ℕ) : ℤ) - 1022) ∧
      (2 ^ 52 ≤ ExecFloat.Binary.toNatBits b →
        (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits b / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ val b) := by
  have fb : Fin64 b := (fin_iff_word64 b).2 (by omega)
  refine ⟨fb, ?_⟩
  by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b
  · have hv := val_word fb (by rw [Nat.mod_eq_of_lt (by omega)]; exact hn)
    rw [ite_eq_left (by omega : ExecFloat.Binary.toNatBits b < 2 ^ 63), one_mul,
      Nat.mod_eq_of_lt (by omega)] at hv
    have hb := wordAbs_bounds (ExecFloat.Binary.toNatBits b)
    rw [hv]
    exact ⟨(wordAbs_pos _).le, hb.2, fun _ => hb.1⟩
  · have e := ExecFloat.Binary.ofNatBits_toNatBits b
    obtain ⟨-, v⟩ := val_sub_word (n := ExecFloat.Binary.toNatBits b) (by omega)
    rw [e] at v
    rw [v, show ExecFloat.Binary.toNatBits b / 2 ^ 52 = 0 by omega]
    have hp := two_zpow_pos (-1074 : ℤ)
    refine ⟨by positivity, ?_, fun h => absurd h hn⟩
    have : (ExecFloat.Binary.toNatBits b : ℝ) < 2 ^ 52 := by exact_mod_cast not_le.1 hn
    calc (ExecFloat.Binary.toNatBits b : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
          mul_lt_mul_of_pos_right this hp
      _ = 2 ^ (((0 : ℕ) : ℤ) - 1022) := by
          rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num

set_option maxRecDepth 8000 in
/-- The exponent field of a positive normal value, read from the value. -/
theorem field_of_val {b : Binary64} (fb : Fin64 b) (hb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b) {f : ℤ}
    (h1 : (2 : ℝ) ^ (f - 1023) ≤ val b) (h2 : val b < 2 ^ (f - 1022)) :
    ExecFloat.Binary.toNatBits b < 2 ^ 63 ∧
      ((ExecFloat.Binary.toNatBits b / 2 ^ 52 : ℕ) : ℤ) = f := by
  obtain ⟨w63, w52, wv⟩ := pos_word fb hb
  refine ⟨w63, ?_⟩
  have hb' := wordAbs_bounds (ExecFloat.Binary.toNatBits b)
  rw [← wv] at hb'
  have a := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt hb'.2)
  have c := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hb'.1.trans_lt h2)
  omega

set_option maxRecDepth 8000 in
/-- **Exact scaling** of a positive normal value by `c = 2^k`, to a normal value. -/
theorem scale_exact {a c : Binary64} {k : ℤ} (fa : Fin64 a) (fc : Fin64 c) (vc : val c = 2 ^ k)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a * 2 ^ k)
    (h3 : val a * 2 ^ k ≤ 2 ^ (1023 : ℤ)) : Fin64 (a * c) ∧ val (a * c) = val a * 2 ^ k := by
  have hp : (0 : ℝ) < 2 ^ (-1022 : ℤ) := two_zpow_pos _
  have hmax : (2 : ℝ) ^ (1023 : ℤ) ≤ (Model.posMaxFinite fmt).toReal := by
    rw [posMax_eq, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (52 : ℤ) * 2 ^ (971 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
  have f := mul_fin_max fa fc (by
    rw [vc, abs_of_nonneg (by linarith only [h2, hp])]; exact h3.trans hmax)
  refine ⟨f, ?_⟩
  rw [mul_val f, vc, roundAt_mul_two_zpow k (by rwa [abs_of_nonneg (by linarith only [h1, hp])])
    (by rwa [abs_of_nonneg (by linarith only [h2, hp])]), roundAt_of_onGrid (onGrid_val fa)]

/-- **The clamp**: below `2^(E-26)`, `Y` changes `√(X² + Y²)` by less than half an ulp of
`X ≥ 2^E`. -/
theorem clamp_rn {X Y : ℝ} {E : ℤ} (gX : OnGrid X) (h1 : (2 : ℝ) ^ E ≤ X) (hY0 : 0 ≤ Y)
    (hY : Y < 2 ^ (E - 26)) :
    Real.sqrt (X ^ 2 + Y ^ 2) < X + 2 ^ (E - 53) ∧
      Model.roundAt fmt (Real.sqrt (X ^ 2 + Y ^ 2)) = X := by
  have hq := two_zpow_pos (E - 53)
  have e1 : (2 : ℝ) ^ E = 2 ^ 53 * 2 ^ (E - 53) := by
    rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf
  have e2 : (2 : ℝ) ^ (E - 26) = 2 ^ 27 * 2 ^ (E - 53) := by
    rw [show (2 : ℝ) ^ 27 = 2 ^ (27 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; ring_nf
  have hlt : Real.sqrt (X ^ 2 + Y ^ 2) < X + 2 ^ (E - 53) := by
    rw [e1] at h1
    rw [e2] at hY
    generalize (2 : ℝ) ^ (E - 53) = q at hq h1 hY ⊢
    have hX0 : 0 < X := lt_of_lt_of_le (by positivity) h1
    rw [Real.sqrt_lt' (by linarith only [hX0, hq])]
    have a1 : Y * Y < 2 ^ 27 * q * (2 ^ 27 * q) := mul_self_lt_mul_self hY0 hY
    have a2 : 2 ^ 53 * q * q ≤ X * q := mul_le_mul_of_nonneg_right h1 hq.le
    nlinarith only [a1, a2, hq]
  refine ⟨hlt, le_antisymm (rn_le_of_lt (E := E) gX h1 hlt) ?_⟩
  have := Model.roundAt_mono fmt (Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg Y]) :
    X ≤ Real.sqrt (X ^ 2 + Y ^ 2))
  rwa [roundAt_of_onGrid gX] at this

/-- **Scaling up is exact** while the result stays finite. -/
theorem scale_up {b c : Binary64} {k : ℤ} (fb : Fin64 b) (hb : 0 ≤ val b) (fc : Fin64 c)
    (vc : val c = 2 ^ k) (hk : 0 ≤ k) (h3 : val b * 2 ^ k ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (b * c) ∧ val (b * c) = val b * 2 ^ k := by
  have hmax : (2 : ℝ) ^ (1023 : ℤ) ≤ (Model.posMaxFinite fmt).toReal := by
    rw [posMax_eq, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (52 : ℤ) * 2 ^ (971 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
  have f := mul_fin_max fb fc (by
    rw [vc, abs_of_nonneg (mul_nonneg hb (two_zpow_pos k).le)]; exact h3.trans hmax)
  refine ⟨f, ?_⟩
  obtain ⟨n, e, hx, hn, he⟩ := onGrid_val fb
  rw [mul_val f, vc]
  refine roundAt_of_onGrid ⟨n, e + k, ?_, hn, by omega⟩
  rw [hx, zpow_add₀ (by norm_num)]; ring

set_option maxRecDepth 8000 in
/-- A positive finite value has a word below that of `+∞`. -/
theorem pos_bits {b : Binary64} (fb : Fin64 b) (hb : 0 < val b) :
    ExecFloat.Binary.toNatBits b < 0x7ff0000000000000 := by
  have hs := (val_word_sign b fb).2.1
  have hw := (fin_iff_word64 b).1 fb
  have h63 : ExecFloat.Binary.toNatBits b < 2 ^ 63 := by
    by_contra hc; exact absurd (hs (not_lt.1 hc)) (not_le.2 hb)
  omega

set_option maxRecDepth 8000 in
/-- A nonzero nonnegative finite word is at least `2^-1074`. -/
theorem val_ge_tiny (b : Binary64) (hw : ExecFloat.Binary.toNatBits b < 0x7ff0000000000000)
    (h1 : 1 ≤ ExecFloat.Binary.toNatBits b) : (2 : ℝ) ^ (-1074 : ℤ) ≤ val b := by
  obtain ⟨-, -, -, hn⟩ := word_val b hw
  by_cases h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) (hn h52)
    have : 1 ≤ ExecFloat.Binary.toNatBits b / 2 ^ 52 := by omega
    omega
  · have e := ExecFloat.Binary.ofNatBits_toNatBits b
    obtain ⟨-, v⟩ := val_sub_word (n := ExecFloat.Binary.toNatBits b) (by omega)
    rw [e] at v
    rw [v]
    have : (1 : ℝ) ≤ ExecFloat.Binary.toNatBits b := by exact_mod_cast h1
    nlinarith only [this, two_zpow_pos (-1074 : ℤ)]

set_option maxRecDepth 8000 in
/-- **Word order is value order** on nonnegative finite words. -/
theorem val_mono {a b : Binary64} (hb : ExecFloat.Binary.toNatBits b < 0x7ff0000000000000)
    (hab : ExecFloat.Binary.toNatBits a ≤ ExecFloat.Binary.toNatBits b) : val a ≤ val b := by
  obtain ⟨-, a0, a1, -⟩ := word_val a (by omega)
  obtain ⟨-, b0, -, b2⟩ := word_val b hb
  rcases eq_or_lt_of_le hab with he | hlt
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits a, he, ExecFloat.Binary.ofNatBits_toNatBits]
  by_cases hb52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b
  · by_cases ha52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a
    · have fa : Fin64 a := (fin_iff_word64 a).2 (by omega)
      have fb : Fin64 b := (fin_iff_word64 b).2 (by omega)
      have va := val_word fa (by rw [Nat.mod_eq_of_lt (by omega)]; exact ha52)
      have vb := val_word fb (by rw [Nat.mod_eq_of_lt (by omega)]; exact hb52)
      rw [ite_eq_left (by omega : ExecFloat.Binary.toNatBits a < 2 ^ 63), one_mul,
        Nat.mod_eq_of_lt (by omega)] at va
      rw [ite_eq_left (by omega : ExecFloat.Binary.toNatBits b < 2 ^ 63), one_mul,
        Nat.mod_eq_of_lt (by omega)] at vb
      rw [va, vb]; exact (wordAbs_lt ha52 hlt).le
    · refine (a1.trans_le ?_).le.trans (b2 hb52)
      rw [show ExecFloat.Binary.toNatBits a / 2 ^ 52 = 0 by omega]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · obtain ⟨-, va⟩ := val_sub_word (n := ExecFloat.Binary.toNatBits a) (by omega)
    obtain ⟨-, vb⟩ := val_sub_word (n := ExecFloat.Binary.toNatBits b) (by omega)
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at va vb
    rw [va, vb]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (two_zpow_pos _).le

end Mathri.Hypot.F64
