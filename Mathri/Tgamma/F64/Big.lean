/-
The binary64 `tgamma` from `|x| = 8.5` on: Stirling's series (`tgPos_spec`), `+∞` from `172`
(`gamma_ge_172`), the reflection down to `-184` and `±0` below (`tgNeg_spec`).
-/
module

public import Mathri.Tgamma.F64.Fn
public import Mathri.Log2.F64.Spec
public import Mathri.Exp2.F64.Spec
import Mathri.Tgamma.F64.StirErr
import Mathri.Tgamma.F64.NegErr
import Mathri.Tgamma.F64.NegLog
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.P0.Spec
import Mathri.Real.GammaBounds
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.Pow
open Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Exp2 (E64Words E64Inst)

/-- `2^1024 ≤ Γ(v)` from `v = 172` on (`Γ(172) = 171!`). -/
theorem gamma_ge_172 {v : ℝ} (h : 172 ≤ v) : 2 ^ (1024 : ℝ) ≤ _root_.Real.Gamma v := by
  have e : _root_.Real.Gamma 172 = (Nat.factorial 171 : ℝ) := by
    rw [show (172 : ℝ) = ((171 : ℕ) : ℝ) + 1 by norm_num, _root_.Real.Gamma_nat_eq_factorial]
  have hf : (2 : ℝ) ^ (1024 : ℝ) ≤ (Nat.factorial 171 : ℝ) := by
    rw [show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast (by decide +kernel : 2 ^ 1024 ≤ Nat.factorial 171)
  rcases h.lt_or_eq with h | h
  · exact (hf.trans e.ge).trans
      (_root_.Real.Gamma_strictMonoOn_Ici (by norm_num) (by simp; linarith only [h]) h).le
  · rw [← h, e]; exact hf

/-- `184! ≤ Γ(v)` from `v = 185` on. -/
private theorem gamma_ge_185 {v : ℝ} (h : 185 ≤ v) : (2 : ℝ) ^ 1123 ≤ _root_.Real.Gamma v := by
  have e : _root_.Real.Gamma 185 = (Nat.factorial 184 : ℝ) := by
    rw [show (185 : ℝ) = ((184 : ℕ) : ℝ) + 1 by norm_num, _root_.Real.Gamma_nat_eq_factorial]
  have hf : (2 : ℝ) ^ 1123 ≤ (Nat.factorial 184 : ℝ) := by
    exact_mod_cast (by decide +kernel : 2 ^ 1123 ≤ Nat.factorial 184)
  rcases h.lt_or_eq with h | h
  · exact (hf.trans e.ge).trans
      (_root_.Real.Gamma_strictMonoOn_Ici (by norm_num) (by simp; linarith only [h]) h).le
  · rw [← h, e]; exact hf

/-- **Stirling's series**: `8.5 ≤ x < 172`. -/
theorem tgPos_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {x : Binary64} (fx : Fin64 x)
    (h1 : 17 / 2 ≤ val x) (h2 : val x < 172) :
    Close64 (ofW64 (tgPosW nf L E x)) (_root_.Real.Gamma (val x)) 0 := by
  obtain ⟨f1, f2, he, -, -, htl⟩ := tgStir_spec nf hL fx h1 (by linarith only [h2])
  have hG : 0 < _root_.Real.Gamma (val x) := _root_.Real.Gamma_pos_of_pos (by linarith only [h1])
  unfold tgPosW
  rw [tgExpW_eq]
  have := tgExp_spec nf hE f1 f2 (htl.trans (by norm_num)) (Or.inr (htl.trans (by norm_num)))
    (X := _root_.Real.logb 2 (_root_.Real.Gamma (val x))) (he.trans (by norm_num))
  rwa [Real.rpow_logb (by norm_num) (by norm_num) hG] at this
/-- Far left: `|Γ(v)| ≤ 2^-1074` for a non-integer grid point `v ≤ -184`. -/
private theorem gamma_far {v : ℝ} (hg : OnGrid v) (hv : v ≤ -184) (hni : ∀ j : ℤ, v ≠ j) :
    |_root_.Real.Gamma v| ≤ 2 ^ (-1074 : ℤ) := by
  obtain ⟨k, hk⟩ := exists_int_of_le hg 7 (by
    rw [abs_of_neg (by linarith only [hv])]; norm_num; linarith only [hv])
  rw [show (7 : ℤ) - 52 = -45 by norm_num] at hk
  have hd : (2 : ℝ) ^ (-45 : ℤ) = 1 / 2 ^ 45 := by norm_num
  rw [hd] at hk
  set m := ⌊v⌋ with hmd
  have hm1 : (m : ℝ) ≤ v := Int.floor_le v
  have hm2 : v < m + 1 := Int.lt_floor_add_one v
  have hmv : (m : ℝ) ≠ v := fun h => hni m h.symm
  -- the distances to `m` and `m + 1` are positive multiples of `2^-45`
  have e1 : v - m = ((k - m * 2 ^ 45 : ℤ) : ℝ) / 2 ^ 45 := by rw [hk]; push_cast; ring
  have e2 : (m + 1) - v = ((m * 2 ^ 45 + 2 ^ 45 - k : ℤ) : ℝ) / 2 ^ 45 := by rw [hk]; push_cast; ring
  have d1 : 1 / 2 ^ 45 ≤ v - m := by
    have h0 : (0 : ℝ) < ((k - m * 2 ^ 45 : ℤ) : ℝ) := by
      have : 0 < v - m := lt_of_le_of_ne (by linarith only [hm1]) (fun h => hmv (by linarith only [h]))
      rw [e1] at this; exact (div_pos_iff_of_pos_right (by norm_num)).1 this
    have : (1 : ℝ) ≤ ((k - m * 2 ^ 45 : ℤ) : ℝ) := by exact_mod_cast (by exact_mod_cast h0 : (0 : ℤ) < _)
    rw [e1]; exact div_le_div_of_nonneg_right this (by norm_num)
  have d2 : 1 / 2 ^ 45 ≤ (m + 1) - v := by
    have h0 : (0 : ℝ) < ((m * 2 ^ 45 + 2 ^ 45 - k : ℤ) : ℝ) := by
      have : 0 < (m + 1) - v := by linarith only [hm2]
      rw [e2] at this; exact (div_pos_iff_of_pos_right (by norm_num)).1 this
    have : (1 : ℝ) ≤ ((m * 2 ^ 45 + 2 ^ 45 - k : ℤ) : ℝ) := by
      exact_mod_cast (by exact_mod_cast h0 : (0 : ℤ) < _)
    rw [e2]; exact div_le_div_of_nonneg_right this (by norm_num)
  have hm0 : m ≤ -1 := by
    have : (m : ℝ) < 0 := by linarith only [hm1, hv]
    have : m < 0 := by exact_mod_cast this
    omega
  have hn : (((-m - 1).toNat : ℕ) : ℝ) = -m - 1 := by
    have : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hb := Mathri.Real.abs_gamma_le_refl (x := v) (d := 1 / 2 ^ 45) (n := (-m - 1).toNat) (by norm_num)
    (by norm_num) (by rw [hn]; linarith only [d1]) (by rw [hn]; linarith only [d2])
  have hG := gamma_ge_185 (v := 1 - v) (by linarith only [hv])
  have hG0 : (0 : ℝ) < 2 * (1 / 2 ^ 45) * _root_.Real.Gamma (1 - v) :=
    mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hG)
  refine hb.trans ?_
  rw [div_le_iff₀ hG0]
  have := _root_.Real.pi_lt_four
  have h3 : (2 : ℝ) ^ (-1074 : ℤ) * (2 * (1 / 2 ^ 45) * 2 ^ 1123) = 2 ^ 5 := by
    rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      show (2 : ℝ) ^ 1123 = 2 ^ 1074 * 2 ^ 49 by rw [← pow_add]]
    field_simp
  have h4 : (2 : ℝ) ^ (-1074 : ℤ) * (2 * (1 / 2 ^ 45) * 2 ^ 1123) ≤
      2 ^ (-1074 : ℤ) * (2 * (1 / 2 ^ 45) * _root_.Real.Gamma (1 - v)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by norm_num)) (by positivity)
  generalize (2 : ℝ) ^ 1123 = P at h3 h4
  linarith only [h3, h4, this]

private theorem wZero64_spec : Fin64 (f64w wZero64) ∧ val (f64w wZero64) = (0 : ℚ) :=
  of_decodes (by decide +kernel)

/-- The last bit of `x + 1.5·2^52` is the parity of `n = round(x)`. -/
private theorem sign_bit {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ 50) {n : ℤ}
    (hn : val (tgR x) = n) :
    decide (word64 (x + f64w wMagic) &&& 1#64 = 1#64) = true ↔ n % 2 = 1 := by
  obtain ⟨M, hM1, f1, v1, -, v2⟩ := tg_rint fx (hx.trans (by norm_num))
  have hM : M = n := by
    have : (M : ℝ) = n := by rw [← v2, ← hn]; rfl
    exact_mod_cast this
  subst hM
  have a1 := abs_le.1 hM1
  have a2 := abs_le.1 hx
  have hlo' : -2251799813685248 < M := by
    have : (-2251799813685248 : ℝ) < M := by linarith only [a1.2, a2.1]
    exact_mod_cast this
  have hhi' : M < 2251799813685248 := by
    have : (M : ℝ) < 2251799813685248 := by linarith only [a1.1, a2.2]
    exact_mod_cast this
  have hb := toNatBits_int _ f1 (M + 6755399441055744) (by rw [v1]; push_cast; ring)
    (by linarith only [hlo']) (by linarith only [hhi'])
  have hw : (word64 (x + f64w wMagic) &&& 1#64 = 1#64) ↔
      ExecFloat.Binary.toNatBits (x + f64w wMagic) % 2 = 1 := by
    have hl := toNatBits_lt64 (x + f64w wMagic)
    rw [BitVec.toNat_eq, BitVec.toNat_and]
    norm_num [word64, Nat.mod_eq_of_lt hl, Nat.and_one_is_mod]
  rw [decide_eq_true_iff, hw]
  generalize ExecFloat.Binary.toNatBits (x + f64w wMagic) = B at hb
  omega

private theorem wordAbs_184 : wordAbs w184 = 184 := by unfold wordAbs w184; norm_num

/-- **The reflection**: `x ≤ -8.5`, not an integer. -/
theorem tgNeg_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {x : Binary64} (fx : Fin64 x)
    (h1 : val x ≤ -(17 / 2)) (hni : ∀ j : ℤ, val x ≠ j) :
    Close64 (ofW64 (tgNegW nf L E x)) (_root_.Real.Gamma (val x)) 0 := by
  have hG0 : _root_.Real.Gamma (val x) ≠ 0 :=
    _root_.Real.Gamma_ne_zero (fun m h => hni (-(m : ℤ)) (by rw [h]; push_cast; ring))
  have hax := ax_toNatD x
  have hc : 2 ^ 52 ≤ w184 := by unfold w184; norm_num
  have hw : (BitVec.ofNat 64 w184).toNat = w184 := by unfold w184; rfl
  unfold tgNegW
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 63 < w184
  · rw [ite_eq_left (by rw [decide_eq_true_iff, hax, hw]; exact hb)]
    have h184 : |val x| < 184 := wordAbs_184 ▸ (word_cmp fx hc).1 hb
    have ha := abs_lt.1 h184
    obtain ⟨n, -, vr, ft, vt, t0, tb, f1, f2, hXl, hXh, hX⟩ :=
      tgX_spec nf hL fx (by linarith only [h1]) (by linarith only [ha.1]) hni
    set m := tgExpW nf E (tgX nf L x).1 (tgX nf L x).2 with hmd
    have hA : 0 < |_root_.Real.Gamma (val x)| := abs_pos.2 hG0
    have hC0 : Close64 (ofW64 m) |_root_.Real.Gamma (val x)| 0 := by
      rw [hmd, tgExpW_eq]
      have := tgExp_spec nf hE f1 f2 hXl (Or.inl (by linarith only [hXh]))
        (X := _root_.Real.logb 2 |_root_.Real.Gamma (val x)|) (hX.trans (by norm_num))
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hA] at this
    have hC := close64_abs hA hC0
    rw [word64_ofW64] at hC
    have hm : (m &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_and]
      exact lt_of_le_of_lt Nat.and_le_right (by decide)
    -- the sign: `Γ(x) = (-1)^n·G/(t·yΓ(y))`
    have hsb := sign_bit fx (by rw [abs_le]; constructor <;> linarith only [ha.1, ha.2])
      vr
    obtain ⟨fz, vz⟩ := wZero64_spec
    have hts : decide (tgTt x < f64w wZero64) = true ↔ val x - n < 0 := by
      rw [lt_dec ft fz, vz, vt]; push_cast; rfl
    have hy : 0 < -val x := by linarith only [h1]
    have hR := gamma_refl (y := -val x) (t := val x - n) (n := n) (by ring) t0
      (lt_of_le_of_lt tb (by norm_num)) hy
    rw [neg_neg] at hR
    have hGG := gg_ge_one t0 tb
    have hY : 0 < -val x * _root_.Real.Gamma (-val x) :=
      mul_pos hy (_root_.Real.Gamma_pos_of_pos hy)
    set G := _root_.Real.Gamma (1 + (val x - n)) * _root_.Real.Gamma (1 - (val x - n))
    set Y := -val x * _root_.Real.Gamma (-val x)
    have pos : 0 < _root_.Real.Gamma (val x) → tgSign x = 0#64 →
        Close64 (ofW64 ((m &&& 0x7fffffffffffffff#64) ||| tgSign x)) (_root_.Real.Gamma (val x)) 0 :=
      fun hp hs => by rw [hs, BitVec.or_zero]; rwa [abs_of_pos hp] at hC
    have neg : _root_.Real.Gamma (val x) < 0 → tgSign x = 0x8000000000000000#64 →
        Close64 (ofW64 ((m &&& 0x7fffffffffffffff#64) ||| tgSign x)) (_root_.Real.Gamma (val x)) 0 :=
      fun hp hs => by
        rw [hs]
        have := close64_neg hm hA.ne' hC
        rwa [abs_of_neg hp, neg_neg] at this
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · have hs : decide (word64 (x + f64w wMagic) &&& 1#64 = 1#64) = false := by
        rw [Bool.eq_false_iff]; intro h; have := hsb.1 h; omega
      rw [Even.neg_one_zpow (Int.even_iff.2 hn), one_mul] at hR
      rcases lt_or_gt_of_ne t0 with ht | ht
      · have hd : (val x - n) * Y < 0 := mul_neg_of_neg_of_pos ht hY
        refine neg (by rw [hR]; exact div_neg_of_pos_of_neg (by linarith only [hGG]) hd) ?_
        unfold tgSign; simp only [hs, (hts.2 ht), Bool.false_eq_true, ite_false, ite_true]
      · have hd : 0 < (val x - n) * Y := mul_pos ht hY
        refine pos (by rw [hR]; exact div_pos (by linarith only [hGG]) hd) ?_
        have : decide (tgTt x < f64w wZero64) = false := by
          rw [Bool.eq_false_iff]; intro h; linarith only [hts.1 h, ht]
        unfold tgSign; simp only [hs, this, Bool.false_eq_true, ite_false]
    · have hs : decide (word64 (x + f64w wMagic) &&& 1#64 = 1#64) = true := hsb.2 hn
      rw [Odd.neg_one_zpow (Int.odd_iff.2 hn), neg_one_mul, neg_div] at hR
      rcases lt_or_gt_of_ne t0 with ht | ht
      · have hd : (val x - n) * Y < 0 := mul_neg_of_neg_of_pos ht hY
        refine pos (by
          rw [hR, neg_pos]; exact div_neg_of_pos_of_neg (by linarith only [hGG]) hd) ?_
        unfold tgSign; simp only [hs, (hts.2 ht), ite_true]
      · have hd : 0 < (val x - n) * Y := mul_pos ht hY
        refine neg (by rw [hR, neg_neg_iff_pos]; exact div_pos (by linarith only [hGG]) hd) ?_
        have : decide (tgTt x < f64w wZero64) = false := by
          rw [Bool.eq_false_iff]; intro h; linarith only [hts.1 h, ht]
        unfold tgSign; simp only [hs, this, Bool.false_eq_true, ite_false, ite_true]
  · rw [ite_eq_right (by rw [decide_eq_true_iff, hax, hw]; exact hb)]
    push Not at hb
    have h184 : 184 ≤ |val x| := by
      rcases hb.lt_or_eq with h | h
      · exact wordAbs_184 ▸ ((word_cmp fx hc).2.2 h).le
      · exact (wordAbs_184 ▸ (word_cmp fx hc).2.1 h.symm).ge
    have hv : val x ≤ -184 := by
      rw [abs_of_neg (by linarith only [h1])] at h184; linarith only [h184]
    have h0 : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
    refine Or.inl ⟨h0.1, ?_⟩
    rw [h0.2, zero_sub, abs_neg, zpow_zero, one_mul]
    exact (gamma_far (onGrid_val fx) hv hni).trans (ulp64_ge_min _)

end Mathri.Tgamma
