/-
**The binary64 `log1p_p0` is faithful** (`log1p64F_faithful`), with no axiom, around any kernel of
`LnAddOK` (with FMA, `Mathri.Asinh.lnAddF`; without, `lnAddD`):

* `|x| < 2^-53`: `x`, within `x²/2·(1 + …)`, below `|log(1 + x)|/2^53` (`tiny_rel`);
* `|x| < 2^-45`: `RN(x - RN(RN(x·x)·0.5))`, before its last rounding within `2^-88·|x|`
  (`small_spec`);
* otherwise `K(X, RN(T/X))` with `X + T = 1 + x` (`log1pT_spec`): `log(1 + x) = log X + log(1 + ε)`,
  `ε = T/X`, `|ε| ≤ 2^-52`, and `|log(1 + x)| ≥ 2^-46`; before its last rounding the kernel is
  within `|log(1 + x)|/2^54` (`log1pK_spec`).
-/
module

public import Mathri.Log1p.F64.P0.Red
public import Mathri.Log1p.Spec
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(v)` within `|L|/2^54` of `L` is faithful. -/
theorem rn_faith {v L : ℝ} (h : |v - L| ≤ |L| / 2 ^ 54) : |Model.roundAt fmt v - L| ≤ ulp L := by
  refine faithful (h.trans ?_)
  have := ulp_ge L
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

/-- **Tiny inputs**: `x` itself. -/
theorem tiny_rel {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 53) :
    |x - Real.log (1 + x)| ≤ ulp (Real.log (1 + x)) := by
  have hs := log1p_ser (x := x) (by linarith only [hx])
  set a := |x| with had
  have ha0 : 0 ≤ a := abs_nonneg x
  have hx2 : x ^ 2 = a ^ 2 := (sq_abs x).symm
  have e3 := abs_le.1 (show |x ^ 3 / 3| ≤ a ^ 3 by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [pow_nonneg ha0 3])
  have ha3 : a ^ 3 ≤ a ^ 2 * (1 / 2 ^ 53) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hx (by positivity)
  have ha4 : a ^ 4 ≤ a ^ 2 * (1 / 2 ^ 106) := by
    have : a ^ 2 ≤ (1 / 2 ^ 53) ^ 2 := pow_le_pow_left₀ ha0 hx 2
    rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) (by positivity)
  have hd : |x - Real.log (1 + x)| ≤ a ^ 2 * (51 / 100) := by
    have := abs_le.1 hs
    rw [abs_le]; constructor <;> nlinarith only [this.1, this.2, e3.1, e3.2, hx2, ha3, ha4, ha0]
  have hF : a - a ^ 2 * (51 / 100) ≤ |Real.log (1 + x)| := by
    have := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
    rw [← had] at this
    linarith only [this, hd]
  have hu := ulp_ge (Real.log (1 + x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hk : a ^ 2 * (51 / 100) ≤ (a - a ^ 2 * (51 / 100)) * (1 / 2 ^ 53) := by
    nlinarith only [mul_nonneg ha0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 - a by linarith only [hx]), ha0]
  have : (a - a ^ 2 * (51 / 100)) * (1 / 2 ^ 53) ≤ |Real.log (1 + x)| * (1 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_right hF (by norm_num)
  linarith only [hd, hk, this, hu]

private theorem half_spec : Fin64 (d64 wHalf64D) ∧ val (d64 wHalf64D) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf64D) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

set_option maxRecDepth 8000 in
/-- **Small inputs**: `x - (x·x)·0.5`. -/
theorem small_spec {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 53 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 45) :
    Fin64 (smallD x) ∧ |val (smallD x) - Real.log (1 + val x)| ≤ ulp (Real.log (1 + val x)) := by
  obtain ⟨fh, vh⟩ := half_spec
  set a := |val x| with had
  have ha0 : 0 ≤ a := abs_nonneg _
  have hx2 : val x * val x = a ^ 2 := by rw [had, ← abs_mul_abs_self, sq]
  have ba : a ≤ 1 := by linarith only [h1]
  obtain ⟨fp, vp⟩ := mul_ok hx hx (by
    rw [hx2, abs_of_nonneg (sq_nonneg a)]; nlinarith only [ba, ha0])
  have ep := rn_err (val x * val x)
  rw [← vp, hx2, abs_of_nonneg (sq_nonneg a)] at ep
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 45) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1.le ha0
  have hη : (1 : ℝ) / 2 ^ 200 ≤ a * (1 / 2 ^ 147) := by nlinarith only [h0]
  have bp2 : |val (x * x)| ≤ a * (1 / 2 ^ 44) := by
    have := abs_sub_abs_le_abs_sub (val (x * x)) (a ^ 2)
    rw [abs_of_nonneg (sq_nonneg a)] at this
    linarith only [this, ep, ha2, hη, ha0]
  have bp : |val (x * x)| ≤ 1 := by linarith only [bp2, ba]
  obtain ⟨fq, vq⟩ := mul_ok fp fh (by rw [vh, abs_mul]; norm_num; linarith only [bp])
  have eq := rn_err (val (x * x) * val (d64 wHalf64D))
  rw [← vq, vh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at eq
  obtain ⟨fr, vr⟩ := sub_ok hx fq (by
    have := abs_sub (val x) (val (x * x * d64 wHalf64D))
    have k := abs_sub_abs_le_abs_sub (val (x * x * d64 wHalf64D)) (val (x * x) * (1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k
    linarith only [this, k, eq, bp, ba, ha0])
  refine ⟨fr, ?_⟩
  unfold smallD
  rw [vr]
  apply rn_faith
  -- the series and the two roundings
  have hs := log1p_ser (x := val x) (by linarith only [h1])
  rw [← had] at hs
  have e3 := abs_le.1 (show |val x ^ 3 / 3| ≤ a ^ 3 by
    rw [abs_div, abs_pow, ← had, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [pow_nonneg ha0 3])
  have hsq : val x ^ 2 = a ^ 2 := by rw [sq, hx2]
  have ha3 : a ^ 3 ≤ a * (1 / 2 ^ 90) := by
    have : a ^ 2 ≤ (1 / 2 ^ 45) ^ 2 := pow_le_pow_left₀ ha0 h1.le 2
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha0
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 135) := by
    have : a ^ 3 ≤ (1 / 2 ^ 45) ^ 3 := pow_le_pow_left₀ ha0 h1.le 3
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha0
  have hL : a / 2 ≤ |Real.log (1 + val x)| :=
    log1p_abs_ge (by have := abs_le.1 h1.le; linarith only [this.1]) ha0 le_rfl ba
  have k1 := abs_le.1 hs
  have k2 := abs_le.1 ep
  have k3 := abs_le.1 eq
  rw [abs_le]
  constructor <;>
    linarith only [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, e3.1, e3.2, hsq, ha2, ha3, ha4, hη, hL, ha0,
      bp2]

set_option maxRecDepth 8000 in
/-- **The main path**, for `-1 + 2^-53 ≤ x` and `|x| ≥ 2^-45`. -/
theorem log1pK_spec {K : Binary64 → Binary64 → Binary64} (hK : LnAddOK K) {x : Binary64}
    (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h45 : 1 / 2 ^ 45 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (log1pK K x) ∧ |val (log1pK K x) - Real.log (1 + val x)| ≤ ulp (Real.log (1 + val x)) := by
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := log1pT_spec hx h1 hn
  unfold log1pK
  set X := (log1pT x).1
  set T := (log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (by rw [← hεd]; linarith only [hε])
  have ec := rn_err ε
  rw [← vc] at ec
  set c := val (T / X)
  have hc : |c| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub c ε; linarith only [this, ec, hε]
  have hε1 : 0 < 1 + ε := by have := abs_le.1 hε; linarith only [this.1]
  have hsplit : Real.log (1 + val x) = Real.log (val X) + Real.log (1 + ε) := by
    rw [← Real.log_mul hXp.ne' hε1.ne']
    congr 1
    rw [hεd, mul_add, mul_one, mul_div_cancel₀ _ hXp.ne', hsum]
  have hlin := log1p_lin (x := ε) (by linarith only [hε])
  have hε2 : 2 * ε ^ 2 ≤ 1 / 2 ^ 103 := by
    rw [← sq_abs]; nlinarith only [hε, abs_nonneg ε]
  have hl1 : |Real.log (1 + ε)| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + ε)) ε; linarith only [this, hlin, hε, hε2]
  have hL : 1 / 2 ^ 45 / 2 ≤ |Real.log (1 + val x)| :=
    log1p_abs_ge (by linarith only [h1]) (by norm_num) h45 (by norm_num)
  set L := Real.log (1 + val x)
  have hLX1 : |Real.log (val X)| ≤ |L| + 1 / 2 ^ 51 := by
    have := abs_sub (L) (Real.log (1 + ε))
    rw [show L - Real.log (1 + ε) = Real.log (val X) by rw [hsplit]; ring] at this
    linarith only [this, hl1]
  have hLX : 1 / 2 ^ 47 ≤ |Real.log (val X)| := by
    have := abs_add_le (Real.log (val X)) (Real.log (1 + ε))
    rw [← hsplit] at this
    linarith only [this, hl1, hL]
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val X :=
    le_trans (le_trans m1022_le (by norm_num)) hX0
  obtain ⟨fy, v, hv, ev⟩ := hK _ _ fX hlo hLX fc (by linarith only [hc])
  refine ⟨fy, ?_⟩
  rw [hv]
  apply rn_faith
  have key : v - L = (v - (Real.log (val X) + c)) + (c - ε) - (Real.log (1 + ε) - ε) := by
    rw [hsplit]; ring
  rw [key]
  have t1 := abs_add_le ((v - (Real.log (val X) + c)) + (c - ε)) (-(Real.log (1 + ε) - ε))
  have t2 := abs_add_le (v - (Real.log (val X) + c)) (c - ε)
  rw [abs_neg, ← sub_eq_add_neg] at t1
  have hL0 := abs_nonneg L
  have hc0 := abs_nonneg c
  linarith only [t1, t2, ev, ec, hlin, hε2, hLX1, hc, hε, hL, hL0, hc0]

/-! ## The shell -/

private theorem bits_eq (x : Binary64) (c : ℕ) (hc : c < 2 ^ 64) :
    bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c := by
  rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem wa_45 : wordAbs 0x3d20000000000000 = 1 / 2 ^ 45 := by unfold wordAbs; norm_num
private theorem wa_53' : wordAbs 0x3ca0000000000000 = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_one' : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa_lt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num

/-- The model on the words. -/
theorem log1p64F_eq (K : Binary64 → Binary64 → Binary64) (x : Binary64) :
    log1p64F K x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3d20000000000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ca0000000000000 then x else smallD x
      else if ExecFloat.Binary.toNatBits x < 0xbff0000000000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 then log1pK K x
        else if ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 then x else d64 wNaN64
      else if ExecFloat.Binary.toNatBits x = 0xbff0000000000000 then d64 0xfff0000000000000
      else d64 wNaN64 := by
  unfold log1p64F
  simp only [sp64_absW, sp64_bits, bits_eq x 0x7ff0000000000000 (by norm_num),
    bits_eq x 0xbff0000000000000 (by norm_num)]

/-- Finite, `> -1`, from the words below `0xbff0…` and `∞`. -/
private theorem dom_of_word {x : Binary64} (h1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) :
    Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x := by
  have hx : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; have := toNatBits_lt64 x; omega
  refine ⟨hx, ?_⟩
  obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · linarith only [s0 k]
  · by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) hs
      have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 := by
        unfold wordAbs; norm_num
      linarith only [(abs_le.1 (this.trans hm)).1]
    · have hle := sp64_le (a := ExecFloat.Binary.toNatBits x % 2 ^ 63) (c := 0x3fefffffffffffff)
        (by omega) (by omega)
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx (by omega)
      rw [wa_lt1, ← hv] at hle
      linarith only [(abs_le.1 hle).1]

set_option maxRecDepth 8000 in
private theorem ends (K : Binary64 → Binary64 → Binary64) : Log1pEnds64 (log1p64F K) := by
  refine ⟨?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · unfold log1p64F; rfl
  · unfold log1p64F; rfl
  · have hne : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by
      intro e; apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]; rfl
    have hb := toNatBits_lt64 x
    rw [log1p64F_eq]
    have hsm : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3d20000000000000 := by
      intro k
      have hx : Fin64 x := by
        show ExecFloat.Binary.isFinite x = true
        rw [fin_iff_word64]; omega
      have := sp64_abs_le_of hx (c := 0x3d20000000000000) (by norm_num) k
      rw [wa_45] at this
      exact h ⟨hx, by
        have := abs_le.1 (this.trans (max_le (by norm_num) (by norm_num) : max (1 / 2 ^ 45 : ℝ)
          (1 / 2 ^ 55) ≤ 1))
        linarith only [this.1]⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hsm)]
    by_cases k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true k1)]
      by_cases k2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000
      · obtain ⟨f, g⟩ := dom_of_word k1 k2
        exact absurd ⟨f, by linarith only [g]⟩ h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false k2), ite_eq_right_of_eq_false _ _ (eq_false hne)]
        exact sp64_isNaN_nan
    · rw [ite_eq_right_of_eq_false _ _ (eq_false k1)]
      by_cases k3 : ExecFloat.Binary.toNatBits x = 0xbff0000000000000
      · exfalso
        have hx : Fin64 x := by
          show ExecFloat.Binary.isFinite x = true
          rw [fin_iff_word64, k3]; norm_num
        have hv : val x = -1 := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k3]
          have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
          exact_mod_cast this.2
        exact h ⟨hx, by rw [hv]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false k3)]
        exact sp64_isNaN_nan
  · have := sp64_zero hx h0
    rw [log1p64F_eq, this]
    norm_num

set_option maxRecDepth 8000 in
/-- **`log1p_p0` is faithful**, with no axiom, around any kernel of `LnAddOK`. -/
theorem log1p64F_faithful {K : Binary64 → Binary64 → Binary64} (hK : LnAddOK K) :
    Log1pSpec64 (log1p64F K) 0 := by
  refine ⟨fun x hx hx1 => ?_, ends K⟩
  rw [zpow_zero, one_mul, log1p64F_eq]
  have hb := toNatBits_lt64 x
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3d20000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ca0000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have := sp64_abs_le_of hx (c := 0x3ca0000000000000) (by norm_num) ht
      rw [wa_53', max_eq_left (by norm_num)] at this
      exact ⟨hx, tiny_rel this⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      have k0 := word_ge hx (by norm_num) ht
      have k1 := (word_cmp hx (by norm_num)).1 hs
      rw [wa_53'] at k0
      rw [wa_45] at k1
      exact small_spec hx k0 k1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    have k0 := word_ge hx (by norm_num) hs
    rw [wa_45] at k0
    obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    have k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
      by_contra k
      have hneg := s1 (by omega)
      have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
      rw [wa_one', abs_of_nonpos hneg] at this
      linarith only [this, hx1]
    have k2 := sp64_fin_lt hx
    rw [ite_eq_left_of_eq_true _ _ (eq_true k1),
      ite_eq_left_of_eq_true _ _ (eq_true (show ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        0x7ff0000000000000 by omega))]
    obtain ⟨-, g⟩ := dom_of_word k1 (by omega)
    exact log1pK_spec hK hx g k0 (by omega)

end Mathri.Log1p
