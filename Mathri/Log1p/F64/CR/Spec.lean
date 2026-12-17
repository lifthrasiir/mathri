/-
**The binary64 `log1p_cr` is correctly rounded** (`log1pCRFn_spec`), given its three accurate paths
(`LpAccSpec`, `LpNAccSpec`, `LpSAccSpec`):

* `|x| < 2^-54`: `x` (`lpCR_tiny`, no axiom);
* `2^-54 ≤ |x| < 2^-26`: the series path;
* `|x| ≥ 2^-26`, `x > -1`: when the ends of Ziv's test are the same binary64, it is
  `RN(log(1 + x))` (`Mathri.Asinh.asZivN_spec` for `x > 0`, `asZivNNeg_spec` for `x < 0`, on
  `lpArg_spec`); otherwise the accurate path for the sign of `x`;
* `-1`: `-∞`; `+∞`: `+∞`; every other input outside `(-1, ∞)`: NaN.
-/
module

public import Mathri.Log1p.F64.CR.Fn
public import Mathri.Log1p.F64.CR.LinSmall
public import Mathri.Log1p.Spec
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Log1p.F64.CR.ZivNeg
import Mathri.Log1p.Real
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Log.F64.CR.Spec
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_54 : wordAbs 0x3c90000000000000 = 1 / 2 ^ 54 := by unfold wordAbs; norm_num
private theorem wa_26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- `|log(1 + x) - x| ≤ (3/4)·|x|/2^54` for `|x| ≤ 2^-54`. -/
private theorem lpCR_tiny_close {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 54) :
    |Real.log (1 + x) - x| ≤ 3 / 4 * (|x| / 2 ^ 54) := by
  have k := log1p_ser (x := x) (by linarith only [hx])
  have h0 := abs_nonneg x
  have h2 : x ^ 2 ≤ |x| / 2 ^ 54 := by
    rw [← sq_abs, sq]; exact (mul_le_mul_of_nonneg_left hx h0).trans_eq (by ring)
  have h3 : |x ^ 3| ≤ |x| / 2 ^ 108 := by
    rw [abs_pow, show |x| ^ 3 = |x| * |x| ^ 2 by ring]
    have : |x| ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ h0 hx 2
    exact (mul_le_mul_of_nonneg_left this h0).trans_eq (by ring)
  have h4 : |x| ^ 4 ≤ |x| / 2 ^ 162 := by
    rw [show |x| ^ 4 = |x| * |x| ^ 3 by ring]
    have : |x| ^ 3 ≤ (1 / 2 ^ 54) ^ 3 := pow_le_pow_left₀ h0 hx 3
    exact (mul_le_mul_of_nonneg_left this h0).trans_eq (by ring)
  have e : Real.log (1 + x) - x =
      (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) - x ^ 2 / 2 + x ^ 3 / 3 := by ring
  rw [e]
  have a1 := abs_add_le (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) - x ^ 2 / 2) (x ^ 3 / 3)
  have a2 := abs_sub (Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)) (x ^ 2 / 2)
  have a3 : |x ^ 2 / 2| = x ^ 2 / 2 := abs_of_nonneg (by positivity)
  have a4 : |x ^ 3 / 3| = |x ^ 3| / 3 := by rw [abs_div]; norm_num
  rw [a3] at a2
  rw [a4] at a1
  have : |x| / 2 ^ 54 / 2 + |x| / 2 ^ 108 / 3 + 2 * (|x| / 2 ^ 162) ≤ 3 / 4 * (|x| / 2 ^ 54) := by
    nlinarith only [h0]
  linarith only [a1, a2, k, h2, h3, h4, this]

/-- **Tiny inputs**: `RN(log(1 + x)) = x` for a finite `x` with `|x| ≤ 2^-54`. -/
theorem lpCR_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 54) :
    Model.roundAt fmt (Real.log (1 + val x)) = val x := by
  by_cases h0 : val x = 0
  · rw [h0, add_zero, Real.log_one]; exact roundAt_of_onGrid onGrid_zero
  · exact Mathri.Atan.fk_rn_tiny (onGrid_val hx) h0 (lpCR_tiny_close h)

/-- A finite `x > -1` has a word below that of `-1`. -/
private theorem lp_word_dom {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) :
    ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
  obtain ⟨-, s1, s2, -⟩ := val_word_sign x hx
  have hb := toNatBits_lt64 x
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · omega
  · by_contra hc
    have hw : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hv0 := s1 k
    obtain ⟨g1, g2, g3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_1] at g1 g2 g3
    have : 1 ≤ |val x| := by
      rcases Nat.lt_or_eq_of_le hw with h | h
      · exact (g3 h).le
      · exact (g2 h.symm).ge
    rw [abs_of_nonpos hv0] at this
    linarith only [this, h1]

set_option maxRecDepth 20000 in
/-- **Ziv's test and the choice** for `|x| ≥ 2^-26`, `x > -1`. -/
private theorem lpSel_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {accP accN : BitVec 64 → Binary64}
    (hP : LpAccSpec accP) (hN : LpNAccSpec accN) {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h26 : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (lpSel (asZivN nf W (log1pT x).1 (lpC x)) accP accN x) ∧
      val (lpSel (asZivN nf W (log1pT x).1 (lpC x)) accP accN x) =
        Model.roundAt fmt (Real.log (1 + val x)) := by
  have hm := lp_ge_m1 hx h1
  obtain ⟨-, s1, -, s3⟩ := val_word_sign x hx
  have hx0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at h26; norm_num at h26
  unfold lpSel
  split_ifs with hxor hs
  · rw [sp64_bits] at hs
    have hpos : 0 < val x := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · exfalso
        have := (val_word_sign x hx).2.1
        by_contra; have hb : (ExecFloat.Binary.toNatBits x) < 2 ^ 63 := by omega
        have := (val_word_sign x hx).1 hb
        linarith only [this, h]
      · exact h
    exact hP x hx h26 hpos
  · rw [sp64_bits] at hs
    have hneg : val x < 0 := lt_of_le_of_ne (s1 (by omega)) hx0
    exact hN x hx h26 hneg h1
  · have heq := eq_of_xor hxor
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      by_contra hc
      have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) (by omega)
      have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 ^ 27 := by unfold wordAbs; norm_num
      linarith only [this, hm, h26]
    obtain ⟨fX, hlo, fc, hc1, hc2⟩ := lpArgC_spec hx hm h26 hn
    obtain ⟨hL1, hL2, hLp, hLn⟩ := lp_ell hx hm h26
    rcases lt_or_gt_of_ne hx0 with h | h
    · have hL := hLn h
      rw [abs_of_neg hL] at hL1 hL2 hc1 hc2
      exact asZivNNeg_spec nf hI fX hlo fc (le_trans (by norm_num) hL1) (by linarith only [hL2])
        hc1 hc2 heq
    · have hL := hLp h
      rw [abs_of_pos hL] at hL1 hL2 hc1 hc2
      exact asZivN_spec nf hI fX hlo fc (le_trans (by norm_num) hL1) (by linarith only [hL2])
        hc1 hc2 heq

set_option maxRecDepth 8000 in
/-- `log1p_cr` at `-1`, off its domain, on `+∞`, NaN and `±0`. -/
private theorem log1pCRF_ends (nf : Bool) (W : L64Words) (accP accN accS : BitVec 64 → Binary64) :
    Log1pEnds64 (log1pCRF nf W accP accN accS) := by
  refine ⟨?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · unfold log1pCRF; rfl
  · unfold log1pCRF; rfl
  · have hne : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by
      intro e; apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]; rfl
    have hb := toNatBits_lt64 x
    unfold log1pCRF
    rw [sp64_absW, sp64_bits]
    have hbits : ∀ c : ℕ, c < 2 ^ 64 → (bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c) :=
      fun c hc => by rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    have hsm : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000 := by
      intro k
      have hx : Fin64 x := by
        show ExecFloat.Binary.isFinite x = true
        rw [fin_iff_word64]; omega
      have := sp64_abs_le_of hx (c := 0x3c90000000000000) (by norm_num) k
      rw [wa_54] at this
      exact h ⟨hx, by
        have := abs_le.1 (this.trans (max_le (by norm_num) (by norm_num) : max (1 / 2 ^ 54 : ℝ)
          (1 / 2 ^ 55) ≤ 1))
        linarith only [this.1]⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hsm)]
    by_cases k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true k1)]
      by_cases k2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000
      · exfalso
        have hx : Fin64 x := by
          show ExecFloat.Binary.isFinite x = true
          rw [fin_iff_word64]; omega
        obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
        · exact h ⟨hx, by linarith only [s0 k]⟩
        · have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by omega
          have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1
          rw [wa_1] at this
          by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
          · exact h ⟨hx, by linarith only [(abs_le.1 (this hw).le).1]⟩
          · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) (by omega)
            have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 := by unfold wordAbs; norm_num
            exact h ⟨hx, by linarith only [(abs_le.1 (this.trans hm)).1]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false k2),
          ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbits _ (by norm_num)]; exact hne))]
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
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbits _ (by norm_num)]; exact k3))]
        exact sp64_isNaN_nan
  · have := sp64_zero hx h0
    unfold log1pCRF
    rw [sp64_absW, this]
    norm_num

set_option maxRecDepth 8000 in
/-- **`log1p_cr` is correctly rounded**, given its accurate paths. -/
private theorem log1pCRF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {accP accN accS : BitVec 64 → Binary64}
    (hP : LpAccSpec accP) (hN : LpNAccSpec accN) (hS : LpSAccSpec accS) :
    Log1pSpec64CR (log1pCRF nf W accP accN accS) := by
  refine ⟨fun x hx h1 => ?_, log1pCRF_ends nf W accP accN accS⟩
  have hfl := sp64_fin_lt hx
  have hdom := lp_word_dom hx h1
  unfold log1pCRF
  rw [sp64_absW, sp64_bits]
  by_cases k0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true k0)]
    refine ⟨hx, ?_⟩
    have := sp64_abs_le_of hx (c := 0x3c90000000000000) (by norm_num) k0
    rw [wa_54, max_eq_left (by norm_num)] at this
    exact (lpCR_tiny hx this).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false k0), ite_eq_left_of_eq_true _ _ (eq_true hdom),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hlo : 1 / 2 ^ 54 ≤ |val x| := by
      obtain ⟨-, g2, g3⟩ := word_cmp hx (c := 0x3c90000000000000) (by norm_num)
      rw [wa_54] at g2 g3
      rcases Nat.lt_or_eq_of_le (show 0x3c90000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by
        omega) with h | h
      · exact (g3 h).le
      · exact (g2 h.symm).ge
    obtain ⟨g1, g2, g3⟩ := word_cmp hx (c := 0x3e50000000000000) (by norm_num)
    rw [wa_26] at g1 g2 g3
    by_cases k2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true k2)]
      exact hS x hx hlo (g1 k2)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false k2)]
      have h26 : 1 / 2 ^ 26 ≤ |val x| := by
        rcases Nat.lt_or_eq_of_le (show 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by
          omega) with h | h
        · exact (g3 h).le
        · exact (g2 h.symm).ge
      exact lpSel_spec nf hI hP hN hx h1 h26

/-- **`log1p_cr` as a program is correctly rounded**, for accurate path programs that compute
`accPF`, `accNF`, `accSF`. -/
theorem log1pCRFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {accP accN accS : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF : BitVec 64 → Binary64}
    (hPi : AccIR64 accP accPF) (hNi : AccIR64 accN accNF) (hSi : AccIR64 accS accSF)
    (hP : LpAccSpec accPF) (hN : LpNAccSpec accNF) (hS : LpSAccSpec accSF) (name : String) :
    Log1pSpec64CR (log1pCRFn nf W accP accN accS name).run := by
  rw [show (log1pCRFn nf W accP accN accS name).run = log1pCRF nf W accPF accNF accSF from
    funext (log1pCRFn_run nf W hPi hNi hSi name)]
  exact log1pCRF_spec nf hI hP hN hS

end Mathri.Log1p
