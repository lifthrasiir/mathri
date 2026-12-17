/-
**The binary64 `log1p_in` keeps its promise** (`log1pInFn_spec`), given accurate paths that are
strict truncations (`LpInAccSpec`, `LpNInAccSpec`, `LpSInAccSpec`), with FMA or without:

* `|x| < 2^-54`: `endsSF(x, |x| + 2^63)` (the word of `-|x|`): `RN(log(1 + x)) = x` (`lpCR_tiny`) and
  `log(1 + x) < x` for `x ≠ 0`, so `[x⁻, x]` encloses it strictly (`[x, x]` at `±0`);
* otherwise a strict truncation `z` of `log(1 + x)`: the series path below `2^-26`, else the fast
  path when finite (`lpInZ_ok` on `lpArgC_spec`), else the accurate path for the sign of `x`; and
  `endsSF(z, bits(z))` encloses `log(1 + x)` strictly (`Mathri.F64.enclX_trunc`);
* `-1`: `[-∞, -∞]`; `+∞`: `[+∞, +∞]`; every other input outside `(-1, ∞)`: `[NaN, NaN]`.
-/
module

public import Mathri.Log1p.F64.IN.Fn
public import Mathri.Log1p.F64.IN.LinAcc
public import Mathri.Log1p.F64.IN.LinSmall
public import Mathri.Log1p.Spec
import Mathri.Log1p.F64.IN.Fast
import Mathri.Log1p.F64.CR.Spec
import Mathri.Log1p.F64.CR.FastArg
import Mathri.F64.EndsZ
import Mathri.F64.EndsX
import Mathri.F64.Ends
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_54' : wordAbs 0x3c90000000000000 = 1 / 2 ^ 54 := by unfold wordAbs; norm_num
private theorem wa_26' : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_1' : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- A finite `x > -1` has a word below that of `-1`. -/
private theorem lp_word_dom' {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) :
    ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
  obtain ⟨-, s1, s2, -⟩ := val_word_sign x hx
  have hb := toNatBits_lt64 x
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · omega
  · by_contra hc
    have hw : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hv0 := s1 k
    obtain ⟨g1, g2, g3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_1'] at g1 g2 g3
    have : 1 ≤ |val x| := by
      rcases Nat.lt_or_eq_of_le hw with h | h
      · exact (g3 h).le
      · exact (g2 h.symm).ge
    rw [abs_of_nonpos hv0] at this
    linarith only [this, h1]

/-- A finite word: `finW z` gives a finite `z`. -/
private theorem fin_of_finW' {z : Binary64} (h : finW z) : Fin64 z := by
  change (absW z).toNat < _ at h
  rw [sp64_absW] at h
  exact (fin_iff_word64 z).2 (by have := toNatBits_lt64 z; omega)

/-- The word of `|x|` plus `2^63` (the sign bit): its magnitude is `|x|`'s, and it is at least
`2^63`. -/
private theorem tinyE (x : Binary64) :
    ((absW x + 0x8000000000000000#64) &&& 0x7fffffffffffffff#64).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ¬ (absW x + 0x8000000000000000#64) < 0x8000000000000000#64 := by
  have ha := sp64_absW x
  have hs : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := rfl
  have hv : (absW x + 0x8000000000000000#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 + 2 ^ 63 := by
    rw [BitVec.toNat_add, ha, hs]; omega
  refine ⟨?_, ?_⟩
  · rw [and_mask, hv]; omega
  · rw [BitVec.lt_def, hv, hs]; omega

set_option maxRecDepth 8000 in
/-- **The tiny inputs**: `endsSF(x, e)`, `e` the word of `-|x|`, is `[x, x]` at `±0`
and a strict enclosure of `log(1 + x)`. -/
private theorem lpIn_tiny {x : Binary64} (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000) :
    (val x = 0 → endsSF x (absW x + 0x8000000000000000#64) = (x, x)) ∧
      EnclX (endsSF x (absW x + 0x8000000000000000#64)).1
        (endsSF x (absW x + 0x8000000000000000#64)).2 (Real.log (1 + val x)) := by
  obtain ⟨hm, hneg⟩ := tinyE x
  by_cases h0 : val x = 0
  · have hz : (absW x + 0x8000000000000000#64) &&& 0x7fffffffffffffff#64 = 0 := by
      apply BitVec.eq_of_toNat_eq; rw [hm, sp64_zero hx h0]; rfl
    have he := endsSF_zero_mag x hz
    refine ⟨fun _ => he, ?_⟩
    rw [he, h0, add_zero, Real.log_one, ← h0]
    exact enclX_self hx
  refine ⟨fun h => absurd h h0, ?_⟩
  have hle := sp64_abs_le_of hx (c := 0x3c90000000000000) (by norm_num) ht
  rw [wa_54', max_eq_left (by norm_num)] at hle
  have hrn := lpCR_tiny hx hle
  have hx1 : -1 < val x := by
    have := neg_abs_le (val x); linarith only [this, hle]
  have hlt : Real.log (1 + val x) < val x := by
    have := Real.log_lt_sub_one_of_pos (show 0 < 1 + val x by linarith only [hx1])
      (fun h => h0 (by linarith only [h]))
    linarith only [this]
  have se : SignW (absW x + 0x8000000000000000#64) (Real.log (1 + val x) - val x) := by
    refine ⟨fun h => ?_, fun _ hs => absurd hs hneg, fun _ _ => by linarith only [hlt]⟩
    exfalso; apply h0
    apply (val_word_sign x hx).2.2.2
    have := congrArg BitVec.toNat h
    rw [hm] at this
    exact this
  exact enclX_ends (endsOK_of_near hx h0 (nearest_of_rn hrn.symm)
    (by rw [sub_self, abs_zero]; exact abs_pos.2 (by linarith only [hlt])) se)

set_option maxRecDepth 20000 in
/-- **The truncation `z`** of `log(1 + x)`, for a finite `x > -1` with `|x| ≥ 2^-54`. -/
private theorem lpInZF_ok (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {accP accN accS : BitVec 64 → Binary64}
    (hP : LpInAccSpec accP) (hN : LpNInAccSpec accN) (hS : LpSInAccSpec accS) {x : Binary64}
    (hx : Fin64 x) (h1 : -1 < val x) (hn : 0x3c90000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    TruncOK (lpInZF nf W accP accN accS x) (Real.log (1 + val x)) := by
  have hlo : 1 / 2 ^ 54 ≤ |val x| := by
    obtain ⟨-, g2, g3⟩ := word_cmp hx (c := 0x3c90000000000000) (by norm_num)
    rw [wa_54'] at g2 g3
    rcases Nat.lt_or_eq_of_le hn with h | h
    · exact (g3 h).le
    · exact (g2 h.symm).ge
  obtain ⟨g1, g2, g3⟩ := word_cmp hx (c := 0x3e50000000000000) (by norm_num)
  rw [wa_26'] at g1 g2 g3
  unfold lpInZF
  rw [sp64_absW]
  by_cases k2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true k2)]
    exact hS x hx hlo (g1 k2)
  rw [ite_eq_right_of_eq_false _ _ (eq_false k2)]
  have h26 : 1 / 2 ^ 26 ≤ |val x| := by
    rcases Nat.lt_or_eq_of_le (show 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 by
      omega) with h | h
    · exact (g3 h).le
    · exact (g2 h.symm).ge
  have hm := lp_ge_m1 hx h1
  have hn' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  have hx0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at h26; norm_num at h26
  obtain ⟨-, s1, -, -⟩ := val_word_sign x hx
  split_ifs with hf hs
  · obtain ⟨fX, hlX, fc, hc1, hc2⟩ := lpArgC_spec hx hm h26 hn'
    obtain ⟨hL1, hL2, -, -⟩ := lp_ell hx hm h26
    rcases lpInZ_ok nf hI fX hlX fc (le_trans (by norm_num) hL1) (by linarith only [hL2]) hc1 hc2
      with h | h
    · exact absurd (fin_of_finW' hf) h
    · exact h
  · rw [sp64_bits] at hs
    have hpos : 0 < val x := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · exfalso
        have := (val_word_sign x hx).1 hs
        linarith only [this, h]
      · exact h
    exact hP x hx h26 hpos
  · rw [sp64_bits] at hs
    have hneg : val x < 0 := lt_of_le_of_ne (s1 (by omega)) hx0
    exact hN x hx h26 hneg h1

set_option maxRecDepth 8000 in
/-- `log1p_in` at `-1`, off its domain, on `+∞` and NaN. -/
private theorem log1pInF_ends (nf : Bool) (W : L64Words) (accP accN accS : BitVec 64 → Binary64) :
    log1pInF nf W accP accN accS inf64 = (inf64, inf64) ∧
      log1pInF nf W accP accN accS (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = (ninf64, ninf64) ∧
      ∀ x : Binary64, ¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 →
        ExecFloat.Binary.isNaN (log1pInF nf W accP accN accS x).1 = true ∧
          ExecFloat.Binary.isNaN (log1pInF nf W accP accN accS x).2 = true := by
  refine ⟨?_, ?_, fun x h hi => ?_⟩
  · unfold log1pInF; rfl
  · unfold log1pInF; rfl
  · have hne : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by
      intro e; apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]; rfl
    have hb := toNatBits_lt64 x
    unfold log1pInF nan2
    rw [sp64_absW, sp64_bits]
    have hbits : ∀ c : ℕ, c < 2 ^ 64 → (bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c) :=
      fun c hc => by rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    have hsm : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000 := by
      intro k
      have hx : Fin64 x := by
        show ExecFloat.Binary.isFinite x = true
        rw [fin_iff_word64]; omega
      have := sp64_abs_le_of hx (c := 0x3c90000000000000) (by norm_num) k
      rw [wa_54'] at this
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
          rw [wa_1'] at this
          by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
          · exact h ⟨hx, by linarith only [(abs_le.1 (this hw).le).1]⟩
          · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) (by omega)
            have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 := by unfold wordAbs; norm_num
            exact h ⟨hx, by linarith only [(abs_le.1 (this.trans hm)).1]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false k2),
          ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbits _ (by norm_num)]; exact hne))]
        exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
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
        exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩

set_option maxRecDepth 8000 in
/-- **`log1p_in` as a program keeps its promise**, for accurate path programs that compute `accPF`,
`accNF`, `accSF`. -/
theorem log1pInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {accP accN accS : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF : BitVec 64 → Binary64}
    (hPi : AccIR64 accP accPF) (hNi : AccIR64 accN accNF) (hSi : AccIR64 accS accSF)
    (hP : LpInAccSpec accPF) (hN : LpNInAccSpec accNF) (hS : LpSInAccSpec accSF) (name : String) :
    Log1pSpec64In (log1pInFn nf W accP accN accS name).run := by
  rw [show (log1pInFn nf W accP accN accS name).run = log1pInF nf W accPF accNF accSF from
    funext (log1pInFn_run nf W hPi hNi hSi name)]
  obtain ⟨e1, e2, e3⟩ := log1pInF_ends nf W accPF accNF accSF
  refine ⟨fun x hx h1 => ?_, e1, e2, e3, fun x hx h0 => ?_⟩
  · have hdom := lp_word_dom' hx h1
    have hfl := sp64_fin_lt hx
    unfold log1pInF
    rw [sp64_absW, sp64_bits]
    by_cases k0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true k0)]
      exact (lpIn_tiny hx k0).2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false k0), ite_eq_left_of_eq_true _ _ (eq_true hdom),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      exact enclX_trunc (lpInZF_ok nf hI hP hN hS hx h1 (by omega))
  · have h := sp64_zero hx h0
    have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c90000000000000 := by omega
    unfold log1pInF
    rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true ht)]
    exact (lpIn_tiny hx ht).1 h0

end Mathri.Log1p
