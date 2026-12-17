/-
**The binary64 `log10p1_in` keeps its promise** (`log10p1InFn_spec`), given accurate paths that keep
theirs (`LgpInAccSpec`, `LgpNInAccSpec`, `LgpSInAccSpec`, `LgpTInAccSpec`, `LgpSubInAccSpec`), with
FMA or without:

* `0 < |x| < 3·2^-1022`: the ends of the subnormal path (`LgpSubInAccSpec`);
* `x = 10^k - 1`: `[k, k]` (`l1pPow_hit_exact`); other inputs are no exact case
  (`exact_hit_all`: every exact case hits the table);
* otherwise a strict truncation `z` of `log10p1 x`: the tiny path below `2^-53`; else the fast path
  when finite (`Mathri.Sin.zStep_ok` on `crT_spec`: `rh + tl` within `80·2^-69·|y|` of `y`, the
  margin `2^-62`), else the accurate path; and `endsSF(z, bits(z))` encloses `log10p1 x` strictly
  (`Mathri.F64.enclX_trunc`);
* `±0`: `[x, x]`; `-1`: `[-∞, -∞]`; `+∞`: `[+∞, +∞]`; every other input outside `(-1, ∞)`:
  `[NaN, NaN]`.
-/
module

public import Mathri.Log10p1.F64.IN.Fn
public import Mathri.Log10p1.F64.IN.LinAcc
public import Mathri.Log10p1.F64.IN.LinTiny
public import Mathri.Log10p1.Spec
import Mathri.Log10p1.F64.CR.Spec
import Mathri.Log10p1.F64.CR.Ziv
import Mathri.Sin.F64.IN.Near
import Mathri.F64.EndsZ
import Mathri.F64.EndsX
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Log2 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_53' : wordAbs 0x3ca0000000000000 = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_26' : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_1' : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **Every exact case hits the table.** -/
theorem exact_hit_all :
    ∀ e ∈ Mathri.TMD.log10p1Exact, l1pPowT.getD (l1pPowI (BitVec.ofNat 64 e)) 0 = BitVec.ofNat 64 e := by
  decide +kernel

/-- A finite word: `finW z` gives a finite `z`. -/
private theorem fin_of_finW' {z : Binary64} (h : finW z) : Fin64 z := by
  change (absW z).toNat < _ at h
  rw [sp64_absW] at h
  exact (fin_iff_word64 z).2 (by have := toNatBits_lt64 z; omega)

set_option maxRecDepth 20000 in
/-- **The fast path is a strict truncation of `log10p1 x`, or not finite.** -/
private theorem inZ_ok (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (hx : Fin64 x)
    (k0 : 1 / 2 ^ 53 ≤ |val x|) (k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000) :
    ¬ Fin64 (inZ nf W x) ∨ TruncOK (inZ nf W x) (l10p1 (val x)) := by
  obtain ⟨f1, f2, e, t, l, u⟩ := crT_spec nf hI hx k0 k2
  obtain ⟨fE, vE⟩ := wZ62_spec
  have hF := abs_nonneg (l10p1 (val x))
  exact Mathri.Sin.zStep_ok f1 f2 fE vE (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) e (t.trans (by linarith only [hF])) (le_trans (by norm_num) l)
    (u.trans (by norm_num))

set_option maxRecDepth 20000 in
/-- **The truncation `z`** of `log10p1 x`, for a finite `x > -1` with `|x| ≥ 2^-53` off the exact
cases. -/
private theorem lgpInZF_ok (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {accP accN accS : BitVec 64 → Binary64}
    (hP : LgpInAccSpec accP) (hN : LgpNInAccSpec accN) (hS : LgpSInAccSpec accS) {x : Binary64}
    (hx : Fin64 x) (h1 : -1 < val x) (k0 : 1 / 2 ^ 53 ≤ |val x|)
    (k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000)
    (hex : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact) :
    TruncOK (lgpInZF nf W accP accN accS x) (l10p1 (val x)) := by
  have hv0 : val x ≠ 0 := by intro e; rw [e, abs_zero] at k0; norm_num at k0
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  unfold lgpInZF
  by_cases hf : finW (inZ nf W x)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
    rcases inZ_ok nf hI hx k0 k2 with h | h
    · exact absurd (fin_of_finW' hf) h
    · exact h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hf), sp64_absW, sp64_bits]
  by_cases h26 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h26)]
    have k1 := (word_cmp hx (by norm_num)).1 h26
    rw [wa_26'] at k1
    exact hS x hx k0 k1 h26
  rw [ite_eq_right_of_eq_false _ _ (eq_false h26)]
  have k1 := word_ge hx (by norm_num) h26
  rw [wa_26'] at k1
  by_cases hpos : ExecFloat.Binary.toNatBits x < 0x8000000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
    exact hP x hx k1 (lt_of_le_of_ne (s0 (by omega)) (Ne.symm hv0)) hex
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
    exact hN x hx k1 (lt_of_le_of_ne (s1 (by omega)) hv0) h1

set_option maxRecDepth 20000 in
/-- **The model encloses `log10p1 x` strictly** on finite `x > -1`. -/
theorem log10p1InF_encl (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {accP accN accS accSub accT : BitVec 64 → Binary64}
    (hP : LgpInAccSpec accP) (hN : LgpNInAccSpec accN) (hS : LgpSInAccSpec accS)
    (hSub : LgpSubInAccSpec accSub) (hT : LgpTInAccSpec accT) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 < val x) :
    EnclX (log10p1InF nf W accP accN accS accSub accT x).1
      (log10p1InF nf W accP accN accS accSub accT x).2 (l10p1 (val x)) := by
  have hb := toNatBits_lt64 x
  have hfl := sp64_fin_lt hx
  obtain ⟨s0, s1, s2, s3⟩ := val_word_sign x hx
  unfold log10p1InF
  have hz : (absW x = 0#64) ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, sp64_absW]; rfl
  rw [sp64_absW]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ca0000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    by_cases h0 : absW x = 0#64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      have hv := s3 (hz.1 h0)
      have e : l10p1 (val x) = val x := by rw [hv]; simp [l10p1]
      rw [e]
      exact enclX_self hx
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      have hv0 : val x ≠ 0 := s2 (fun e => h0 (hz.2 e))
      by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0030000000000000
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
        exact hSub x hx hv0 (by omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
        exact enclX_trunc (hT x hx (by omega) (by omega))
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
  have k0 := word_ge hx (by norm_num) ht
  rw [wa_53'] at k0
  have hv0 : val x ≠ 0 := by intro e; rw [e, abs_zero] at k0; norm_num at k0
  have k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
    by_contra k
    have hneg := s1 (by omega)
    have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
    rw [wa_1', abs_of_nonpos hneg] at this
    linarith only [this, h1]
  rw [sp64_bits, ite_eq_left_of_eq_true _ _ (eq_true k2), ite_eq_left_of_eq_true _ _ (eq_true (show ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      0x7ff0000000000000 by omega))]
  by_cases hp : l1pPowT.getD (l1pPowI (bits64 x)) 0 = bits64 x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    obtain ⟨fk, vk⟩ := l1pPow_hit_exact hv0 hp
    rw [← vk]
    exact enclX_self fk
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
  have hex : ExecFloat.Binary.toNatBits x ∉ Mathri.TMD.log10p1Exact := fun hm =>
    hp (exact_hit_all _ hm)
  exact enclX_trunc (lgpInZF_ok nf hI hP hN hS hx h1 k0 k2 hex)

set_option maxRecDepth 8000 in
/-- `log10p1_in` at `-1`, off its domain, on `+∞` and NaN. -/
private theorem log10p1InF_ends (nf : Bool) (W : L64Words)
    (accP accN accS accSub accT : BitVec 64 → Binary64) :
    log10p1InF nf W accP accN accS accSub accT inf64 = (inf64, inf64) ∧
      log10p1InF nf W accP accN accS accSub accT (ExecFloat.Binary.ofNatBits 0xbff0000000000000) =
        (ninf64, ninf64) ∧
      ∀ x : Binary64, ¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 →
        ExecFloat.Binary.isNaN (log10p1InF nf W accP accN accS accSub accT x).1 = true ∧
          ExecFloat.Binary.isNaN (log10p1InF nf W accP accN accS accSub accT x).2 = true := by
  refine ⟨?_, ?_, fun x h hi => ?_⟩
  · unfold log10p1InF; rfl
  · unfold log10p1InF; rfl
  · have hne : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by
      intro e; apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]; rfl
    have hb := toNatBits_lt64 x
    unfold log10p1InF nan2
    rw [sp64_absW, sp64_bits]
    have hbits : ∀ c : ℕ, c < 2 ^ 64 → (bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c) :=
      fun c hc => by rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    have hsm : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ca0000000000000 := by
      intro k
      have hx : Fin64 x := by
        show ExecFloat.Binary.isFinite x = true
        rw [fin_iff_word64]; omega
      have := sp64_abs_le_of hx (c := 0x3ca0000000000000) (by norm_num) k
      rw [wa_53'] at this
      exact h ⟨hx, by
        have := abs_le.1 (this.trans (max_le (by norm_num) (by norm_num) : max (1 / 2 ^ 53 : ℝ)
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
      · rw [ite_eq_right_of_eq_false _ _ (eq_false k2), ite_eq_right_of_eq_false _ _ (eq_false (by rw [hbits _ (by norm_num)]; exact hne))]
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
/-- **`log10p1_in` as a program keeps its promise**, for accurate path programs that compute
`accPF`, `accNF`, `accSF`, `accSubF`, `accTF`. -/
theorem log10p1InFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {accP accN accS accSub accT : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF accSubF accTF : BitVec 64 → Binary64}
    (hPi : AccIR64 accP accPF) (hNi : AccIR64 accN accNF) (hSi : AccIR64 accS accSF)
    (hSubi : AccIR64 accSub accSubF) (hTi : AccIR64 accT accTF)
    (hP : LgpInAccSpec accPF) (hN : LgpNInAccSpec accNF) (hS : LgpSInAccSpec accSF)
    (hSub : LgpSubInAccSpec accSubF) (hT : LgpTInAccSpec accTF) (name : String) :
    Log10p1Spec64In (log10p1InFn nf W accP accN accS accSub accT name).run := by
  rw [show (log10p1InFn nf W accP accN accS accSub accT name).run =
      log10p1InF nf W accPF accNF accSF accSubF accTF from
    funext (log10p1InFn_run nf W hPi hNi hSi hSubi hTi name)]
  obtain ⟨e1, e2, e3⟩ := log10p1InF_ends nf W accPF accNF accSF accSubF accTF
  refine ⟨fun x hx h1 => log10p1InF_encl nf hI hP hN hS hSub hT hx h1, e1, e2, e3,
    fun x hx h0 => ?_⟩
  have h := sp64_zero hx h0
  have hz : absW x = 0#64 := by
    rw [← BitVec.toNat_inj, sp64_absW]; exact h
  unfold log10p1InF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true hz)]

end Mathri.Log10p1
