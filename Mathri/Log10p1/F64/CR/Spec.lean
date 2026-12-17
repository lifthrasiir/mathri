/-
**The binary64 `log10p1_cr` rounds correctly** (`crFn_spec`, axiom `Mathri.TMD.log10p1_tmd`), with
FMA or without, given its accurate paths' promises:

* `0 < |x| < 2^-53`: the tiny paths (`LgpTSAccSpec`, `LgpTNAccSpec`);
* `x = 10^k - 1`: `k`, exact (`l1pPow_hit`);
* otherwise Ziv's test on `rh + tl` (within `80·2^-69·|F|`, `smallT_spec`, `mainT_spec`) with the
  margin `rh·2^-62` (`l1pZiv`), and the accurate paths when it fails (`LgpSAccSpec`, `LgpAccSpec`,
  `LgpNAccSpec`).
-/
module

public import Mathri.Log10p1.F64.CR.Fn
public import Mathri.Log10p1.F64.CR.LinAcc
public import Mathri.Log10p1.F64.CR.LinSmall
public import Mathri.Log10p1.F64.CR.LinTiny
public import Mathri.Log10p1.F64.P0.Spec
import Mathri.Log1p.Real
import Mathri.Log10p1.Real
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem xor_eq_zero64' {x y : BitVec 64} (h : x ^^^ y = 0) : x = y := by
  have : x = (x ^^^ y) ^^^ y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [this, h]; simp

private theorem wa_53 : wordAbs 0x3ca0000000000000 = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_30' : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
private theorem wa_26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_one' : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- `|log10(1 + x)|` from `|x|/8` to `1` for `|x| ≤ 2^-30`. -/
private theorem l10p1_small {x : ℝ} (h : |x| ≤ 1 / 2 ^ 30) :
    |x| / 8 ≤ |l10p1 x| ∧ |l10p1 x| ≤ 1 := by
  have hc := c_mem
  have hx1 : -1 < x := by have := neg_abs_le x; linarith only [this, h]
  have k1 := Mathri.Log1p.log1p_abs_ge hx1 (abs_nonneg x) le_rfl (by linarith only [h])
  have k2 := Mathri.Log1p.log1p_lin (x := x) (by linarith only [h])
  have k3 := abs_sub_abs_le_abs_sub (Real.log (1 + x)) x
  have hx2 : x ^ 2 ≤ |x| := by
    rw [← sq_abs, sq]; nlinarith only [abs_nonneg x, h]
  rw [l10p1_eq', abs_mul, abs_of_pos (by linarith only [hc.1] : (0 : ℝ) < 1 / Real.log 10)]
  constructor
  · nlinarith only [k1, hc.1, abs_nonneg (Real.log (1 + x))]
  · nlinarith only [k2, k3, hx2, h, hc.2, abs_nonneg (Real.log (1 + x)), abs_nonneg x]

/-- The fast path's `(rh, tl)` meets Ziv's test's needs, from `2^-53` up. -/
theorem crT_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (hx : Fin64 x)
    (k0 : 1 / 2 ^ 53 ≤ |val x|) (k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000) :
    Fin64 (crT nf W x).1 ∧ Fin64 (crT nf W x).2 ∧
      |val (crT nf W x).1 + val (crT nf W x).2 - l10p1 (val x)| ≤ 80 / 2 ^ 69 * |l10p1 (val x)| ∧
      |val (crT nf W x).2| ≤ |l10p1 (val x)| / 2 ^ 11 ∧
      1 / 2 ^ 56 ≤ |l10p1 (val x)| ∧ |l10p1 (val x)| ≤ 400 := by
  unfold crT
  rw [sp64_absW]
  have hF0 := abs_nonneg (l10p1 (val x))
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e10000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have k1 := (word_cmp hx (by norm_num)).1 hs
    rw [wa_30'] at k1
    obtain ⟨f1, f2, e, t⟩ := smallT_spec nf hx (le_trans (by norm_num) k0) k1.le
    obtain ⟨b1, b2⟩ := l10p1_small k1.le
    refine ⟨f1, f2, e.trans ?_, t.trans ?_, ?_, ?_⟩
    · rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) hF0
    · exact div_le_div_of_nonneg_left hF0 (by norm_num) (by norm_num)
    · linarith only [b1, k0]
    · linarith only [b2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    have k1 := word_ge hx (by norm_num) hs
    rw [wa_30'] at k1
    have k3 := sp64_fin_lt hx
    obtain ⟨-, g⟩ := dom_of_word k2 (by omega)
    obtain ⟨f1, f2, e, t, l, u⟩ := mainT_spec nf hI hx g k1 (by omega)
    exact ⟨f1, f2, e, t, le_trans (by norm_num) l, u.trans (by norm_num)⟩

/-- **The model rounds correctly** on finite `x > -1`. -/
theorem crF_correct (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {accP accN accS accSub accT : BitVec 64 → Binary64}
    (hP : LgpAccSpec accP) (hN : LgpNAccSpec accN) (hS : LgpSAccSpec accS)
    (hSub : LgpTSAccSpec accSub) (hT : LgpTNAccSpec accT) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 < val x) :
    Fin64 (crF nf W accP accN accS accSub accT x) ∧
      val (crF nf W accP accN accS accSub accT x) = Model.roundAt fmt (l10p1 (val x)) := by
  have hb := toNatBits_lt64 x
  have hfl := sp64_fin_lt hx
  obtain ⟨s0, s1, s2, s3⟩ := val_word_sign x hx
  unfold crF
  have hz : (absW x = 0#64) ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, sp64_absW]; rfl
  rw [sp64_absW]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ca0000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    by_cases h0 : absW x = 0#64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      have hv := s3 (hz.1 h0)
      refine ⟨hx, ?_⟩
      rw [hv, show l10p1 0 = 0 by simp [l10p1]]
      exact (Model.roundAt_zero fmt).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      have hv0 : val x ≠ 0 := s2 (fun e => h0 (hz.2 e))
      by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x0030000000000000
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
        exact hSub x hx hv0 (by rw [sp64_bits]; omega)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
        exact hT x hx (by rw [sp64_bits]; omega) (by rw [sp64_bits]; omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
  have k0 := word_ge hx (by norm_num) ht
  rw [wa_53] at k0
  have hv0 : val x ≠ 0 := by intro e; rw [e, abs_zero] at k0; norm_num at k0
  have k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
    by_contra k
    have hneg := s1 (by omega)
    have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
    rw [wa_one', abs_of_nonpos hneg] at this
    linarith only [this, h1]
  rw [sp64_bits, ite_eq_left_of_eq_true _ _ (eq_true k2),
    ite_eq_left_of_eq_true _ _ (eq_true (show ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      0x7ff0000000000000 by omega))]
  by_cases hp : l1pPowT.getD (l1pPowI (bits64 x)) 0 = bits64 x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    exact l1pPow_hit hv0 hp
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
  by_cases hh : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fb0000000000000
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
    have k1 := word_ge hx (by norm_num) hh
    have k26 : 1 / 2 ^ 26 ≤ |val x| := le_trans (by unfold wordAbs; norm_num) k1
    exact hP x hx k26 (lt_of_le_of_ne (s0 (by omega)) (Ne.symm hv0))
  rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]
  obtain ⟨f1, f2, e, t, l, u⟩ := crT_spec nf hI hx k0 k2
  unfold crSel
  rw [sp64_absW, sp64_bits]
  by_cases hd : 0 < (bits64 (zivEnds (crT nf W x).1 (crT nf W x).2).1 ^^^
      bits64 (zivEnds (crT nf W x).1 (crT nf W x).2).2).toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
    by_cases h26 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h26)]
      have k1 := (word_cmp hx (by norm_num)).1 h26
      rw [wa_26] at k1
      exact hS x hx k0 k1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h26)]
    have k1 := word_ge hx (by norm_num) h26
    rw [wa_26] at k1
    by_cases hpos : ExecFloat.Binary.toNatBits x < 0x8000000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
      exact hP x hx k1 (lt_of_le_of_ne (s0 (by omega)) (Ne.symm hv0))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
      exact hN x hx k1 (lt_of_le_of_ne (s1 (by omega)) hv0) h1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
    have hx0 : bits64 (zivEnds (crT nf W x).1 (crT nf W x).2).1 ^^^
        bits64 (zivEnds (crT nf W x).1 (crT nf W x).2).2 = 0 :=
      BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
    have heq := xor_eq_zero64' hx0
    have heq' : (zivEnds (crT nf W x).1 (crT nf W x).2).1 = (zivEnds (crT nf W x).1 (crT nf W x).2).2 := by
      have := congrArg BitVec.toNat heq
      rw [sp64_bits, sp64_bits] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (zivEnds (crT nf W x).1 (crT nf W x).2).1, this,
        ExecFloat.Binary.ofNatBits_toNatBits]
    exact l1pZiv f1 f2 e t l u (by rw [heq'])

/-- The off-domain words. -/
private theorem crF_off (nf : Bool) (W : L64Words) (accP accN accS accSub accT : BitVec 64 → Binary64) :
    OffW (crF nf W accP accN accS accSub accT) := by
  intro x hd
  have hb := toNatBits_lt64 x
  have ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ca0000000000000 := by
    intro k; apply hd; constructor <;> omega
  unfold crF
  rw [sp64_absW, sp64_bits, ite_eq_right_of_eq_false _ _ (eq_false ht)]
  by_cases k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
  · have k2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := fun k => hd ⟨k1, k⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true k1), ite_eq_right_of_eq_false _ _ (eq_false k2),
      ite_eq_left_of_eq_true _ _ (eq_true k1)]
    by_cases k3 : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000
    · have : bits64 x = 0x7ff0000000000000#64 := by
        rw [← BitVec.toNat_inj, sp64_bits, k3]; rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true k3)]
    · have : ¬ bits64 x = 0x7ff0000000000000#64 := by
        rw [← BitVec.toNat_inj, sp64_bits]; exact k3
      rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_right_of_eq_false _ _ (eq_false k3)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false k1), ite_eq_right_of_eq_false _ _ (eq_false k1)]
    by_cases k3 : ExecFloat.Binary.toNatBits x = 0xbff0000000000000
    · have : bits64 x = 0xbff0000000000000#64 := by
        rw [← BitVec.toNat_inj, sp64_bits, k3]; rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true k3)]
    · have : ¬ bits64 x = 0xbff0000000000000#64 := by
        rw [← BitVec.toNat_inj, sp64_bits]; exact k3
      rw [ite_eq_right_of_eq_false _ _ (eq_false this), ite_eq_right_of_eq_false _ _ (eq_false k3)]

/-- **`log10p1_cr` rounds correctly**, given its accurate paths' promises. -/
theorem crFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {accP accN accS accSub accT : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF accSubF accTF : BitVec 64 → Binary64}
    (hPi : AccIR64 accP accPF) (hNi : AccIR64 accN accNF) (hSi : AccIR64 accS accSF)
    (hSubi : AccIR64 accSub accSubF) (hTi : AccIR64 accT accTF)
    (hP : LgpAccSpec accPF) (hN : LgpNAccSpec accNF) (hS : LgpSAccSpec accSF)
    (hSub : LgpTSAccSpec accSubF) (hT : LgpTNAccSpec accTF) (name : String) :
    Log10p1Spec64CR (crFn nf W accP accN accS accSub accT name).run := by
  rw [show (crFn nf W accP accN accS accSub accT name).run = crF nf W accPF accNF accSF accSubF accTF from
    funext (crFn_run nf W hPi hNi hSi hSubi hTi name)]
  refine ⟨fun x hx h1 => crF_correct nf hI hP hN hS hSub hT hx h1,
    ends_of _ (crF_off nf W _ _ _ _ _) (fun x hx h0 => ?_)⟩
  have := sp64_zero hx h0
  unfold crF
  have hz : absW x = 0#64 := by rw [← BitVec.toNat_inj, sp64_absW, this]; rfl
  rw [sp64_absW, this, ite_eq_left_of_eq_true _ _ (eq_true (by norm_num)),
    ite_eq_left_of_eq_true _ _ (eq_true hz)]

end Mathri.Log10p1
