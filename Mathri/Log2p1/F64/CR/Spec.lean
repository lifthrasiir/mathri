/-
**The binary64 `log2p1_cr` is correctly rounded** (`lpCRF_cr`), with FMA or without, under the
axiom `Mathri.TMD.log2p1_tmd`, on the kernel data of the binary64 `log2`
(`Mathri.Log2.L64Inst`) and its accurate data (`L64AccOK`, `L64LinOK`, and `lpTabOK`): the shell
(`Mathri.Log2p1.lpShell64_ends`, `lpShell64_dom`) around

* `|x| < 2^-60`: the small accurate path (`accSIR_spec`; `±0` give `±0`, `accSF_zero`);
* `|x| < 2^-25`: the small arm (`small_fast`) and Ziv's test (`lp_ziv`), else the small accurate
  path;
* the main arm (`main_fast`) and Ziv's test, else the small accurate path below `2^-8` and the main
  accurate path (`accMIR_spec`) from there.
-/
module

public import Mathri.Log2p1.F64.CR.Fn
public import Mathri.Log2p1.F64.CR.AccMain
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F64.CR.FastSmall
import Mathri.Log2p1.F64.CR.FastMain
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_60 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa_25 : wordAbs 0x3e60000000000000 = 1 / 2 ^ 25 := by unfold wordAbs; norm_num
private theorem wa_8 : wordAbs 0x3f70000000000000 = 1 / 2 ^ 8 := by unfold wordAbs; norm_num

/-- The small accurate path on the word of a finite nonzero `|x| < 2^-8` is `RN(log2(1 + x))`. -/
theorem accSF_spec {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (h8 : |val x| < 1 / 2 ^ 8) :
    Fin64 (accSF D.C (bits64 x)) ∧ val (accSF D.C (bits64 x)) = Model.roundAt fmt (log2p1R (val x)) := by
  unfold accSF
  exact accSIR_spec (fun w => ExecFloat.Binary.ofNatBits w) hD hL (Γ := [.u64])
    (Env.cons (t := .u64) (bits64 x) Env.nil) hx h0 h8 (Lin.word_cons_zero _ _)

/-- The small accurate path on the word of `±0` is `±0`. -/
theorem accSF_zero {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    accSF D.C (bits64 x) = x := by
  have hz := sp64_zero hx h0
  have hb := toNatBits_lt64 x
  have hpre : LpSPre D.C (bits64 x).toNat := by
    rw [sp64_bits]; exact lpSPre_of hD hL hx (by rw [h0, abs_zero]; norm_num)
  unfold accSF
  rw [accSIR_eval _ _ (Lin.word_cons_zero _ _) hpre, sp64_bits]
  have e : lpAccS D.C (ExecFloat.Binary.toNatBits x) = ExecFloat.Binary.toNatBits x := by
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63)
      with h | h <;> rw [h] <;> simp [lpAccS, lpSub]
  rw [e, Nat.mod_eq_of_lt hb, ExecFloat.Binary.ofNatBits_toNatBits]

/-- The main accurate path on the words of `T` and `X` is `RN(log2(1 + x))`. -/
theorem accMF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h8 : 1 / 2 ^ 8 ≤ |val x|) :
    Fin64 (accMF D (bits64 (Mathri.Log1p.log1pT x).2) (bits64 (Mathri.Log1p.log1pT x).1)) ∧
      val (accMF D (bits64 (Mathri.Log1p.log1pT x).2) (bits64 (Mathri.Log1p.log1pT x).1)) =
        Model.roundAt fmt (log2p1R (val x)) := by
  unfold accMF
  exact accMIR_spec (fun w => ExecFloat.Binary.ofNatBits w) hI hD hL hTab (Γ := [.u64, .u64])
    (Env.cons (t := .u64) (bits64 (Mathri.Log1p.log1pT x).1)
      (Env.cons (t := .u64) (bits64 (Mathri.Log1p.log1pT x).2) Env.nil))
    hx h1 h8 (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])

/-- Ziv's test passed: both roundings are the same binary64. -/
private theorem ziv_eq {h l E : Binary64}
    (hb : ¬ 0 < (bits64 (h + (l - h * E)) ^^^ bits64 (h + (l + h * E))).toNat) :
    h + (l - h * E) = h + (l + h * E) := by
  push Not at hb
  have hx : (bits64 (h + (l - h * E)) ^^^ bits64 (h + (l + h * E))) = 0 :=
    BitVec.eq_of_toNat_eq (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  have h1 := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 hx)
  rw [sp64_bits, sp64_bits] at h1
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (h + (l - h * E)), h1,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The small arm with its test is correctly rounded**, `2^-60 ≤ |x| < 2^-25`. -/
private theorem small_cr (nf : Bool) {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 25) :
    Fin64 (lpCRSmall nf D.C x) ∧
      val (lpCRSmall nf D.C x) = Model.roundAt fmt (log2p1R (val x)) := by
  obtain ⟨fh, fl, hy, hl, hlow, hhi⟩ := small_fast nf hx h0 h1
  obtain ⟨fE, vE⟩ := e62_spec
  have hx0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at h0; norm_num at h0
  unfold lpCRSmall
  dsimp only
  split_ifs with hb
  · exact accSF_spec hD hL hx hx0 (by linarith only [h1])
  · exact lp_ziv fh fl fE vE hy hl hlow hhi (by rw [ziv_eq hb])

/-- **The main arm with its test is correctly rounded**, `|x| ≥ 2^-25`. -/
private theorem main_cr (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h25 : 1 / 2 ^ 25 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (lpCRMain nf W D x) ∧
      val (lpCRMain nf W D x) = Model.roundAt fmt (log2p1R (val x)) := by
  obtain ⟨fh, fl, hy, hl, hlow, hhi⟩ := main_fast nf (l64KerN_main nf hI) hx h1 h25 hn
  obtain ⟨fE, vE⟩ := e62_spec
  have hx0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at h25; norm_num at h25
  unfold lpCRMain
  dsimp only
  generalize (if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
    else d64 wZero64) = T' at fl hy hl ⊢
  split_ifs with hb ha
  · rw [sp64_absW] at ha
    have k := (word_cmp hx (by norm_num)).1 ha
    rw [wa_8] at k
    exact accSF_spec hD hL hx hx0 k
  · rw [sp64_absW] at ha
    have k := word_ge hx (by norm_num) ha
    rw [wa_8] at k
    exact accMF_spec hI hD hL hTab hx h1 k
  · exact lp_ziv fh fl fE vE hy hl hlow hhi (by rw [ziv_eq hb])

/-- **`log2p1_cr` is correctly rounded** (axiom `Mathri.TMD.log2p1_tmd`), with FMA or without. -/
theorem lpCRF_cr (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true) :
    Log2p1Spec64CR (lpCRF nf W D) := by
  have hz : ∀ x, Fin64 x → val x = 0 → (fun x => accSF D.C (bits64 x)) x = x :=
    fun x hx h0 => accSF_zero hD hL hx h0
  refine ⟨fun x hx h1 h0 => ?_, lpShell64_ends (by norm_num) (by norm_num) hz⟩
  refine lpShell64_dom
    (Q := fun x y => Fin64 y ∧ val y = Model.roundAt fmt (log2p1R (val x)))
    (by norm_num) (by norm_num) (fun x hx _ h0 hs => ?_) (fun x hx h1 hs => ?_) hx h1 h0
  · have k := (word_cmp hx (by norm_num)).1 hs
    rw [wa_60] at k
    exact accSF_spec hD hL hx h0 (by linarith only [k])
  · have k0 := word_ge hx (c := 0x3c30000000000000) (by norm_num) (by omega)
    rw [wa_60] at k0
    unfold lpCRMn
    by_cases ht : (absW x).toNat < 0x3e60000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [sp64_absW] at ht
      have k1 := (word_cmp hx (by norm_num)).1 ht
      rw [wa_25] at k1
      exact small_cr nf hD hL hx k0 k1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      rw [sp64_absW] at ht
      have k1 := word_ge hx (by norm_num) ht
      rw [wa_25] at k1
      exact main_cr nf hI hD hL hTab hx h1 k1 (by omega)

end Mathri.Log2p1
