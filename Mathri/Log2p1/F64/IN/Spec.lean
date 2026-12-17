/-
**The binary64 `log2p1_in` keeps its promise** (`lpInF_spec`, `lpInFn_spec`), with FMA or without,
under the axiom `Mathri.TMD.log2p1_in_tmd`, on the kernel data of the binary64 `log2`
(`Mathri.Log2.L64Inst`) and its accurate data (`L64AccOK`, `L64LinOK`, `lpTabOK`): `cr`'s shell on
each end (`Mathri.Log2p1.lpShell64_ends`, `lpShell64_dom`) around

* `|x| < 2^-60`: the small accurate path, a strict truncation (`accSZF_spec`; `±0` give
  `[±0, ±0]`, `accSZF_zero`);
* `|x| < 2^-25`: `cr`'s small arm (`small_fast`) within `2^-63`, and the test `|y|·2^-62 < |d|`
  (`lpInFast_encl`), else the small accurate path;
* the main arm: `x = 2^n - 1` exactly (`lp_exact`, `lp_notExact`), else `cr`'s main arm
  (`main_fast`) and the test, else the small accurate path below `2^-8` and the main accurate path
  (`accMZF_spec`) from there.

The fast path's enclosures are strict off the `2^n - 1` (`lp_strict`): the axiom keeps every
binary64 away from `log2(1 + x)`, and `|log2(1 + x)| ≥ 2^-61` there.
-/
module

public import Mathri.Log2p1.F64.IN.Fn
public import Mathri.Log2p1.Spec
public import Mathri.F64.Directed
import Mathri.Log2p1.F64.IN.Fast
import Mathri.Log2p1.F64.IN.TMD
import Mathri.Log2p1.F64.CR.FastSmall
import Mathri.Log2p1.F64.CR.FastMain
import Mathri.Log2p1.F64.Shell
import Mathri.F64.EndsZ
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wa_60' : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa_25' : wordAbs 0x3e60000000000000 = 1 / 2 ^ 25 := by unfold wordAbs; norm_num
private theorem wa_8' : wordAbs 0x3f70000000000000 = 1 / 2 ^ 8 := by unfold wordAbs; norm_num

/-- The small accurate path of `_in` on the word of `±0` is `±0`. -/
theorem accSZF_zero {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    accSZF D.C (bits64 x) = x := by
  have hz := sp64_zero hx h0
  have hb := toNatBits_lt64 x
  have hpre : LpSPre D.C (bits64 x).toNat := by
    rw [sp64_bits]; exact lpSPreZ_of hD hL hx (by rw [h0, abs_zero]; norm_num)
  have e : lpAccSZ D.C (ExecFloat.Binary.toNatBits x) = ExecFloat.Binary.toNatBits x := by
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63)
      with h | h <;> rw [h] <;> simp [lpAccSZ, lpSubZ]
  unfold accSZF
  rw [accSZIR_eval _ _ (Lin.word_cons_zero _ _) hpre (by rw [sp64_bits, e]; exact hb), sp64_bits, e,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- **An enclosure of `log2(1 + x)` is strict** off the `2^n - 1`, where `|log2(1 + x)| ≥ 2^-61`. -/
private theorem lp_strict {lo hi x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) (hE : Encl lo hi (log2p1R (val x)))
    (hY : 1 / 2 ^ 61 ≤ |log2p1R (val x)|) : EnclX lo hi (log2p1R (val x)) := by
  refine enclX_of_ne hE (fun z hz e => ?_) ?_
  · have := Mathri.TMD.log2p1_in_tmd x hx h1 hne z hz
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by unfold Mathri.TMD.log2p1B; positivity))
  · exact le_trans (by norm_num) hY

/-- **The small arm encloses strictly**, `2^-60 ≤ |x| < 2^-25`. -/
private theorem small_in (nf : Bool) {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 60 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 25) :
    EnclX (lpEnds (lpInSmall nf D.C) x).1 (lpEnds (lpInSmall nf D.C) x).2 (log2p1R (val x)) := by
  obtain ⟨fh, fl, hy, hl, hlow, hhi⟩ := small_fast nf hx h0 h1
  have hx0 : val x ≠ 0 := by
    intro h; rw [h, abs_zero] at h0; norm_num at h0
  have h8 : |val x| < 1 / 2 ^ 8 := by linarith only [h1]
  have hxl : -1 < val x := by linarith only [(abs_lt.1 h8).1]
  unfold lpEnds lpInSmall
  dsimp only
  split_ifs with ht
  · exact lp_strict hx hxl (lp_ne_small hx0 h8)
      (lpInFast_encl fh fl (K := 1 / 2 ^ 63) (by norm_num) hy hl hlow hhi ht) hlow
  · exact enclX_trunc (accSZF_spec hD hL hx hx0 h8)

/-- **The main arm encloses strictly**, `|x| ≥ 2^-25`. -/
private theorem main_in (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h25 : 1 / 2 ^ 25 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    EnclX (lpEnds (lpInMain nf W D) x).1 (lpEnds (lpInMain nf W D) x).2 (log2p1R (val x)) := by
  have hxl : -1 < val x := by linarith only [h1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]
  unfold lpEnds lpInMain
  dsimp only
  by_cases hE : (lpExactW x).toNat < (1#64).toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hE), endsSF_zero]
    obtain ⟨fc, vc⟩ := lp_exact hx h1 hn hE
    rw [← vc]; exact enclX_self fc
  rw [ite_eq_right_of_eq_false _ _ (eq_false hE)]
  have hne := lp_notExact hx h1 hn hE
  obtain ⟨fh, fl, hy, hl, hlow, hhi⟩ := main_fast nf (l64KerN_main nf hI) hx h1 h25 hn
  generalize (if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
    else d64 wZero64) = T' at fl hy hl ⊢
  split_ifs with ht ha
  · exact lp_strict hx hxl hne
      (lpInFast_encl fh fl (K := 1 / 2 ^ 63) (by norm_num) hy hl hlow hhi ht) hlow
  · rw [sp64_absW] at ha
    have k := (word_cmp hx (by norm_num)).1 ha
    rw [wa_8'] at k
    have hx0 : val x ≠ 0 := by
      intro h; rw [h, abs_zero] at h25; norm_num at h25
    exact enclX_trunc (accSZF_spec hD hL hx hx0 k)
  · rw [sp64_absW] at ha
    have k := word_ge hx (by norm_num) ha
    rw [wa_8'] at k
    exact enclX_trunc (accMZF_spec hI hD hL hTab hx h1 k hne)

/-- The shell, on a finite `x > -1`: the tiny arm below `2^-60`, else the rest. -/
private theorem lpShell64_fin {sm mn : Binary64 → Binary64} {x : Binary64} (hx : Fin64 x)
    (h1 : -1 < val x) (h0 : val x ≠ 0) :
    lpShell64 0x3c30000000000000 sm mn x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then sm x else mn x :=
  lpShell64_dom (Q := fun x y => y =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then sm x else mn x)
    (by norm_num) (by norm_num) (fun x _ _ _ hs => (ite_eq_left_of_eq_true _ _ (eq_true hs)).symm)
    (fun x _ _ hs => (ite_eq_right_of_eq_false _ _ (eq_false (by omega))).symm) hx h1 h0

/-- **`log2p1_in` keeps its promise** (axiom `Mathri.TMD.log2p1_in_tmd`), with FMA or without. -/
theorem lpInF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true) :
    Log2p1Spec64In (lpInF nf W D) := by
  have hz0 : ∀ x, Fin64 x → val x = 0 → lpEnds (lpInTiny D.C) x = (x, x) := by
    intro x hx h0
    unfold lpEnds lpInTiny withBits
    dsimp only
    rw [accSZF_zero hD hL hx h0]
    exact endsSF_zero_mag x (BitVec.eq_of_toNat_eq (by
      rw [and_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), sp64_zero hx h0]; rfl))
  obtain ⟨A1, A2, A3, A4, A5, A6⟩ := lpShell64_ends (wt := 0x3c30000000000000) (sm := fun x => (lpEnds (lpInTiny D.C) x).1)
    (mn := fun x => (lpEnds (lpInMn nf W D) x).1) (by norm_num) (by norm_num)
    (fun x hx h0 => by rw [hz0 x hx h0])
  obtain ⟨B1, B2, B3, B4, B5, B6⟩ := lpShell64_ends (wt := 0x3c30000000000000) (sm := fun x => (lpEnds (lpInTiny D.C) x).2)
    (mn := fun x => (lpEnds (lpInMn nf W D) x).2) (by norm_num) (by norm_num)
    (fun x hx h0 => by rw [hz0 x hx h0])
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_,
    fun x hn => ⟨A4 x hn, B4 x hn⟩, ?_, A6, B6⟩
  · unfold lpInF
    dsimp only
    rw [lpShell64_fin hx h1 h0, lpShell64_fin hx h1 h0]
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
      have k := (word_cmp hx (by norm_num)).1 hs
      rw [wa_60'] at k
      exact enclX_trunc (accSZF_spec hD hL hx h0 (by linarith only [k]))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
    have k0 := word_ge hx (c := 0x3c30000000000000) (by norm_num) hs
    rw [wa_60'] at k0
    obtain ⟨-, s1, -, -⟩ := val_word_sign x hx
    have k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
      have := toNatBits_lt64 x
      by_contra k
      have hneg := s1 (by omega)
      have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
      rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num,
        abs_of_nonpos hneg] at this
      linarith only [this, h1]
    have h1' := (lp64_dom_of_word k1 (by have := sp64_fin_lt hx; omega)).2
    unfold lpEnds lpInMn
    by_cases ht : (absW x).toNat < 0x3e60000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [sp64_absW] at ht
      have k2 := (word_cmp hx (by norm_num)).1 ht
      rw [wa_25'] at k2
      exact small_in nf hD hL hx k0 k2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      rw [sp64_absW] at ht
      have k2 := word_ge hx (by norm_num) ht
      rw [wa_25'] at k2
      exact main_in nf hI hD hL hTab hx h1' k2 (by omega)
  · exact Prod.ext (A1 x hx h0) (B1 x hx h0)
  · unfold lpInF; rw [A2 x hx h1, B2 x hx h1]
  · exact ⟨A3 x hx h1, B3 x hx h1⟩
  · unfold lpInF; rw [A5, B5]

/-- **Strict on the whole domain** `x > -1`, `±0` included (`[x, x]`), for the directed modes
(`Mathri.Dir64`). -/
theorem log2p1In_strict {f : Binary64 → Binary64 × Binary64} (h : Log2p1Spec64In f) {x : Binary64}
    (hx : Fin64 x) (h1 : -1 < val x) : EnclX (f x).1 (f x).2 (log2p1R (val x)) := by
  by_cases h0 : val x = 0
  · rw [h.2.1 x hx h0]
    have e : log2p1R (val x) = val x := by rw [h0, log2p1R, add_zero, Real.logb_one]
    rw [e]; exact enclX_self hx
  · exact h.1 x hx h1 h0

/-- **`log2p1_in` as a program keeps its promise.** -/
theorem lpInFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true) (name : String) :
    Log2p1Spec64In (lpInFn nf W D name).run := by
  rw [show (lpInFn nf W D name).run = lpInF nf W D from funext (lpInFn_run nf W D name)]
  exact lpInF_spec nf hI hD hL hTab

end Mathri.Log2p1
