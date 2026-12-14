/-
The binary64 powers within an ulp: the core's word (`pdMagW`) is below `2^63` and within an ulp
of `|x|^y`, or `+∞` past the largest finite value (`pdMagW_p0`): `pdMag_spec` below `|y| = 2^64`,
`pd_big` from it up. The shells then keep `pow`'s and `powr`'s promises (`pow_p0`, `powr_p0`), and
the programs compute the models (`pdMagWIR_eval`).
-/
module

import Mathri.Pow.F64.Big
public import Mathri.Pow.F64.ShellR
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E64Words E64Inst e64KerIR_eval)
open Mathri.Log2 (L64Words L64Inst l64KerIR_eval)
open Mathri.IR

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## Words -/

theorem word64_ofW64 (w : BitVec 64) : word64 (ofW64 w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, toNatBits_ofNatBits_lt _ w.isLt, Nat.mod_eq_of_lt w.isLt]

private theorem word64_ofW64' (w : BitVec 64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w.toNat : Binary64)) = w :=
  word64_ofW64 w

theorem ofW64_word64 (z : Binary64) : ofW64 (word64 z) = z := by
  show ExecFloat.Binary.ofNatBits (word64 z).toNat = z
  rw [ux_toNatD, ExecFloat.Binary.ofNatBits_toNatBits]

theorem toNatBits_ofW64 (m : BitVec 64) : ExecFloat.Binary.toNatBits (ofW64 m) = m.toNat :=
  toNatBits_ofNatBits_lt _ m.isLt

/-- Setting the sign bit of a word below `2^63` negates. -/
theorem ofW64_or_sign {m : BitVec 64} (hm : m.toNat < 2 ^ 63) :
    ofW64 (m ||| 0x8000000000000000#64) = -ofW64 m := by
  have hm' : m < 0x8000000000000000#64 := by rw [BitVec.lt_def]; exact hm
  have e : m ||| 0x8000000000000000#64 = m ^^^ 0x8000000000000000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_xor, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases h : i = 63
    · subst h; rw [Nat.testBit_lt_two_pow hm]; rfl
    · have : decide (63 = i) = false := by simp; omega
      rw [this, Bool.or_false, Bool.xor_false]
  rw [e, ← Mathri.F64.sp64_xor_neg, show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 m)) = m
    from word64_ofW64 m]

private theorem ulp64_neg (v : ℝ) : ulp (-v) = ulp v := by
  unfold ulp Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

set_option maxRecDepth 100000 in
theorem close64_one : Close64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1 0 := by
  have h := of_toRat64' (v := (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)) (q := 1)
    (by decide +kernel)
  refine Or.inl ⟨h.1, ?_⟩
  rw [h.2, Rat.cast_one, sub_self, abs_zero]
  exact mul_nonneg (by positivity) (le_trans (two_zpow_pos _).le (ulp64_ge_min _))

theorem close64_neg {m : BitVec 64} {r : ℝ} {p : ℤ} (hm : m.toNat < 2 ^ 63) (hr0 : r ≠ 0)
    (h : Close64 (ofW64 m) r p) : Close64 (ofW64 (m ||| 0x8000000000000000#64)) (-r) p := by
  rw [ofW64_or_sign hm]
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨neg_fin hf, ?_⟩
    rw [val_neg hf, ulp64_neg, show -val (ofW64 m) - -r = -(val (ofW64 m) - r) by ring, abs_neg]
    exact hb
  · have hr : 0 < r := by
      rcases lt_or_gt_of_ne hr0 with h | h
      · exfalso
        have := congrArg ExecFloat.Binary.toNatBits hi
        rw [toNatBits_ofW64] at this
        unfold infOf64 at this
        rw [ite_eq_left h] at this
        have : ExecFloat.Binary.toNatBits
            (ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) = 0xfff0000000000000 :=
          toNatBits_ofNatBits_lt _ (by norm_num)
        omega
      · exact h
    refine Or.inr ⟨?_, by rw [abs_neg, ulp64_neg]; exact hb⟩
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith)]
    rw [← Mathri.F64.sp64_xor_neg, toNatBits_ofNatBits_lt _ (by norm_num)]
    rfl

/-! ## The core's word -/

set_option maxRecDepth 100000 in
/-- The word model is the core's. -/
private theorem pdMagWord_eq (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    ofW64 (pdMagWord nf L E ax y) = pdMag nf L E ax y := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pdMagWord pdMag pdScale pdW pdY pdFl pdTl pdTh pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]


/-- `|z|` keeps `Close64` to a positive value. -/
theorem close64_abs {z : Binary64} {r : ℝ} (hr : 0 < r) (h : Close64 z r 0) :
    Close64 (ofW64 (word64 z &&& 0x7fffffffffffffff#64)) r 0 := by
  rw [ofW64_ax]
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨abs_fin hf, ?_⟩
    rw [val_abs hf]
    refine le_trans ?_ hb
    have := abs_abs_sub_abs_le_abs_sub (val z) r
    rwa [abs_of_pos hr] at this
  · refine Or.inr ⟨?_, hb⟩
    rw [hi]
    unfold infOf64
    rw [ite_eq_right (not_lt.2 hr.le)]
    apply Configured.Family.toModel_injective
    decide

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within an ulp of `|x|^y`, or `+∞` past the largest
finite value. -/
private theorem pdMagW_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) :
    (pdMagW nf L E ax y).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pdMagW nf L E ax y)) (val (ofW64 ax) ^ val y) 0 := by
  have hr0 : 0 < val (ofW64 ax) ^ val y := Real.rpow_pos_of_pos hpos _
  have hay := ax_toNatD y
  unfold pdMagW
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · rw [ite_eq_left (decide_eq_true hs)]
    have hy : |val y| ≤ 2 ^ 64 := by
      rw [hay] at hs
      have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hs
      have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
      rw [h2] at h1; exact h1.le
    have hc := close64_abs hr0 (pdMag_spec (nf := nf) hL hE hx hpos fy hy)
    rw [← pdMagWord_eq, word64_ofW64] at hc
    refine ⟨?_, hc⟩
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [ite_eq_right (by simp only [hs, decide_false, Bool.false_eq_true, not_false_eq_true])]
  have hy : 2 ^ 64 ≤ |val y| := by
    rw [hay] at hs
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rcases Nat.lt_or_eq_of_le (not_lt.1 hs) with h | h
    · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.2 h); rw [h2] at this
      exact this.le
    · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.1 h.symm); rw [h2] at this
      exact this.ge
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  by_cases h1 : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true h1)]
    have hv : val (ofW64 ax) = 1 := by
      rw [h1]; exact (of_toRat64' (q := 1) (by decide +kernel)).2.trans (by norm_num)
    refine ⟨by decide, ?_⟩
    rw [hv, Real.one_rpow]; exact close64_one
  rw [ite_eq_right (by simp only [h1, decide_false, Bool.false_eq_true, not_false_eq_true])]
  have hne : val (ofW64 ax) ≠ 1 := by
    intro hv
    have hw := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2
    have h2 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [hxw, Nat.mod_eq_of_lt hax63, h2] at hw
    rcases lt_trichotomy ax.toNat 0x3ff0000000000000 with h | h | h
    · have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1
      rw [hxw, Nat.mod_eq_of_lt hax63, h2, hv, abs_one] at this; exact lt_irrefl _ (this h)
    · exact h1 (BitVec.eq_of_toNat_eq h)
    · have := hw.2 h; rw [hv, abs_one] at this; exact lt_irrefl _ this
  -- `|x| < 1` from the word
  have hlt : ax.toNat < 0x3ff0000000000000 ↔ val (ofW64 ax) < 1 := by
    obtain ⟨w1, -, w3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    have h2 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [hxw, Nat.mod_eq_of_lt hax63, h2, abs_of_pos hpos] at w1 w3
    constructor
    · exact w1
    · intro h; by_contra h'; push Not at h'
      rcases Nat.lt_or_eq_of_le h' with h'' | h''
      · linarith only [w3 h'', h]
      · exact h1 (BitVec.eq_of_toNat_eq h''.symm)
  have hyn : (0x7fffffffffffffff < (word64 y).toNat) ↔ val y < 0 := by
    rw [ux_toNatD]
    have hw := toNatBits_lt64 y
    obtain ⟨s0, s1, s2, -⟩ := val_word_sign y fy
    have hy0 : val y ≠ 0 := by intro h; rw [h, abs_zero] at hy; norm_num at hy
    have hnz := s2 (fun h => hy0 ((val_word_sign y fy).2.2.2 h))
    constructor
    · intro h; exact lt_of_le_of_ne (s1 (by omega)) hnz
    · intro h; by_contra h'; push Not at h'; linarith only [s0 (by omega), h]
  obtain ⟨hbig1, hbig2⟩ := pd_big (onGrid_val hx) hpos hne hy
  have dA : decide (ax.toNat < (0x3ff0000000000000#64).toNat) = decide (val (ofW64 ax) < 1) :=
    decide_eq_decide.2 hlt
  have dY : decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) = decide (val y < 0) :=
    decide_eq_decide.2 hyn
  rw [dA, dY]
  by_cases hc : (val (ofW64 ax) < 1 ↔ val y < 0)
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = true := by
      by_cases ha : val (ofW64 ax) < 1
      · simp [ha, hc.1 ha]
      · have : ¬ val y < 0 := fun h => ha (hc.2 h)
        simp [ha, this]
    rw [ite_eq_left e]
    refine ⟨by decide, close64_inf (le_trans ?_ (hbig1 hc))⟩
    exact Mathri.Real.two_rpow_le (by norm_num)
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = false := by
      by_cases ha : val (ofW64 ax) < 1
      · have : ¬ val y < 0 := fun h => hc ⟨fun _ => h, fun _ => ha⟩
        simp [ha, this]
      · have : val y < 0 := by
          by_contra h; exact hc ⟨fun h' => absurd h' ha, fun h' => absurd h' h⟩
        simp [ha, this]
    rw [ite_eq_right (by rw [e]; decide)]
    refine ⟨by decide, close64_zero hr0 (le_trans (hbig2 hc) ?_)⟩
    exact Mathri.Real.two_rpow_le (by norm_num)

/-! ## The functions -/

/-- **`pow` within an ulp**, with no axiom. -/
theorem pow_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    PowSpec64 (powG (pdMagW nf L E)) 0 := by
  refine ⟨fun x y hd => ?_, powG_endsD _⟩
  refine (powG_domD _ (fun z r => r ≠ 0 ∧ Close64 z r 0) ⟨one_ne_zero, close64_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 _ => ?_) hd).2
  obtain ⟨hm, hc⟩ := pdMagW_p0 hL hE h1 h2 h3
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-- **`powr` within an ulp**, with no axiom. -/
theorem powr_p0 {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) :
    PowrSpec64 (powrG (pdMagW nf L E)) 0 :=
  ⟨fun _ _ hd => powrG_domD _ (fun z r => Close64 z r 0) close64_one
    (fun _ _ h1 h2 h3 _ => (pdMagW_p0 hL hE h1 h2 h3).2) hd, powrG_endsD _⟩

/-! ## The programs -/

set_option maxRecDepth 100000 in
private theorem pdMagIR_eval (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pdMagIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ax .nil)) =
      pdMagWord nf L E ax y := by
  simp only [pdMagIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdEKIR_eval, ite_self, pdTPIR_eval, pdMAIR_eval]
  rfl

private theorem pdMagWIR_eval (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) :
    (pdMagWIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ax .nil)) =
      pdMagW nf L E ax y := by
  simp only [pdMagWIR, Exp.evalP, Env.get, pdMagIR_eval]
  rfl

theorem pdCallIR_ok (name : String) (L : L64Words) (E : E64Words) :
    PdMagOK (fun ax y => pdCallIR nf name L E ax y) (pdMagW nf L E) := by
  intro Γ' ax y ρ
  unfold pdCallIR
  rw [pdCall_eval, pdMagWIR_eval]

end Mathri.Pow
