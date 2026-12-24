/-
The correctly rounded binary64 `pow`, with no axiom: a run that does not fail rounds `x^y` to
nearest, in the model for an accurate path that rounds correctly where it does not fail (`PcAcOK`,
`pow_cr_exact`), and for the program with the accurate path `paAccIR` and the exact path `pxIR`
(`powCR_exact`).

* `|y| < 2^64`: the core (`pcCoreW_cr`), its sign bit cleared;
* `|y| ≥ 2^64`: `1` for `x = 1`, else `+∞` or `+0` (`pd_big`);
* the shell: `powG_domD_at`, where the run reaches the core only on `(|x|, y)` (`powGF_mag`).
-/
module

public import Mathri.Pow.F64.CR.AccCall
public import Mathri.Pow.F64.CR.ExactOK
import Mathri.IR.LinNoFail
public import Mathri.Pow.F64.CR.Shell
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {nf : Bool}

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
theorem rn64_one : RN64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 1 := by
  have h := of_toRat64' (v := (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64)) (q := 1)
    (by decide +kernel)
  refine ⟨fun _ => ⟨h.1, ?_⟩, fun h' => ?_⟩
  · rw [h.2, Rat.cast_one]; simp
  · rw [abs_one, ovf64_def] at h'; norm_num at h'

set_option maxRecDepth 100000 in
theorem rn64_neg {m : BitVec 64} {r : ℝ} (hm : m.toNat < 2 ^ 63) (hr0 : r ≠ 0)
    (h : RN64 (ofW64 m) r) : RN64 (ofW64 (m ||| 0x8000000000000000#64)) (-r) := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [ofW64_or_sign hm, abs_neg] at *
    obtain ⟨hf, hv⟩ := h.1 hr
    exact ⟨neg_fin hf, by rw [val_neg hf, hv, Model.roundAt_neg_nearest]⟩
  · rw [abs_neg] at hr
    have hi := h.2 hr
    have hm' : m.toNat = ExecFloat.Binary.toNatBits (infOf64 r) := by rw [← toNatBits_ofW64, hi]
    unfold infOf64 at hm' ⊢
    rcases lt_or_gt_of_ne hr0 with hn | hp
    · rw [ite_eq_left hn] at hm'
      have : ExecFloat.Binary.toNatBits
          (ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) = 0xfff0000000000000 :=
        toNatBits_ofNatBits_lt _ (by norm_num)
      omega
    · rw [ite_eq_right (not_lt.2 hp.le)] at hm'
      rw [ite_eq_left (by linarith only [hp])]
      have : ExecFloat.Binary.toNatBits
          (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) = 0x7ff0000000000000 :=
        toNatBits_ofNatBits_lt _ (by norm_num)
      have hm2 : m = 0x7ff0000000000000#64 := BitVec.eq_of_toNat_eq (by rw [hm', this]; rfl)
      subst hm2
      decide +kernel

set_option maxRecDepth 100000 in
/-- `RN64` of `+∞` past `2^2048`. -/
private theorem rn64_huge {r : ℝ} (h : (2 : ℝ) ^ (2048 : ℝ) ≤ r) :
    RN64 (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) r := by
  refine rn64_inf (le_trans ?_ h)
  rw [ovf64_def, show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : (2 : ℝ) ^ 1024 ≤ 2 ^ 2048 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ 2 ^ 970 := by positivity
  exact le_trans (sub_le_self _ h2) h1

set_option maxRecDepth 100000 in
/-- `RN64` of `+0` below `2^-2048`. -/
private theorem rn64_tiny {r : ℝ} (h0 : 0 < r) (h : r ≤ (2 : ℝ) ^ (-2048 : ℝ)) :
    RN64 (ExecFloat.Binary.ofNatBits 0) r := by
  have hr : r = (2 : ℝ) ^ Real.logb 2 r := (Real.rpow_logb (by norm_num) (by norm_num) h0).symm
  have hX : Real.logb 2 r ≤ -1075 := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) h0 h
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith only [this]
  rw [hr]
  obtain ⟨fz, vz⟩ := zero64_spec
  have hp := Mathri.Real.two_rpow_pos (Real.logb 2 r)
  refine rn64_fin hp.le ?_ fz (by rw [roundAt_two_rpow_m1075 hX]; exact vz)
  have := two_rpow_le_m1075 hX
  have h3 : (2 : ℝ) ^ (-1075 : ℤ) < ovf64 := by rw [ovf64_def]; norm_num
  linarith only [this, h3]

set_option maxRecDepth 100000 in
/-- **The core's word rounds to nearest** unless it fails: below `2^63`, on `|x|` and finite
`y`. -/
theorem pcMagW_cr {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acW : BitVec 64 → Binary64 → BitVec 64} {acF : BitVec 64 → Binary64 → Bool}
    (hAc : PcAcOK acW acF) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hf : pcMagFails nf L E acF ax y = false) :
    (pcMagW nf L E acW ax y).toNat < 2 ^ 63 ∧
      RN64 (ofW64 (pcMagW nf L E acW ax y)) (val (ofW64 ax) ^ val y) := by
  have hr0 : 0 < val (ofW64 ax) ^ val y := Real.rpow_pos_of_pos hpos _
  have hay := ax_toNatD y
  unfold pcMagW
  unfold pcMagFails at hf
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · rw [ite_eq_left (decide_eq_true hs)] at hf ⊢
    have hyw : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x43f0000000000000 := by
      rw [hay] at hs; exact hs
    refine ⟨?_, rn64_mask hr0 (pcCoreW_cr hL hE hAc hx hpos fy hyw hf)⟩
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
    rw [hv, Real.one_rpow]; exact rn64_one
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
    exact ⟨by decide, rn64_huge (hbig1 hc)⟩
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = false := by
      by_cases ha : val (ofW64 ax) < 1
      · have : ¬ val y < 0 := fun h => hc ⟨fun _ => h, fun _ => ha⟩
        simp [ha, this]
      · have : val y < 0 := by
          by_contra h; exact hc ⟨fun h' => absurd h' ha, fun h' => absurd h' h⟩
        simp [ha, this]
    rw [ite_eq_right (by rw [e]; decide)]
    exact ⟨by decide, rn64_tiny hr0 (hbig2 hc)⟩

/-- **A run of `pow` that does not fail rounds correctly**, with no axiom. -/
private theorem pow_cr_exact {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acW : BitVec 64 → Binary64 → BitVec 64} {acF : BitVec 64 → Binary64 → Bool}
    (hAc : PcAcOK acW acF) {x y : Binary64} (hf : powGF (pcMagFails nf L E acF) x y = false)
    (hd : PowDom64 x y) : RN64 (powG (pcMagW nf L E acW) x y) (powR (val x) (val y)) := by
  obtain ⟨hxf, hyf, hx0, hdom⟩ := hd
  refine (powG_domD_at _ (fun z r => r ≠ 0 ∧ RN64 z r) ⟨one_ne_zero, rn64_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, rn64_neg hm h.1 h.2⟩)
    (fun h1 h2 h3 h4 h5 => ?_) ⟨hxf, hyf, hx0, hdom⟩).2
  obtain ⟨hm, hc⟩ := pcMagW_cr hL hE hAc h1 h2 h3 (powGF_mag hf hxf hx0 hyf h4 h5 hdom)
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-! ## The program -/

/-- The core's call computes `pcMagW`. -/
theorem pcCallIR_ok (name : String) (acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64)
    (ex : Mathri.IR.Exp [.f64, .u64] .u64) (L : Mathri.Log2.L64Words) (E : E64Words) :
    PdMagOK (fun ax y => pcCallIR nf name acc ex L E ax y)
      (pcMagW nf L E (pcAcW (fun w => ExecFloat.Binary.ofNatBits w) acc ex)) := by
  intro Γ' ax y ρ
  unfold pcCallIR
  rw [pdCall_eval, pcMagWIR_eval]

/-- The core's call fails where `pcMagFails` says. -/
theorem pcCallIR_fok (name : String) {acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64}
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Mathri.IR.Exp [.f64, .u64] .u64) (L : Mathri.Log2.L64Words) (E : E64Words) :
    PdMagFOK (fun ax y => pcCallIR nf name acc ex L E ax y)
      (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex)) := by
  intro Γ' ax y ρ
  unfold pcCallIR
  rw [pdCall_fails, pcMagWIR_fails _ hacc]

/-- The accurate path's word program never fails. -/
theorem paAccIR_nf (D : PAccData) (ρ : Mathri.IR.Env [.u64, .u64, .u64]) :
    (paAccIR D [.u64, .u64, .u64]).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  Mathri.IR.Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- **A run of the program that does not fail rounds correctly**, with no axiom: `pow`'s shell
around the core's call with an accurate path of `PaRef` and the exact path `pxIR`. -/
theorem powCR_exact {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {DL : Mathri.Log2.L64AccData}
    (hDL : Mathri.Log2.L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) (name : String) {acc : Mathri.IR.Exp [.u64, .u64, .u64] .u64}
    (href : PaRef (fun w => ExecFloat.Binary.ofNatBits w) D acc)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    {x y : Binary64}
    (hf : (powIR (fun ax y => pcCallIR nf name acc pxIR L E ax y)).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) = false)
    (hd : PowDom64 x y) :
    RN64 ((powIR (fun ax y => pcCallIR nf name acc pxIR L E ax y)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))) (powR (val x) (val y)) := by
  rw [powIR_fails (pcCallIR_fok name hacc _ L E)] at hf
  rw [powIR_eval (pcCallIR_ok name _ _ L E)]
  exact pow_cr_exact hI hE (pcAc_ok_ref _ hI hDL hD hRn hLin (fun ax y => px_ex _ ax y) href) hf hd

end Mathri.Pow
