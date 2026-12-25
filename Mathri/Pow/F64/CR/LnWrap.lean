/-
**`pow_cr` and `powr_cr` with FMA on the natural-logarithm fast path.**

`pzFastIR` runs `pow_p0`'s `pfT` on `pq64FastW` (positive normal `x ≠ 1`, `2^-70 ≤ |y| < 2^64`) and
`|th| < 1012`, then Ziv's test `pzE`: when its two roundings agree, their value is `RN(|x|^y)`
(`pzE_spec`). Otherwise it calls a correctly rounded program `slowBody`, cold.

* `pz_ends`, `pz_endsR`: the special values are `slowBody`'s, which the fast path never meets;
* `pzPowCR`, `pzPowrCR`: a `CertifiedPowCR` (`CertifiedPowrCR`) around one for `slowBody`. A run on
  the fast path does not fail, and is correctly rounded with no axiom.
-/
module

public import Mathri.Pow.F64.CR.LnFn
public import Mathri.Pow.F64.FastWrap
public import Mathri.Pow.F64.P0.LnWrap
public import Mathri.Exp2.F64.P0.Kernel
public import Mathri.Pow.Spec
import Mathri.Pow.F64.CR.LnRel
import Mathri.Pow.F64.CR.LnZiv
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.P0.Spec
import Mathri.Exp2.F64.P1.Spec
import Mathri.Real.Exp2
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Ln (pfT pfTIR pfThOK pfLnIR_eval)
open Mathri.Log2 (L64Words L64Inst l64OrdOK)
open Mathri.Exp2 (E64Words P0FastInst wP1 p1_cond)

set_option exponentiation.threshold 2000

/-- **`pow_cr` and `powr_cr` with FMA**: on `pq64FastW` and `|th| < 1012`, the low end of Ziv's
test when both ends agree; otherwise a cold call of `slowBody`. -/
def pzFastIR (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "Fast path of correctly rounded pow and powr, for normal x > 0, x != 1 and") <|
  .note (.rem "2^-70 <= |y| < 2^64; everything else goes to the slow function") <|
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [y, x]; [x, y, x]
    (.let_ "" (v# 1)
    (.note (.rem "th + tl ~ y log2(x)") <| .unpack (names := ["th", "tl"]) (pfTIR L)
    -- [tl, th, x, y, x]
    (.note (.rem "Only where |th| < 1012: no overflow or subnormal result") <|
     .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wP1))
      (.unpack (names := ["lo", "hi"]) (.let_ "" (v# 1) (pzEIR T))
        -- [hi, lo, tl, th, x, y, x]
        (.note (.rem "The two ends agree: that is the correctly rounded x^y") <|
         .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
          (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
            (.tcons (v# 4) (.tcons (v# 5) .tnil)))))
      (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
        (.tcons (v# 4) (.tcons (v# 3) .tnil))))))
    (.call (ps := [.f64, .f64]) (params := ["x", "y"]) slowName .cold slowBody
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- What `pzFastIR` computes, around `slow`. -/
def pzRun (L : L64Words) (T : List (BitVec 64)) (slow : Binary64 → Binary64 → Binary64)
    (x y : Binary64) : Binary64 :=
  if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then
    if pfThOK (pfT L x y).1 then
      if decide (word64 (pzE T (pfT L x y).1 (pfT L x y).2).1 =
          word64 (pzE T (pfT L x y).1 (pfT L x y).2).2)
      then (pzE T (pfT L x y).1 (pfT L x y).2).1 else slow x y
    else slow x y
  else slow x y

/-- Whether a run of `pzFastIR` fails: only in `slow`. -/
def pzFails (L : L64Words) (T : List (BitVec 64)) (slow : Binary64 → Binary64 → Bool)
    (x y : Binary64) : Bool :=
  if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then
    if pfThOK (pfT L x y).1 then
      if decide (word64 (pzE T (pfT L x y).1 (pfT L x y).2).1 =
          word64 (pzE T (pfT L x y).1 (pfT L x y).2).2)
      then false else slow x y
    else slow x y
  else slow x y

/-! ## The program -/

set_option maxRecDepth 100000 in
private theorem pfTIR_eval (W : L64Words) {Γ : List Ty} (x y : Binary64) (ρ : Env Γ) :
    (pfTIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons y ρ)) =
      ((pfT W x y).1, (pfT W x y).2, ()) := by
  simp only [pfTIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pfLnIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem pzFastIR_eval (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.f64, .f64] .f64) (x y : Binary64) :
    (pzFastIR L T slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      pzRun L T (fun x y => slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil))) x y := by
  simp only [pzFastIR, pzRun, pfThOK, pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    pfTIR_eval, pzEIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem pzFastIR_fails (L : L64Words) (T : List (BitVec 64)) (slowName : String)
    (slowBody : Exp [.f64, .f64] .f64) (x y : Binary64) :
    (pzFastIR L T slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      pzFails L T (fun x y => slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil))) x y := by
  have h1 : ∀ ρ : Env [.f64, .f64, .f64],
      (pfTIR L).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
    Exp.failsP_of_hasFail _ _ rfl
  have h2 : ∀ ρ : Env [.f64, .f64, .f64, .f64, .f64, .f64],
      (pzEIR T).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
    Exp.failsP_of_hasFail _ _ rfl
  simp only [pzFastIR, pzFails, pfThOK, pq64FastIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, pfTIR_eval, pzEIR_eval, h1, h2, Bool.false_or, Bool.or_false, ite_self]
  rfl

/-! ## The fast path -/

theorem pz_wordAbs_min : wordAbs 0x0010000000000000 = 2 ^ (-1022 : ℤ) := by
  unfold wordAbs; norm_num

/-- Two finite normal binary64 values with the same real value are the same. -/
theorem pz_eq_of_val {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hb_norm : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits b % 2 ^ 63) (hv : val a = val b) : a = b := by
  have ha_lt := toNatBits_lt64 a
  have hb_lt := toNatBits_lt64 b
  have hvb_abs : |val b| = wordAbs (ExecFloat.Binary.toNatBits b % 2 ^ 63) := by
    rw [val_word fb hb_norm, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have hcm := word_cmp fa hb_norm
  have hmag : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits b % 2 ^ 63 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits a % 2 ^ 63)
      (ExecFloat.Binary.toNatBits b % 2 ^ 63) with h | h | h
    · exfalso; have := hcm.1 h; rw [hv, hvb_abs] at this; exact lt_irrefl _ this
    · exact h
    · exfalso; have := hcm.2.2 h; rw [hv, hvb_abs] at this; exact lt_irrefl _ this
  have ha_norm : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 := hmag ▸ hb_norm
  have hsa := sign_word fa ha_norm
  have hsb := sign_word fb hb_norm
  have hsign : ExecFloat.Binary.toNatBits a < 2 ^ 63 ↔ ExecFloat.Binary.toNatBits b < 2 ^ 63 := by
    constructor
    · intro h; by_contra hc; have h1 := hsa.1 h; have h2 := hsb.2 (by omega)
      linarith only [hv, h1, h2]
    · intro h; by_contra hc; have h1 := hsb.1 h; have h2 := hsa.2 (by omega)
      linarith only [hv, h1, h2]
  have hw : ExecFloat.Binary.toNatBits a = ExecFloat.Binary.toNatBits b := by
    by_cases hs : ExecFloat.Binary.toNatBits a < 2 ^ 63
    · have hs' := hsign.1 hs; omega
    · have hs' : ¬ ExecFloat.Binary.toNatBits b < 2 ^ 63 := mt hsign.2 hs; omega
  rw [← ofW64_word64 a, ← ofW64_word64 b, word64, word64, hw]

/-- The fast path's inputs are in `powr`'s domain. -/
theorem pz_dom {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) : PowrDom64 x y := by
  obtain ⟨hx1, hx2, -, -, hy2⟩ := pq64FastW_spec hf
  rw [ux_toNatD] at hx1 hx2
  rw [ax_toNatD] at hy2
  have hx63 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have fx : Fin64 x := fin_of_magword (by omega)
  exact ⟨fx, fin_of_magword (by omega), (sign_word fx (by omega)).1 (by omega)⟩

/-- The fast path's inputs: finite `x > 0`, `x ≠ 1`, and finite `y ≠ 0`. -/
theorem pz_fdom {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    Fin64 x ∧ 0 < val x ∧ ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 ∧ Fin64 y ∧
      val y ≠ 0 := by
  obtain ⟨fx, fy, hpos⟩ := pz_dom hf
  obtain ⟨-, -, hne, hy1, -⟩ := pq64FastW_spec hf
  refine ⟨fx, hpos, fun h => hne ?_, fy, fun h0 => ?_⟩
  · show BitVec.ofNat 64 _ = _
    rw [h]
  · have hz := word_zero fy h0
    rw [ax_toNatD] at hy1
    omega

/-- Off the fast path, `pzRun` is `slow`. -/
theorem pz_off {L : L64Words} {T : List (BitVec 64)} {slow : Binary64 → Binary64 → Binary64}
    {x y : Binary64}
    (h : Fin64 x → 0 < val x → ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 → Fin64 y →
      val y ≠ 0 → False) :
    pzRun L T slow x y = slow x y := by
  unfold pzRun
  cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64)
  · rfl
  · obtain ⟨a, b, c, d, e⟩ := pz_fdom hf
    exact (h a b c d e).elim

private theorem one_bits : ExecFloat.Binary.toNatBits
    (ExecFloat.Binary.ofNatBits pw64.one : Binary64) = 0x3ff0000000000000 :=
  toNatBits_ofNatBits_lt _ (by decide)

private theorem fin_ne {x : Binary64} (h : ExecFloat.Binary.isFinite x = false) : ¬ Fin64 x :=
  fun hf => Bool.false_ne_true (h.symm.trans hf)

/-- **`pow`'s special values** of `pzRun` are those of `slow`, which the fast path never meets. -/
theorem pz_ends {L : L64Words} {T : List (BitVec 64)} {slow : Binary64 → Binary64 → Binary64}
    (h : PowEnds64 slow) : PowEnds64 (pzRun L T slow) := by
  dsimp only [PowEnds64, PowEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun x y hy => ?_, fun y => ?_, fun x y hn hy hx => ?_, fun x y hx hny hy => ?_,
    fun x y hy hfx hx0 => ?_, fun x y hx hny hy => ?_, fun x y hfx hx hfy hy => ?_⟩
  · rw [pz_off fun _ _ _ _ h0 => h0 hy.2]; exact h1 x y hy
  · rw [pz_off fun _ _ h _ _ => h one_bits]; exact h2 y
  · rw [pz_off fun fx _ _ fy _ => hn.elim (fun h => nan_not_fin h fx) (fun h => nan_not_fin h fy)]
    exact h3 x y hn hy hx
  · rw [pz_off fun _ hp _ _ _ => hp.ne' hx.2]; exact h4 x y hx hny hy
  · rw [pz_off fun _ _ _ fy _ => fin_ne hy.1 fy]; exact h5 x y hy hfx hx0
  · rw [pz_off fun fx _ _ _ _ => fin_ne hx.1 fx]; exact h6 x y hx hny hy
  · rw [pz_off fun _ hp _ _ _ => (lt_asymm hp hx)]; exact h7 x y hfx hx hfy hy

/-- **`powr`'s special values** of `pzRun` are those of `slow`. -/
theorem pz_endsR {L : L64Words} {T : List (BitVec 64)} {slow : Binary64 → Binary64 → Binary64}
    (h : PowrEnds64 slow) : PowrEnds64 (pzRun L T slow) := by
  dsimp only [PowrEnds64, PowrEnds, PZero, PInf] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun x y hn => ?_, fun x y hny hx => ?_, fun x y hx hy => ?_, fun x y hfx hx hy => ?_,
    fun x y hx hny hy => ?_, fun x y hx hs hny hy => ?_, fun y hy => ?_, fun y hfy => ?_,
    fun x y hy hfx hx hx1 => ?_⟩
  · rw [pz_off fun fx _ _ fy _ => hn.elim (fun h => nan_not_fin h fx) (fun h => nan_not_fin h fy)]
    exact h1 x y hn
  · rw [pz_off fun fx hp _ _ _ => hx.elim (fun h => lt_asymm hp h.2) (fun h => fin_ne h.1.1 fx)]
    exact h2 x y hny hx
  · rw [pz_off fun _ _ _ _ h0 => h0 hy.2]; exact h3 x y hx hy
  · rw [pz_off fun _ _ _ _ h0 => h0 hy.2]; exact h4 x y hfx hx hy
  · rw [pz_off fun _ hp _ _ _ => hp.ne' hx.2]; exact h5 x y hx hny hy
  · rw [pz_off fun fx _ _ _ _ => fin_ne hx.1 fx]; exact h6 x y hx hs hny hy
  · rw [pz_off fun _ _ h _ _ => h one_bits]; exact h7 y hy
  · rw [pz_off fun _ _ h _ _ => h one_bits]; exact h8 y hfy
  · rw [pz_off fun _ _ _ fy _ => fin_ne hy.1 fy]; exact h9 x y hy hfx hx hx1

/-- A positive normal `x`, from its word. -/
theorem pz_x {x : Binary64} (hx1 : 0x0010000000000000 ≤ (word64 x).toNat)
    (hx2 : (word64 x).toNat < 0x7ff0000000000000) :
    Fin64 x ∧ 0 < val x ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := by
  rw [ux_toNatD] at hx1 hx2
  have hax63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  have hx63 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hax63
  have fx : Fin64 x := fin_of_magword (by omega)
  have hpos : 0 < val x := (sign_word fx (by omega)).1 hax63
  refine ⟨fx, hpos, ?_⟩
  obtain ⟨-, w2, w3⟩ := word_cmp fx (c := 0x0010000000000000) (by norm_num)
  rw [hx63, pz_wordAbs_min, abs_of_pos hpos] at w2 w3
  rcases Nat.lt_or_eq_of_le hx1 with h | h
  · exact (w3 h).le
  · exact (w2 h.symm).ge

set_option maxRecDepth 100000 in
/-- **The fast path on real facts**: when Ziv's test passes, its result is `RN(x^y)`, normal, and
`x^y` is far below the overflow threshold. -/
theorem pz_fastV {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {x y : Binary64} (fx : Fin64 x) (hpos : 0 < val x) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64)
    (ht : pfThOK (pfT L x y).1 = true)
    (he : decide (word64 (pzE T (pfT L x y).1 (pfT L x y).2).1 =
      word64 (pzE T (pfT L x y).1 (pfT L x y).2).2) = true) :
    |powR (val x) (val y)| < ovf64 ∧ Fin64 (pzE T (pfT L x y).1 (pfT L x y).2).1 ∧
      val (pzE T (pfT L x y).1 (pfT L x y).2).1 = Model.roundAt fmt (powR (val x) (val y)) ∧
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits (pzE T (pfT L x y).1 (pfT L x y).2).1 % 2 ^ 63 := by
  obtain ⟨fth, hth⟩ := p1_cond (x := (pfT L x y).1) (by
    unfold pfThOK at ht; rw [decide_eq_true_iff] at ht; exact ht)
  obtain ⟨-, ftl, hX, htl⟩ := pzT_spec hL.tab hord fx hlo fy hy
  have heq : (pzE T (pfT L x y).1 (pfT L x y).2).1 = (pzE T (pfT L x y).1 (pfT L x y).2).2 := by
    rw [← ofW64_word64 (pzE T (pfT L x y).1 (pfT L x y).2).1, of_decide_eq_true he, ofW64_word64]
  obtain ⟨fz, hz, hzlo, hX1⟩ := pzE_spec hT fth hth ftl hX htl (by rw [heq])
  have hpow : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val x)) := pd_rpow hpos
  refine ⟨?_, fz, by rw [hpow]; exact hz, ?_⟩
  · rw [hpow, abs_of_pos (Mathri.Real.two_rpow_pos _), ovf64_def]
    have h1 : (2 : ℝ) ^ (val y * Real.logb 2 (val x)) ≤ 2 ^ ((1013 : ℕ) : ℝ) :=
      Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_le.1 hX1).2])
    rw [Real.rpow_natCast] at h1
    have h2 : (2 : ℝ) ^ 1013 + 2 ^ 970 < 2 ^ 1024 := by norm_num
    linarith only [h1, h2]
  · by_contra hc
    push Not at hc
    have h1 := (word_cmp fz (c := 0x0010000000000000) (by norm_num)).1 hc
    rw [pz_wordAbs_min] at h1
    have h2 : (2 : ℝ) ^ (-1014 : ℤ) ≤ |val (pzE T (pfT L x y).1 (pfT L x y).2).1| :=
      hzlo.trans (le_abs_self _)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1014 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, h3]

set_option maxRecDepth 100000 in
/-- **The fast path**: as `pz_fastV`, on `pq64FastW`. -/
theorem pz_fast {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {x y : Binary64} (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true)
    (ht : pfThOK (pfT L x y).1 = true)
    (he : decide (word64 (pzE T (pfT L x y).1 (pfT L x y).2).1 =
      word64 (pzE T (pfT L x y).1 (pfT L x y).2).2) = true) :
    |powR (val x) (val y)| < ovf64 ∧ Fin64 (pzE T (pfT L x y).1 (pfT L x y).2).1 ∧
      val (pzE T (pfT L x y).1 (pfT L x y).2).1 = Model.roundAt fmt (powR (val x) (val y)) ∧
      2 ^ 52 ≤ ExecFloat.Binary.toNatBits (pzE T (pfT L x y).1 (pfT L x y).2).1 % 2 ^ 63 := by
  obtain ⟨-, fy, -⟩ := pz_dom hf
  obtain ⟨hx1, hx2, -, -, hy2⟩ := pq64FastW_spec hf
  obtain ⟨fx, hpos, hlo⟩ := pz_x hx1 hx2
  have hy : |val y| ≤ 2 ^ 64 := by
    rw [ax_toNatD] at hy2
    have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hy2
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [h2] at h1; exact h1.le
  exact pz_fastV hL hord hT fx hpos hlo fy hy ht he

/-- On the fast path, a run is correctly rounded. -/
theorem pz_exact {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    {slow : Binary64 → Binary64 → Binary64} {slowF : Binary64 → Binary64 → Bool} {x y : Binary64}
    (hslow : slowF x y = false → RN64 (slow x y) (powR (val x) (val y)))
    (hf : pzFails L T slowF x y = false) :
    RN64 (pzRun L T slow x y) (powR (val x) (val y)) := by
  unfold pzRun
  unfold pzFails at hf
  split_ifs at hf ⊢ with h1 h2 h3
  · obtain ⟨hov, fz, hz, -⟩ := pz_fast hL hord hT h1 h2 h3
    exact ⟨fun _ => ⟨fz, hz⟩, fun h => absurd h (not_le.2 hov)⟩
  all_goals exact hslow hf

theorem pz_noFail {L : L64Words} {T : List (BitVec 64)} {slowF : Binary64 → Binary64 → Bool}
    {x y : Binary64} (h : slowF x y = false) : pzFails L T slowF x y = false := by
  unfold pzFails
  split_ifs <;> first | rfl | exact h

/-! ## The functions -/

/-- **`pow_cr` on the fast path**, around a correctly rounded `pow` `C` as the C function `slowName`. -/
def pzPowCR {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    (slowName thm : String) (C : CertifiedPowCR) : CertifiedPowCR where
  fn := ⟨"mathri_pow_cr", pzFastIR L T slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hev : ∀ x y, Fn2D.run ⟨"mathri_pow_cr", pzFastIR L T slowName C.fn.body⟩ x y =
        pzRun L T C.fn.run x y := fun x y => pzFastIR_eval L T slowName C.fn.body x y
    have hfl : ∀ x y, Fn2D.fails ⟨"mathri_pow_cr", pzFastIR L T slowName C.fn.body⟩ x y =
        pzFails L T C.fn.fails x y := fun x y => pzFastIR_fails L T slowName C.fn.body x y
    refine ⟨fun x y hd hf => ?_, ?_, fun x y hy => ?_⟩
    · rw [hev]; rw [hfl] at hf
      exact pz_exact hL hord hT (fun h => C.sound.1 x y hd h) hf
    · rw [show Fn2D.run ⟨"mathri_pow_cr", pzFastIR L T slowName C.fn.body⟩ =
          pzRun L T C.fn.run from funext fun x => funext fun y => hev x y]
      exact pz_ends C.sound.2.1
    · rw [hfl]; exact pz_noFail (C.sound.2.2 x y hy)

/-- **`powr_cr` on the fast path**, around a correctly rounded `powr` `C` as the C function
`slowName`. -/
def pzPowrCR {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hord : l64OrdOK L.R L.Lh L.Ll = true)
    {W : E64Words} {T : List (BitVec 64)} {d1 d2 d3 d4 : ℚ} (hT : P0FastInst W T d1 d2 d3 d4)
    (slowName thm : String) (C : CertifiedPowrCR) : CertifiedPowrCR where
  fn := ⟨"mathri_powr_cr", pzFastIR L T slowName C.fn.body⟩
  theorem_ := thm
  sound := by
    have hev : ∀ x y, Fn2D.run ⟨"mathri_powr_cr", pzFastIR L T slowName C.fn.body⟩ x y =
        pzRun L T C.fn.run x y := fun x y => pzFastIR_eval L T slowName C.fn.body x y
    have hfl : ∀ x y, Fn2D.fails ⟨"mathri_powr_cr", pzFastIR L T slowName C.fn.body⟩ x y =
        pzFails L T C.fn.fails x y := fun x y => pzFastIR_fails L T slowName C.fn.body x y
    refine ⟨fun x y hd hf => ?_, ?_, fun x y hy => ?_⟩
    · rw [hev]; rw [hfl] at hf
      exact pz_exact hL hord hT (fun h => C.sound.1 x y hd h) hf
    · rw [show Fn2D.run ⟨"mathri_powr_cr", pzFastIR L T slowName C.fn.body⟩ =
          pzRun L T C.fn.run from funext fun x => funext fun y => hev x y]
      exact pz_endsR C.sound.2.1
    · rw [hfl]; exact pz_noFail (C.sound.2.2 x y hy)

end Mathri.Pow.F64.LnCR
