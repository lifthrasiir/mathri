/-
The CellPoly `log1pf` rounds `log(1 + x)` in every mode (`log1pfCRFn_spec`), under an axiom of the
form `Mathri.TMD.Log1pfCell` and the checks of `Mathri.Asinh.CPOK` (on the kernel `lpKerM`):

* `0 < |x| < 2^-25`: `x·(1 ∓ 2^-26)` (`lpTiny_pos`, `lpTiny_neg`);
* `2^-25 ≤ |x|`, `-1 < x`: the kernel path (`Mathri.Asinh.cp_main`) on the key `ux`, with the
  sign word `s = 0 - (ux >> 31)`: the kernel `K` is within `3·2^-50·|log(1 + x)|`
  (`lpKer_ok`): the polynomial below `2^-13` (`lpPolyM_spec`), above it `L(u)`
  (`Mathri.Asinh.cpLog_spec`, `6.5·2^-52`) on the argument of `argM_spec` (`3·2^-52`);
* `+∞`, `-1`, below `-1`, NaN and `±0` as `Log1pEnds32` has them.

In round-to-nearest the rounding is the family's promise `.cr` (`log1pSpec32CR_of_RM`).
-/
module

public import Mathri.Log1p.F32.CR.Cell
public import Mathri.Log1p.F32.CR.Small
public import Mathri.Log1p.F32.CR.Tiny
public import Mathri.Log1p.Spec
public import Mathri.Asinh.F32.CR.CellPoly.Spec
import Mathri.Asinh.F32.CR.CellPoly.Main
import Mathri.Asinh.F32.CR.CellPoly.Ker
import Mathri.Asinh.F32.CR.CellPoly.Tab
import Mathri.Asinh.F32.Core
import Mathri.Log1p.F32.Word
import Mathri.Log1p.Real
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-- Rounds `log(1 + x)` in the mode `m` on `(-1, ∞)` minus `0`, with the ends of `Log1pEnds32`. -/
def Log1pSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → -1 < F32.val x → F32.val x ≠ 0 →
    F32.IsRound m (Real.log (1 + F32.val x)) (f x)) ∧ Log1pEnds32 f

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem wd_lt (x : Binary32) (c : ℕ) (hc : c < 2 ^ 32) :
    (wordOf x).toNat < (BitVec.ofNat 32 c).toNat ↔ ExecFloat.Binary.toNatBits x < c := by
  rw [F32.wordOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem ax_lt (x : Binary32) (c : ℕ) (hc : c < 2 ^ 32) :
    (wordOf x &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 c).toNat ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < c := by
  rw [F32.ax_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

/-- The model on the words. -/
theorem log1pfCRM_eq (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) (x : Binary32) :
    log1pfCRM m W E x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000 then
        rndM m (mul64M m (extM m x)
          (if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w wTp else f64w wTinyAt))
      else if ExecFloat.Binary.toNatBits x < 0xbf800000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then
          cpExcS m E (0#32 - (wordOf x >>> 31)) (wordOf x)
            (rndM m (if (wordOf x).toNat < (0#32 - (wordOf x >>> 31)).toNat
              then -(lpKerM m W (wordOf x)) else lpKerM m W (wordOf x)))
        else if ExecFloat.Binary.toNatBits x = 0x7f800000 then ExecFloat.Binary.ofNatBits 0x7f800000
        else ExecFloat.Binary.ofNatBits 0x7fc00000
      else if ExecFloat.Binary.toNatBits x = 0xbf800000 then
        ExecFloat.Binary.div x (ExecFloat.Binary.ofNatBits 0) m
      else ExecFloat.Binary.ofNatBits 0x7fc00000 := by
  unfold log1pfCRM
  simp only [ax_lt x 0x33000000 (by norm_num), ax_lt x 0x7f800000 (by norm_num),
    wd_lt x 0x80000000 (by norm_num), wd_lt x 0xbf800000 (by norm_num),
    wordOf_eq_iff x 0x7f800000 (by norm_num), wordOf_eq_iff x 0xbf800000 (by norm_num)]
  rfl

/-- The sign word `0 - (ux >> 31)`: `ux` is below it exactly for a negative `x`. -/
theorem lp_sgn {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (wordOf x).toNat < (0#32 - (wordOf x >>> 31)).toNat ↔ F32.val x < 0 := by
  have hw := F32.bits32_lt x
  obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
  have hf := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
  have e : (0#32 - (wordOf x >>> 31)).toNat =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 2 ^ 32 - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, F32.wordOf_toNat, Nat.shiftRight_eq_div_pow]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h]; simp
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]; simp
  rw [e, F32.wordOf_toNat]
  split_ifs with h
  · simp only [Nat.not_lt_zero, false_iff, not_lt]; exact s0 h
  · have hn := s1 (not_lt.1 h)
    constructor
    · intro _; exact lt_of_le_of_ne hn hx0
    · intro _; omega

/-- `|log(1 + x)| ≤ 2^25` on the binary32 above `-1`. -/
theorem lp_abs_le {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    |Real.log (1 + F32.val x)| ≤ 2 ^ 25 := by
  have hg := gt_neg_one hx h1
  rcases le_or_gt 0 (F32.val x) with hp | hn
  · have hm := F32.abs_val_le_max hx
    have hM : F32.maxR ≤ 2 ^ 130 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hl := log_le_100 hp (by rw [abs_of_nonneg hp] at hm; linarith only [hm, hM])
    rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hp]))]
    linarith only [hl]
  · have hp : 0 < 1 + F32.val x := by linarith only [h1]
    have k := Real.one_sub_inv_le_log_of_pos hp
    have hl : Real.log (1 + F32.val x) ≤ 0 := Real.log_nonpos hp.le (by linarith only [hn])
    rw [abs_of_nonpos hl]
    have hi : (1 + F32.val x)⁻¹ ≤ 2 ^ 24 := by
      rw [inv_le_comm₀ hp (by norm_num)]; linarith only [hg]
    linarith only [k, hi]

/-- **The kernel** from `2^-25` up: within `3·2^-50·|log(1 + x)|`. -/
theorem lpKer_ok (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {x : Binary32}
    (hx : F32.Fin32 x) (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (h1 : -1 < F32.val x) :
    Fin64 (lpKerM m W (wordOf x)) ∧
      |val (lpKerM m W (wordOf x)) - (|Real.log (1 + F32.val x)|)| ≤
        Mathri.TMD.asinhfCellB (|Real.log (1 + F32.val x)|) := by
  unfold Mathri.TMD.asinhfCellB lpKerM
  dsimp only
  have hG : 0 ≤ |Real.log (1 + F32.val x)| := abs_nonneg _
  have w13 : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39000000
  · rw [ifT ((ax_lt x 0x39000000 (by norm_num)).2 hs)]
    have hs' := (ax_lt_iff hx (by norm_num)).1 hs
    rw [w13] at hs'
    simp only [ofNatBits_wordOf]
    obtain ⟨fX, vX⟩ := extM_spec m hx
    obtain ⟨fy, ey⟩ := lpPolyM_spec m fX (by rw [vX]; exact ht) (by rw [vX]; exact hs')
    obtain ⟨fa, va⟩ := lpAbsD_spec fy
    rw [vX] at ey
    refine ⟨fa, ?_⟩
    rw [va]
    have k := abs_abs_sub_abs_le (val (lpPolyM m (extM m x))) (Real.log (1 + F32.val x))
    have hge := log1p_abs_ge h1 (abs_nonneg _) le_rfl (by linarith only [hs'])
    linarith only [k, ey, hge, hG]
  · rw [ifF (mt (ax_lt x 0x39000000 (by norm_num)).1 hs)]
    have hs' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 hs)
    rw [w13] at hs'
    obtain ⟨fu, u0, u1, eu⟩ := argM_spec m hx hs' h1
    obtain ⟨fy, ey⟩ := cpLog_spec m hF hP fu u0 u1
    refine ⟨fy, ?_⟩
    have a1 := abs_le.1 ey
    have a2 := abs_le.1 eu
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hG]

/-- **Every finite `x ≠ 0` above `-1`.** -/
theorem log1pfCRM_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK lpKerM W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log1pfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : -1 < F32.val x) (hx0 : F32.val x ≠ 0) :
    F32.IsRound m (Real.log (1 + F32.val x)) (log1pfCRM m W E x) := by
  have w25 : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
  rw [log1pfCRM_eq]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
  · rw [ifT ht]
    have ht' := (ax_lt_iff hx (by norm_num)).1 ht
    rw [w25] at ht'
    by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [ifT hp]
      exact lpTiny_pos m hx (lt_of_le_of_ne (s0 hp) (Ne.symm hx0)) ht'
    · rw [ifF hp]
      exact lpTiny_neg m hx (lt_of_le_of_ne (s1 (by omega)) hx0) ht'
  · rw [ifF ht, ifT (dom_lt hx h1),
      ifT (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
    have ht' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 ht)
    rw [w25] at ht'
    have hT := hax x hx ht' h1
    rw [← F32.wordOf_toNat] at hT
    have key := cp_main m h.excOK h.evalOK (h.run m) h.cover (0#32 - (wordOf x >>> 31)) (wordOf x)
      ((lp_abs_le hx h1).trans (by norm_num)) hT
      (fun _ => lpKer_ok m (cpWordsOK_spec h.words) h.poly hx ht' h1)
    have e : (if (wordOf x).toNat < (0#32 - (wordOf x >>> 31)).toNat then
        -|Real.log (1 + F32.val x)| else |Real.log (1 + F32.val x)|) = Real.log (1 + F32.val x) := by
      split_ifs with hc
      · have hn := (lp_sgn hx hx0).1 hc
        rw [abs_of_neg (Real.log_neg (by linarith only [h1]) (by linarith only [hn])), neg_neg]
      · have hn := not_lt.1 (mt (lp_sgn hx hx0).2 hc)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hn]))]
    rwa [e] at key

/-- The ends. -/
theorem log1pfCRM_ends (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    Log1pEnds32 (log1pfCRM m W E) := by
  refine ⟨?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · rw [log1pfCRM_eq]; simp +decide only [ite_true, ite_false]
  · rw [log1pfCRM_eq]; simp +decide only [ite_true, ite_false, F32.ninf32]
    cases m <;> decide
  · obtain ⟨ha, hc⟩ := off_dom h hi
    rw [log1pfCRM_eq, ifF (by omega)]
    rcases hc with ⟨k1, k2, k3⟩ | k
    · rw [ifT k1, ifF (by omega), ifF k3]; decide
    · rw [ifF (by omega), ifF (by omega)]; decide
  · have hz := zero_ax hx h0
    have hw := F32.bits32_lt x
    have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
      · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
      · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    rcases hx' with rfl | rfl <;>
    · rw [log1pfCRM_eq]
      simp +decide only [ite_true]
      cases m <;> float_decide [extM, rndM, mul64M, f64w, wTp, wTinyAt]

/-- **`log1pf` in every mode.** -/
theorem log1pfCRFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : CPOK lpKerM W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log1pfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : Log1pSpec32RM m ((log1pfCRFn W E H name).runM m) := by
  rw [show (log1pfCRFn W E H name).runM m = log1pfCRM m W E from
    funext (log1pfCRFn_runM m W hok name)]
  exact ⟨fun x hx h1 hx0 => log1pfCRM_isRound h hax m hx h1 hx0, log1pfCRM_ends m W E⟩

end Mathri.Log1p
