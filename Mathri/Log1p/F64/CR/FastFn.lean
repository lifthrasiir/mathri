/-
The binary64 correctly rounded `log1p` with a fast path (`log1pFastFn`), and its correctness from that of
its slow path (`log1pFastFn_spec`). For `2^-26 ≤ |x|`, `-1 < x < 2^53`, by the word:

    X = 1 + x,  T = x - (X - 1)              X + T = 1 + x exactly
    log(X + T) and its test                  Mathri.Log.F64.CR.FastDD

Where the test fails, and on every other input, the program `g` runs, called as a cold function: the
correctly rounded function without a fast path. The program needs FMA.
-/
module

public import Mathri.Log.F64.CR.FastDDFn
public import Mathri.Log1p.Spec
import Mathri.Log1p.F64.CR.FastArg
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path's test on the word of `x`: `2^-26 ≤ |x| < 2^53` and `x` below `-1`'s word. -/
def lpFastDom (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3e50000000000000#64).toNat < (0x04f0000000000000#64).toNat ∧
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat

/-- The fast path. -/
noncomputable def lpFast (P : LFWords) (x slow : Binary64) : Binary64 :=
  lfDD P (lfOnePlus x).1 (lfOnePlus x).2 id slow

/-- The fast path as a program. -/
def lpFastIR (P : LFWords) (g : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  .note (.rem "X + T = 1 + x exactly, then log(X + T) in double-double with a rounding test.") <|
  -- X, T, X on top of [x]
  .let_ "X" (.add64 (.f64 wOne64) (v# 0))
  (.let_ "T" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
  (.let_ "" (v# 1)
    (lfDDIR P (g.cold cold (v# 20)) (.add64 (v# 3) (v# 1)))))

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def log1pFastFn (P : LFWords) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path for 2^-26 <= |x| < 2^53 and x > -1; else the slow routine.") <|
    .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x3e50000000000000#64)) (.word 0x04f0000000000000#64)) true)
    (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64)) true)
      (lpFastIR P g cold)
      (g.cold cold (v# 0)))
    (g.cold cold (v# 0))⟩

private theorem fast_eval (P : LFWords) (g : Fn1D) (cold : String) (x : Binary64) :
    (lpFastIR P g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lpFast P x (g.run x) := by
  unfold lpFastIR
  simp only [Exp.evalP, Env.get]
  refine lfDDIR_eval P _ _ _ _ (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  · rw [Fn1D.cold_eval]
    simp only [Exp.evalP, Env.get]
  · simp only [Exp.evalP, Env.get, id_eq]

open Classical in
theorem log1pFastFn_run (P : LFWords) (g : Fn1D) (cold name : String) (x : Binary64) :
    (log1pFastFn P g cold name).run x = if lpFastDom x then lpFast P x (g.run x) else g.run x := by
  have hc := Fn1D.cold_eval g cold (v# 0) (.cons x .nil)
  have hf := fast_eval P g cold x
  unfold log1pFastFn Fn1D.run Exp.eval lpFastDom
  simp only [Exp.evalP, hf, hc, Env.get, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; tauto)

private theorem wa_53 : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
private theorem wa_26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
private theorem wa_1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- What the test on the word says. -/
private theorem dom_spec {x : Binary64} (h : lpFastDom x) :
    Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧ |val x| < 2 ^ 53 ∧ -1 < val x := by
  obtain ⟨h1, h2⟩ := h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha, show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
    show (0x04f0000000000000#64).toNat = 0x04f0000000000000 from rfl] at h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl] at h2
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c26 := word_cmp hf (c := 0x3e50000000000000) (by norm_num)
  have c53 := word_cmp hf (c := 0x4340000000000000) (by norm_num)
  rw [wa_26] at c26; rw [wa_53] at c53
  refine ⟨hf, ?_, c53.1 h3.2, ?_⟩
  · rcases Nat.lt_or_eq_of_le h3.1 with h | h
    · exact (c26.2.2 h).le
    · exact (c26.2.1 h.symm).ge
  · by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have := (sign_word hf (by omega)).1 hs; linarith only [this]
    · have c1 := (word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
      rw [wa_1] at c1; exact (abs_lt.1 c1).1

/-- The fast path, from its slow path. -/
private theorem lpFast_spec {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    (hκ : κ ≤ 13 / 4) (hκ1 : 101 / 100 ≤ κ) {x slow : Binary64} (hd : lpFastDom x)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (1 + val x))) :
    Fin64 (lpFast P x slow) ∧ val (lpFast P x slow) = Model.roundAt fmt (Real.log (1 + val x)) := by
  obtain ⟨hf, h26, h53, h1⟩ := dom_spec hd
  obtain ⟨fX, fT, vX, hXT⟩ := lfOnePlus_spec hf h53 (le_trans (by norm_num) h26)
  have hm1 := lp_ge_m1 hf h1
  obtain ⟨hL, -⟩ := lp_ell hf hm1 h26
  have eX := rn_err (1 + val x)
  rw [← vX, abs_of_pos (by linarith only [h1] : 0 < 1 + val x)] at eX
  have hκ' : (101 / 100 : ℝ) ≤ κ := by
    have := (Rat.cast_le (K := ℝ)).2 hκ1; push_cast at this; exact this
  have hXlo : 1 / 2 ^ 54 ≤ val (lfOnePlus x).1 := by linarith only [(abs_le.1 eX).1, hm1]
  have k1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (lfOnePlus x).1 := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -54)
    rw [show (2 : ℝ) ^ (-54 : ℤ) = 1 / 2 ^ 54 by norm_num] at h2
    exact h2.trans hXlo
  have k2 : val (lfOnePlus x).1 ≤ 2 ^ (1020 : ℤ) := by
    have h2 := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (60 : ℤ) ≤ 1020)
    rw [show (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 by norm_cast] at h2
    refine le_trans ?_ h2
    linarith only [(abs_le.1 eX).2, (abs_lt.1 h53).2]
  have k3 : |val (lfOnePlus x).2| ≤ κ / 2 ^ 53 * val (lfOnePlus x).1 := by
    rw [show val (lfOnePlus x).2 = -(val (lfOnePlus x).1 - (1 + val x)) by linarith only [hXT], abs_neg]
    have h2 := mul_le_mul_of_nonneg_right hκ' (by linarith only [hXlo] : 0 ≤ val (lfOnePlus x).1)
    linarith only [eX, h2, hXlo, (abs_le.1 eX).1]
  have k4 : |Real.log (val (lfOnePlus x).1 + val (lfOnePlus x).2) - Real.log (1 + val x)| ≤
      |Real.log (1 + val x)| / 2 ^ 71 := by
    rw [hXT, sub_self, abs_zero]; positivity
  have key := lfDD_spec hI hQ hκ fX fT k1 k2 k3 hL k4
  unfold lpFast lfDD lfEndF
  split_ifs with hx
  · exact hs
  · rw [id_eq]; exact key hx

/-- **`log1p_cr` with its fast path is correctly rounded**, around a slow path that is. -/
theorem log1pFastFn_spec {P : LFWords} {Llo Lhi ch cl c0h c0l κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 1 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 1) κ B φ cE p0 p1 p2 p3 p4 p5)
    (hκ : κ ≤ 13 / 4) (hκ1 : 101 / 100 ≤ κ) {g : Fn1D} (hg : Log1pSpec64CR g.run) (cold name : String) :
    Log1pSpec64CR (log1pFastFn P g cold name).run := by
  have hr := log1pFastFn_run P g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ lpFastDom x → (log1pFastFn P g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : lpFastDom x
    · rw [hr, ite_eq_left hd]; exact lpFast_spec hI hQ hκ hκ1 hd (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (fun h => absurd (dom_spec h).1 (by decide))]; exact e1
  · rw [off _ (by unfold lpFastDom; decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(dom_spec h).1, (dom_spec h).2.2.2.le⟩)]; exact e3 x hx hi
  · rw [off x (fun h => by
      have := (dom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Log1p
