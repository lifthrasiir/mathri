/-
**The binary64 `powm1` with FMA in round-to-nearest within one ulp** (`powm1EFn_spec`), with no axiom: where its guard holds, the
paths of `core` (`core_spec`) and the two ends (`tinyE_close`, `Any.huge_close`); elsewhere `slow`.
-/
module

public import Mathri.Special.Powm1.Spec
public import Mathri.Special.Powm1.F64.EndsFn
public import Mathri.Log2.F64.Kernel
public import Mathri.Exp2.F64.Kernel
import Mathri.Special.Powm1.F64.EndsTiny
import Mathri.Special.Powm1.F64.AnySpec
import Mathri.Special.Powm1.F64.Spec
import Mathri.Special.Powm1.F64.Run
import Mathri.Special.Powm1.F64.Arg
import Mathri.Special.Powm1.F64.LogPair
import Mathri.Log.F64.Spec
import Mathri.Log2.F64.Spec
import Mathri.Pow.F32.Shell
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.SelKer
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Exp2 Mathri.Log
open Mathri.Log2 (L64Words L64Inst l64KerN l64KerNIR_eval l64KerN_main)
open Any (wUp wDn wHugeT)

set_option exponentiation.threshold 2000

variable {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {E : E64Words} {e1 e2 e3 e4 : ℚ}

/-! ## The program as a function -/

/-- The pool of the programs. -/
local notation "pool" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

section
attribute [local irreducible] ExecFloat.Binary.ofNatBits pdEK pdMA pdTP l64KerN slow mid near

private theorem call_eval {Γ : List Ty} (n : String) (B : Exp [.f64, .f64] .f64) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.f64, .f64]) n .cold B (.tcons x (.tcons y .tnil))).evalP pool ρ =
      B.evalP pool (.cons (y.evalP pool ρ) (.cons (x.evalP pool ρ) .nil)) := rfl

private theorem slowC_eval (Γ : List Ty) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (slowC L E Γ x y).evalP pool ρ = slow false L E (x.evalP pool ρ) (y.evalP pool ρ) :=
  (call_eval _ _ x y ρ).trans (slowIR_eval ..)

private theorem logRawIR_eval {Γ : List Ty} (ax : BitVec 64) (ρ : Env Γ) :
    (logRawIR L).evalP pool (.cons ax ρ) = ((logRaw L ax).1, (logRaw L ax).2, ()) := by
  simp only [logRawIR, logRaw, Exp.evalP, Env.get, l64KerNIR_eval]

/-- The word of `|z|` as the program forms it. -/
local notation "aw" z:max => (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffffffffffff#64)

private theorem endsPIR_eval {Γ : List Ty} (y h l hn th : Binary64) (ρ : Env Γ) :
    endsPIR.evalP pool (.cons (aw th) (.cons th (.cons hn (.cons l (.cons h (.cons y (.cons (aw y) ρ))))))) =
      endsP y h l hn th := by
  simp only [endsPIR, Exp.evalP, Env.get]
  rfl

private theorem coreEIR_eval {S : Fb} {F : Binary64 → Binary64 → Binary64}
    (hS : ∀ (Γ : List Ty) (x y : Exp Γ .f64) (ρ : Env Γ), (S Γ x y).evalP pool ρ = F (x.evalP pool ρ) (y.evalP pool ρ))
    (x y : Binary64) :
    (coreEIR S L E).evalP pool (.cons (aw y) (.cons (aw x) (.cons y (.cons x .nil)))) = coreE (F x y) L E x y := by
  simp only [coreEIR, coreE, absWd, word64, Exp.evalP, Env.get, Env.pushT, List.reverseAux, logRawIR_eval, pdTPIR_eval,
    midIR_eval, nearCIR_eval, hS, endsPIR_eval, d64]

private theorem guardEIR_eval (x y : Binary64) :
    guardEIR.evalP pool (.cons (aw y) (.cons (aw x) (.cons y (.cons x .nil)))) = guardE x y := rfl

private theorem powm1EIR_eval {S : Fb} {F : Binary64 → Binary64 → Binary64}
    (hS : ∀ (Γ : List Ty) (x y : Exp Γ .f64) (ρ : Env Γ), (S Γ x y).evalP pool ρ = F (x.evalP pool ρ) (y.evalP pool ρ))
    (x y : Binary64) :
    (powm1EIR S L E).evalP pool (.cons y (.cons x .nil)) =
      if guardE x y then coreE (F x y) L E x y else F x y := by
  simp only [powm1EIR, Exp.evalP, Env.get, hS, guardEIR_eval, coreEIR_eval hS]

theorem powm1EFn_run (name : String) (x y : Binary64) : (powm1EFn L E name).run x y = powm1E L E x y :=
  powm1EIR_eval slowC_eval x y

end

/-! ## Zeros -/

private def Z0 (a : Binary64) : Prop := Fin64 a ∧ val a = 0

private theorem z_big : |(0 : ℝ)| ≤ 2 ^ (1023 : ℤ) := by rw [abs_zero]; exact (two_zpow_pos _).le

private theorem z_mul {a b : Binary64} (ha : Z0 a) (fb : Fin64 b) : Z0 (a * b) := by
  have f := mul_fin ha.1 fb (by rw [ha.2, zero_mul]; exact z_big)
  exact ⟨f, by rw [mul_val f, ha.2, zero_mul, roundAt_of_onGrid onGrid_zero]⟩

private theorem z_mul' {a b : Binary64} (fa : Fin64 a) (hb : Z0 b) : Z0 (a * b) := by
  have f := mul_fin fa hb.1 (by rw [hb.2, mul_zero]; exact z_big)
  exact ⟨f, by rw [mul_val f, hb.2, mul_zero, roundAt_of_onGrid onGrid_zero]⟩

private theorem z_add {a b : Binary64} (ha : Z0 a) (hb : Z0 b) : Z0 (a + b) := by
  have f := add_fin ha.1 hb.1 (by rw [ha.2, hb.2, add_zero]; exact z_big)
  exact ⟨f, by rw [add_val f, ha.2, hb.2, add_zero, roundAt_of_onGrid onGrid_zero]⟩

private theorem z_neg {a : Binary64} (ha : Z0 a) : Z0 (-a) := ⟨neg_fin ha.1, by rw [val_neg ha.1, ha.2, neg_zero]⟩

private theorem z_fma {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : val a * val b = 0) (hc : Z0 c) :
    Z0 (ExecFloat.Binary.fma a b c) := by
  obtain ⟨f, v⟩ := fmaM_val .nearest fa fb hc.1 (by rw [h, hc.2, add_zero]; exact z_big)
  exact ⟨f, by rw [v, h, hc.2, add_zero, roundAtM_of_onGrid .nearest onGrid_zero]⟩

private theorem fin_of {w : Nat} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) := (of_decodes h).1

/-- `a = 1`: the tiny path gives 0. -/
private theorem tinyE_zero {y h l hn : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) (zh : Z0 h) (zl : Z0 l) (zn : Z0 hn) :
    Z0 (tinyE y h l hn) := by
  have H := fin_of (w := wLnH) (q := 6243314768165359 / 2 ^ 53) (by decide +kernel)
  have Lo := fin_of (w := wLnL) (q := 7525737178955839 / 2 ^ 108) (by decide +kernel)
  obtain ⟨fa, va⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  have D := fin_of (w := wDn) (q := 2 ^ (-600 : ℤ)) (by decide +kernel)
  obtain ⟨fU, vU⟩ : Fin64 (d64 wUp) ∧ val (d64 wUp) = 2 ^ (600 : ℤ) := by
    obtain ⟨f, v⟩ := of_decodes (w := wUp) (q := 2 ^ (600 : ℤ)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have fY : Fin64 (y * d64 wUp) := mul_fin fy fU (by
    rw [vU, abs_mul, abs_of_pos (two_zpow_pos _), show (1023 : ℤ) = 423 + 600 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (hy.trans (by
      rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (two_zpow_pos _).le)
  have fh : Fin64 (y * d64 wHalf) := mul_fin fy fa (by
    change |val y * val (ExecFloat.Binary.ofNatBits wHalf)| ≤ _
    rw [va, abs_mul]
    have : |((1 / 2 : ℚ) : ℝ)| ≤ 1 := by norm_num
    refine (mul_le_mul hy this (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one, show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have g := z_mul zh H
  have G := z_mul zn H
  have d := z_add (z_fma zh.1 H (by rw [zh.2, zero_mul]) (z_neg g)) (z_add (z_mul zh Lo) (z_mul zl H))
  have c := z_add d (z_mul G (z_mul' fh G).1)
  have p := z_mul' fY g
  exact z_mul (z_add p (z_fma fY c.1 (by rw [c.2, mul_zero]) (z_fma fY g.1 (by rw [g.2, mul_zero]) (z_neg p)))) D

/-! ## The paths -/

/-- The kernel and its pair. -/
private theorem raw_eq (ax : BitVec 64) : logRaw L ax = pdLog false L ax := by
  have h := logP_eq false L ax
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold logRaw pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]

private theorem range_iff {w lo hi : BitVec 64} (hw : w.toNat < 2 ^ 63) (h : lo.toNat ≤ hi.toNat) (hh : hi.toNat < 2 ^ 63) :
    (w - lo).toNat < (hi - lo).toNat ↔ lo.toNat ≤ w.toNat ∧ w.toNat < hi.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega

/-- **A tiny exponent.** -/
private theorem tinyE_close (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (h1 : val (ofW64 ax) ≠ 1) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (hy : |val y| ≤ 2 ^ 64) (ht : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 14 / 10 / 2 ^ 30) :
    Close64 (tinyE y (pdLog false L ax).1 (pdLog false L ax).2 (pdHn false L ax)) (val (ofW64 ax) ^ val y - 1) 0 := by
  obtain ⟨fh, fl, hK, hl, -⟩ := l64KerN_main false hI hx hpos
  obtain ⟨fhn, fln, hKn, hln, -, -, -⟩ := pd_hn hI hx hpos (nf := false)
  have lo := logb_far (onGrid_val hx) hpos h1
  have hi := Mathri.Log2.abs_logb2_le64 hx hpos
  have hη := η_le
  rw [pd_rpow hpos]
  set Lg := Real.logb 2 (val (ofW64 ax)) with hLg
  change Fin64 (pdLog false L ax).1 at fh
  change Fin64 (pdLog false L ax).2 at fl
  change |val (pdLog false L ax).1 + val (pdLog false L ax).2 - Lg| ≤ _ at hK
  change |val (pdLog false L ax).2| ≤ _ at hl
  obtain ⟨g1, g2, g3, g4⟩ := natRaw_spec fh fl hK hl lo hi
  obtain ⟨fH, -, -, -, hH1, hH2⟩ := lnw64_spec
  have hnL : |val (pdHn false L ax) - Lg| ≤ 102 / 100 / 2 ^ 53 * |Lg| := by
    have := abs_sub (val (pdHn false L ax) + val (pdLn false L ax) - Lg) (val (pdLn false L ax))
    rw [show val (pdHn false L ax) + val (pdLn false L ax) - Lg - val (pdLn false L ax) = val (pdHn false L ax) - Lg by ring]
      at this
    have := abs_le_of_sub hKn
    linarith only [this, ‹|val (pdHn false L ax) - Lg| ≤ _›, hKn, hln, hη, lo]
  have l0 := Mathri.Real.log2_pos
  have l1 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have l2 : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hHl : |val (d64 wLnH) - Real.log 2| ≤ 1 / 2 ^ 54 := by
    obtain ⟨-, -, hL, hLL, -, -⟩ := lnw64_spec
    have a := abs_le.1 hL; have b := abs_le.1 hLL
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2]
  have aG : |Lg * Real.log 2| = |Lg| * Real.log 2 := by rw [abs_mul, abs_of_pos l0]
  have t0 := abs_nonneg Lg
  have G1 := mul_le_mul_of_nonneg_left l2 t0
  have G2 := mul_le_mul_of_nonneg_left l1 t0
  have hnu : |val (pdHn false L ax)| ≤ 101 / 100 * |Lg| := by
    have := abs_sub_abs_le_abs_sub (val (pdHn false L ax)) Lg; linarith only [this, hnL, t0]
  have aH : |val (d64 wLnH)| ≤ 7 / 10 := by rw [abs_of_nonneg (by linarith only [hH1])]; exact hH2
  have mG : |val (pdHn false L ax) * val (d64 wLnH)| ≤ 71 / 100 * |Lg| := by
    rw [abs_mul]; have := mul_le_mul hnu aH (abs_nonneg _) (by positivity); linarith only [this, t0]
  have fG : Fin64 (pdHn false L ax * d64 wLnH) := mul_fin fhn fH (by
    exact (by linarith only [mG, hi] : _ ≤ (2000 : ℝ)).trans (by norm_num))
  have rG := rn_err' (val (pdHn false L ax) * val (d64 wLnH)); rw [← mul_val fG] at rG
  have hγ : |val (pdHn false L ax * d64 wLnH) - Lg * Real.log 2| ≤ 1 / 2 ^ 49 * |Lg * Real.log 2| := by
    have a1 := abs_add_three (val (pdHn false L ax * d64 wLnH) - val (pdHn false L ax) * val (d64 wLnH))
      ((val (pdHn false L ax) - Lg) * val (d64 wLnH)) (Lg * (val (d64 wLnH) - Real.log 2))
    rw [show val (pdHn false L ax * d64 wLnH) - val (pdHn false L ax) * val (d64 wLnH) +
      (val (pdHn false L ax) - Lg) * val (d64 wLnH) + Lg * (val (d64 wLnH) - Real.log 2) =
        val (pdHn false L ax * d64 wLnH) - Lg * Real.log 2 by ring, abs_mul (val (pdHn false L ax) - Lg), abs_mul Lg] at a1
    have a2 := mul_le_mul hnL aH (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul_of_nonneg_left hHl t0
    rw [aG]
    linarith only [a1, a2, a3, rG, mG, G1, lo]
  have hyG : |val y * (Lg * Real.log 2)| ≤ 1 / 2 ^ 30 := by
    rw [← mul_assoc, abs_mul, abs_of_pos l0]
    have := mul_le_mul ht l1 l0.le (by norm_num); linarith only [this]
  obtain ⟨fc, c1, c2, c3, c4⟩ := pairR_ok g2 fG fy hy0 g3 g4 hγ (by rw [aG]; linarith only [G1, lo])
    (by rw [aG]; linarith only [G2, hi]) hyG
  have eZ : val y * ((Real.exp (val y * (Lg * Real.log 2)) - 1) / val y) = (2 : ℝ) ^ (val y * Lg) - 1 := by
    rw [mul_div_cancel₀ _ hy0, ← mul_assoc, ← Mathri.Real.two_rpow_eq]
  have k := prodUp_close fy hy0 hy g1 fc (by rw [aG] at c2; linarith only [c2, G1, lo]) (by
      rw [aG] at c3; linarith only [c3, G2, hi]) c1 c4 (by
      rw [mul_div_cancel₀ _ hy0]
      have q := Real.abs_exp_sub_one_le (hyG.trans (by norm_num))
      linarith only [q, hyG])
  rw [eZ] at k
  exact k

set_option maxHeartbeats 400000 in
/-- **The paths** where the guard holds. -/
private theorem coreE_close (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {x y : Binary64} (hx : Fin64 (ofW64 (absWd x))) (hpos : 0 < val (ofW64 (absWd x))) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (hy : |val y| ≤ 2 ^ (1012 : ℤ))
    (hs : Close64 (slow false L E x y) (val (ofW64 (absWd x)) ^ val y - 1) 0) :
    Close64 (coreE (slow false L E x y) L E x y) (val (ofW64 (absWd x)) ^ val y - 1) 0 := by
  set ax := absWd x with hax
  obtain ⟨fhn, fln, hKn, hln, -, -, hhnb⟩ := pd_hn hL hx hpos (nf := false)
  obtain ⟨fh, fl, hK, hl, -⟩ := l64KerN_main false hL hx hpos
  change Fin64 (pdLog false L ax).1 at fh
  change Fin64 (pdLog false L ax).2 at fl
  change |val (pdLog false L ax).1 + val (pdLog false L ax).2 - _| ≤ _ at hK
  change |val (pdLog false L ax).2| ≤ _ at hl
  have hP : |val y * val (pdHn false L ax)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul hy hhnb (abs_nonneg _) (two_zpow_pos _).le).trans ?_
    rw [show (1023 : ℤ) = 1012 + 11 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have fth : Fin64 (pdTh false L ax y) := mul_fin fy fhn hP
  have eth : |val (pdTh false L ax y) - val y * val (pdHn false L ax)| ≤
      |val y * val (pdHn false L ax)| / 2 ^ 53 + 1 / 2 ^ 130 := by
    have := rn_err' (val y * val (pdHn false L ax)); rw [← mul_val fth] at this; exact this
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := th_word fth
  have m1 : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  unfold coreE
  rw [← hax, raw_eq]
  change Close64 (if decide ((absWd (pdTh false L ax y) - wLo).toNat < (wHi - wLo).toNat) then
      mid false E (d64 wM1) (pdTh false L ax y) (pdTl false L ax y)
    else if decide ((absWd (pdTh false L ax y) - wTiny).toNat < (wHugeT - wTiny).toNat) then
      (if decide ((absWd (pdTh false L ax y)).toNat < wLo.toNat) then near false (pdTh false L ax y) (pdTl false L ax y)
        else slow false L E x y)
    else endsP y (pdLog false L ax).1 (pdLog false L ax).2 (pdHn false L ax) (pdTh false L ax y)) _ 0
  have R1 : decide ((absWd (pdTh false L ax y) - wLo).toNat < (wHi - wLo).toNat) =
      decide (wLo.toNat ≤ (absWd (pdTh false L ax y)).toNat ∧ (absWd (pdTh false L ax y)).toNat < wHi.toNat) :=
    decide_eq_decide.2 (range_iff w0 (by decide) (by decide))
  have R2 : decide ((absWd (pdTh false L ax y) - wTiny).toNat < (wHugeT - wTiny).toNat) =
      decide (wTiny.toNat ≤ (absWd (pdTh false L ax y)).toNat ∧ (absWd (pdTh false L ax y)).toNat < wHugeT.toNat) :=
    decide_eq_decide.2 (range_iff w0 (by decide) (by decide))
  rw [R1, R2]
  set t := pdTh false L ax y with ht
  have tHi : wHi.toNat = 0x4050000000000000 := rfl
  have tLo : wLo.toNat = 0x3fc0000000000000 := rfl
  have tTi : wTiny.toNat = 0x3e10000000000000 := rfl
  have tHu : wHugeT.toNat = 0x4091300000000000 := rfl
  have ya : (absWd y).toNat < wY64.toNat ↔ |val y| < 2 ^ 64 := by
    have e : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [absWd, ax_toNatD, show wY64.toNat = 0x43f0000000000000 from rfl, ← e]
    refine ⟨(word_cmp fy (by norm_num)).1, fun h => ?_⟩
    by_contra k
    exact absurd (word_ge fy (by norm_num) k) (not_le.2 h)
  -- `a = 1`
  by_cases h1 : val (ofW64 ax) = 1
  · have L0 : Real.logb 2 (val (ofW64 ax)) = 0 := by rw [h1, Real.logb_one]
    rw [L0, abs_zero, mul_zero] at hl
    have zl : Z0 (pdLog false L ax).2 := ⟨fl, abs_nonpos_iff.1 hl⟩
    rw [L0, abs_zero, mul_zero, zl.2, add_zero, sub_zero] at hK
    have zh : Z0 (pdLog false L ax).1 := ⟨fh, abs_nonpos_iff.1 hK⟩
    have zn : Z0 (pdHn false L ax) := z_add zh zl
    have zt : Z0 t := z_mul' fy zn
    have wt : (absWd t).toNat = 0 := by rw [absWd, ax_toNatD]; exact word_zero zt.1 zt.2
    rw [wt, ite_eq_right (by decide), ite_eq_right (by decide)]
    unfold endsP
    rw [wt, ite_eq_left (by decide), h1, Real.one_rpow, sub_self]
    have R : Z0 (tinyE (if decide ((absWd y).toNat < wY64.toNat) then y else d64 0) (pdLog false L ax).1
        (pdLog false L ax).2 (pdHn false L ax)) := by
      by_cases c : (absWd y).toNat < wY64.toNat
      · rw [ite_eq_left (decide_eq_true c)]; exact tinyE_zero fy (ya.1 c).le zh zl zn
      · rw [ite_eq_right (fun k => c (of_decide_eq_true k))]
        obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
        refine tinyE_zero f0 ?_ zh zl zn
        change |val (ExecFloat.Binary.ofNatBits 0)| ≤ _
        rw [v0, Rat.cast_zero, abs_zero]; positivity
    refine .inl ⟨R.1, ?_⟩
    rw [R.2, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (two_zpow_pos _).le (ulp64_ge_min _))
  have lo := logb_far (onGrid_val hx) hpos h1
  have hη := η_le
  set Lg := Real.logb 2 (val (ofW64 ax)) with hLg
  have t0 := abs_nonneg Lg
  -- the huge end
  have huge : wHugeT.toNat ≤ (absWd t).toNat →
      Close64 (endsP y (pdLog false L ax).1 (pdLog false L ax).2 (pdHn false L ax) t) (val (ofW64 ax) ^ val y - 1) 0 := by
    intro k
    have T : 1100 ≤ |val t| := by
      have := word_ge fth (c := 0x4091300000000000) (by norm_num) (by rw [← ax_toNatD]; exact not_lt.2 k)
      rwa [show wordAbs 0x4091300000000000 = 1100 by unfold wordAbs; norm_num] at this
    have S := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val t) (val y * val (pdHn false L ax)))
    have y0 := abs_nonneg (val y)
    have hnL : |val (pdHn false L ax) - Lg| ≤ 1 / 2 ^ 40 * |Lg| := by
      have := abs_sub (val (pdHn false L ax) + val (pdLn false L ax) - Lg) (val (pdLn false L ax))
      rw [show val (pdHn false L ax) + val (pdLn false L ax) - Lg - val (pdLn false L ax) = val (pdHn false L ax) - Lg by
        ring] at this
      have k := abs_le_of_sub hKn
      linarith only [this, k, hKn, hln, hη, lo]
    have hL' : |val (pdLog false L ax).1 - Lg| ≤ 1 / 2 ^ 11 * |Lg| := by
      have := abs_sub (val (pdLog false L ax).1 + val (pdLog false L ax).2 - Lg) (val (pdLog false L ax).2)
      rw [show val (pdLog false L ax).1 + val (pdLog false L ax).2 - Lg - val (pdLog false L ax).2 =
        val (pdLog false L ax).1 - Lg by ring] at this
      linarith only [this, hK, hl, t0]
    have a1 := mul_le_mul_of_nonneg_left hnL y0
    have a2 := mul_le_mul_of_nonneg_left hL' y0
    rw [← abs_mul, mul_sub] at a1 a2
    have b0 : |val y| * (1 / 2 ^ 40 * |Lg|) = 1 / 2 ^ 40 * |val y * Lg| := by rw [abs_mul]; ring
    have b1 : |val y| * (1 / 2 ^ 11 * |Lg|) = 1 / 2 ^ 11 * |val y * Lg| := by rw [abs_mul]; ring
    rw [b0] at a1
    rw [b1] at a2
    have n0 := abs_nonneg (val y * Lg)
    have c1 := abs_sub_abs_le_abs_sub (val y * val (pdHn false L ax)) (val y * Lg)
    have c2 := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val y * val (pdLog false L ax).1) (val y * Lg))
    have K := Any.huge_close (X := val y * Lg) fy fh
      (by linarith only [S.2, eth, T, c1, c2.1, a1, a2, n0, abs_nonneg (val y * val (pdHn false L ax))])
      (by linarith only [a2, c2.1, n0])
    unfold endsP
    rw [ite_eq_right (fun j => by have := of_decide_eq_true j; omega), pd_rpow hpos]
    by_cases c : (word64 y ^^^ word64 (pdLog false L ax).1).toNat < (0x8000000000000000#64).toNat
    · rw [ite_eq_left (decide_eq_true c)]
      rw [ite_eq_left (show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pdLog false L ax).1)).toNat < _ from c)] at K
      exact K
    · rw [ite_eq_right (fun k => c (of_decide_eq_true k))]
      rw [ite_eq_right (show ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) ^^^
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pdLog false L ax).1)).toNat < _ from c)] at K
      exact K
  by_cases hy64 : |val y| < 2 ^ 64
  · -- the paths of `core`
    have C := core_spec (nf := false) hL hE hx hpos fy hy0 hy64.le m1.1 (.inr m1.2)
    have Dn : decide (d64 wM1 < d64 0) = true := by decide +kernel
    unfold core at C
    rw [logP_eq, Dn] at C
    change Close64 (if decide ((absWd t - wLo).toNat < (wHi - wLo).toNat) then
        mid false E (d64 wM1) t (pdTl false L ax y)
      else if decide ((absWd t).toNat < wLo.toNat) then
        (if decide ((absWd t).toNat < wTiny.toNat) then tiny false L ax y else near false t (pdTl false L ax y))
      else far false L E ax y (d64 wM1)) _ 0 at C
    rw [R1, m1.2, ← sub_eq_add_neg] at C
    by_cases c1 : wLo.toNat ≤ (absWd t).toNat ∧ (absWd t).toNat < wHi.toNat
    · rw [ite_eq_left (decide_eq_true c1)] at C ⊢; exact C
    rw [ite_eq_right (fun k => c1 (of_decide_eq_true k))] at C ⊢
    by_cases c2 : wTiny.toNat ≤ (absWd t).toNat ∧ (absWd t).toNat < wHugeT.toNat
    · rw [ite_eq_left (decide_eq_true c2)]
      by_cases c3 : (absWd t).toNat < wLo.toNat
      · rw [ite_eq_left (decide_eq_true c3)] at C ⊢
        rw [ite_eq_right (fun k => absurd (of_decide_eq_true k) (not_lt.2 c2.1))] at C
        exact C
      · rw [ite_eq_right (fun k => c3 (of_decide_eq_true k))]; exact hs
    rw [ite_eq_right (fun k => c2 (of_decide_eq_true k))]
    by_cases c4 : (absWd t).toNat < wTiny.toNat
    · unfold endsP
      rw [ite_eq_left (decide_eq_true c4), ite_eq_left (decide_eq_true (ya.2 hy64))]
      obtain ⟨-, hcr⟩ := pd_crude hL hx hpos fy hy64.le (nf := false)
      have q' := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans hcr)
      exact tinyE_close hL hx hpos h1 fy hy0 hy64.le (by linarith only [q'.2, w5 c4])
    · exact huge (by omega)
  · -- `|y| ≥ 2^64`
    have hy64 := not_lt.1 hy64
    have k : wHugeT.toNat ≤ (absWd t).toNat := by
      by_contra k
      have T := (word_cmp fth (c := 0x4091300000000000) (by norm_num)).1 (by rw [← ax_toNatD]; exact not_le.1 k)
      rw [show wordAbs 0x4091300000000000 = 1100 by unfold wordAbs; norm_num] at T
      have S := abs_le.1 (abs_abs_sub_abs_le_abs_sub (val t) (val y * val (pdHn false L ax)))
      have hnl : 1 / 2 ^ 53 * (99 / 100) ≤ |val (pdHn false L ax)| := by
        have a := abs_add_three (-(val (pdHn false L ax) + val (pdLn false L ax) - Lg)) (val (pdHn false L ax))
          (val (pdLn false L ax))
        rw [show -(val (pdHn false L ax) + val (pdLn false L ax) - Lg) + val (pdHn false L ax) + val (pdLn false L ax) = Lg by
          ring, abs_neg] at a
        have k := abs_le_of_sub hKn
        linarith only [a, k, hKn, hln, hη, lo]
      have := mul_le_mul hy64 hnl (by positivity) (abs_nonneg _)
      rw [← abs_mul] at this
      linarith only [this, S.1, eth, T]
    rw [ite_eq_right (fun j => by have := (of_decide_eq_true j).2; omega),
      ite_eq_right (fun j => by have := (of_decide_eq_true j).2; omega)]
    exact huge k

/-! ## The program -/

/-- What the guard gives. -/
private theorem guardE_spec {x y : Binary64} (h : guardE x y = true) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 y ∧ val y ≠ 0 ∧ |val y| ≤ 2 ^ (1012 : ℤ) ∧ (0 < val x ∨ ∃ n : ℤ, val y = (2 * n : ℤ)) := by
  obtain ⟨h1, d⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  obtain ⟨b, a⟩ := BitVec.or_eq_zero_iff.1 h1
  have a' : (absWd x - 1#64).toNat < 0x7fefffffffffffff := by
    by_contra k; rw [ite_eq_right (by simpa using k)] at a; exact absurd a (by decide)
  have b' : (absWd y - 1#64).toNat < 0x7f2fffffffffffff := by
    by_contra k; rw [ite_eq_right (by simpa using k)] at b; exact absurd b (by decide)
  rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl] at a' b'
  have lx := (absWd x).isLt
  have ly := (absWd y).isLt
  have ex : (absWd x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := ax_toNatD x
  have ey : (absWd y).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 63 := ax_toNatD y
  have fx : Fin64 x := fin_of_magword (by omega)
  have fy : Fin64 y := fin_of_magword (by omega)
  have x0 : val x ≠ 0 := fun k => by have := word_zero fx k; omega
  have y0 : val y ≠ 0 := fun k => by have := word_zero fy k; omega
  refine ⟨fx, x0, fy, y0, ?_, ?_⟩
  · have := (word_cmp fy (c := 0x7f30000000000000) (by norm_num)).1 (by omega)
    rw [show wordAbs 0x7f30000000000000 = 2 ^ (1012 : ℤ) by unfold wordAbs; norm_num] at this
    exact this.le
  · by_cases hx : 0 < val x
    · exact .inl hx
    right
    have s := neg_wordD fx (lt_of_le_of_ne (not_lt.1 hx) x0)
    have sb : word64 x >>> 63 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have e := ux_toNatD x
      have l := (word64 x).isLt
      rw [BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, show (1#64).toNat = 1 from rfl]
      rw [e] at l
      omega
    refine Mathri.Pow.F64.Sel.even_of_big fy ?_
    have k : ¬ (absWd y).toNat < 0x4340000000000000 := by
      intro k; rw [sb, ite_eq_left (by simpa using k)] at d; exact absurd d (by decide)
    rw [ey] at k
    have := word_ge fy (c := 0x4340000000000000) (by norm_num) k
    rwa [show wordAbs 0x4340000000000000 = 2 ^ 53 by unfold wordAbs; norm_num] at this

/-- **`powm1` within one ulp.** -/
theorem powm1EFn_spec (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4) (name : String) :
    Powm1Spec64 (powm1EFn L E name).run 0 := by
  rw [show (powm1EFn L E name).run = powm1E L E from funext₂ (powm1EFn_run name)]
  refine ⟨fun x y hd => ?_, powG noMag, powG_endsD noMag, fun x y hd => ?_⟩
  · unfold powm1E
    have hs := slow_close (nf := false) hL hE hd
    by_cases g : guardE x y = true
    swap
    · rw [ite_eq_right g]; exact hs
    rw [ite_eq_left g]
    obtain ⟨fx, x0, fy, y0, y1, hn⟩ := guardE_spec g
    have va : val (ofW64 (absWd x)) = |val x| := by rw [absWd, ofW64_ax, val_abs fx]
    have e : powm1R (val x) (val y) = val (ofW64 (absWd x)) ^ val y - 1 := by
      have odd : ¬ (val x < 0 ∧ IsOddInt (val y)) := by
        rintro ⟨n, k, hk⟩
        obtain ⟨j, hj⟩ := hn.resolve_left (not_lt.2 n.le)
        rw [hj] at hk
        have : (2 * j : ℤ) = 2 * k + 1 := by exact_mod_cast hk
        omega
      classical
      rw [powm1R, powR_sign hd.2.2.1 hd.2.2.2, ite_eq_right odd, one_mul, va]
    rw [e] at hs ⊢
    exact coreE_close hL hE (by rw [absWd, ofW64_ax]; exact abs_fin fx) (by rw [va]; exact abs_pos.2 x0) fy y0 y1 hs
  · unfold powm1E
    have sl := slow_cold (nf := false) (L := L) (E := E) hd
    by_cases g : guardE x y = true
    · exfalso
      obtain ⟨fx, x0, fy, -, -, hn⟩ := guardE_spec g
      exact hd ⟨fx, fy, x0, hn.imp_right fun ⟨n, h⟩ => ⟨2 * n, h⟩⟩
    · rw [ite_eq_right g]; exact sl

end Mathri.Special.Powm1.F64
