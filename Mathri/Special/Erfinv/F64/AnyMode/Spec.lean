/-
The programs of `erfinv` and `erfcinv` in the caller's mode (`Mathri.Special.Erfinv.F64.AnyMode.Prog`)
keep the `p2` promise in every rounding mode, with no axiom and no FMA. `Mathri.Special.Erfinv.F64.P2.Inst`
makes them `mathri_erfinv_p2` and `mathri_erfcinv_p2`.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Prog
public import Mathri.Special.Erfinv.F64.AnyMode.Center
public import Mathri.Special.Erfinv.F64.AnyMode.Tail
public import Mathri.Special.Erfinv.F64.AnyMode.Tiny
public import Mathri.Special.Erfcinv.F64.P2.Gen
public import Mathri.Special.Erfinv.Promise
public import Mathri.Promise.Alt64
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Split
import Mathri.Log.F64.AnyMode.NoFma.Front
import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Special.Erfinv.F64.AnyMode.SpecLemmas

@[expose] public section

namespace Mathri.Special.Erfinv.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange Mathri.Log
open Mathri.Exp10m1 (hornerM hornerIR_evalM)
open Mathri.NoFma (hi)
open Mathri.Log.F64.AnyMode.NoFma.Inst (P N)
open Mathri.Special.Erfcinv (ErfcinvSpec64 ErfcinvSpec64CR ErfcinvEnds64)

set_option exponentiation.threshold 2000

private theorem close35 {z y : ℝ} (y0 : 0 ≤ y) (h : |z - y| ≤ 35 / 10 / 2 ^ 53 * y) :
    |z - y| ≤ 2 ^ (2 : ℤ) * ulp y := by
  refine close_tail (h.trans ?_)
  rw [abs_of_nonneg y0, show u = 1 / 2 ^ 53 by norm_num [u]]
  exact mul_le_mul_of_nonneg_right (by norm_num) y0

private theorem m1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 53 := by
  rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

private theorem wa_half : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num

private theorem wa_tiny : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num

/-- The program of `erfinv` in the mode `m`, by the word of `|x|`. -/
theorem inv_run (m : Mode) (x : Binary64) :
    anyInv.runM m x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fe0000000000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 then
          mul64M m x (f64w wHalfPi)
        else cenM m F64.Data.Z x
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 then
        a64Sgn ((tailWIR (Γ := [.u64, .f64]) F64.Data.T
          (.sub64 (.f64 wOne64) (.ofBits64 (v# 0)))).evalM m poolW (.cons (absW x) (.cons x .nil))) x
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 then
        f64w (0x7ff0000000000000#64 ^^^ (bits64 x &&& wSgn64)).toNat
      else d64 wNaN64 := by
  have hw := sp64_absW x
  have he : (bits64 x &&& 0x7fffffffffffffff#64 = 0x3ff0000000000000#64) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
    rw [← BitVec.toNat_inj, hw]; rfl
  change (erfinvWBody F64.Data.T F64.Data.Z).evalM m poolW (.cons x .nil) = _
  unfold erfinvWBody nanIR wTiny
  simp only [Exp.evalM, Env.get, cenWIR_evalM, decide_eq_true_eq]
  simp only [he, hw]
  rfl

private theorem inv_close (m : Mode) {x : Binary64} (fx : Fin64 x) (h : |val x| < 1) :
    Fin64 (anyInv.runM m x) ∧
      |val (anyInv.runM m x) - erfInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (val x)) := by
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    by_contra hge
    have := word_ge fx (c := 0x3ff0000000000000) (by norm_num) hge
    rw [wa_one] at this; linarith only [this, h]
  rw [inv_run]
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fe0000000000000
  · rw [ite_eq_left h0]
    have hh := (word_cmp fx (c := 0x3fe0000000000000) (by norm_num)).1 h0
    rw [wa_half] at hh
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
    · rw [ite_eq_left ht]
      have := (word_cmp fx (c := 0x3e40000000000000) (by norm_num)).1 ht
      rw [wa_tiny] at this
      exact tn_spec m fx this.le
    · rw [ite_eq_right ht]
      have lo := word_ge fx (c := 0x3e40000000000000) (by norm_num) ht
      rw [wa_tiny] at lo
      obtain ⟨f, e⟩ := cenM_spec m fx (le_trans (by norm_num) lo) hh.le
      refine ⟨f, close_tail (e.trans ?_)⟩
      rw [show u = 1 / 2 ^ 53 by norm_num [u]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · rw [ite_eq_right h0, ite_eq_left hw]
    obtain ⟨f1, v1, l0, l1⟩ := one_sub m fx (by omega) hw
    have e1 : (Exp.sub64 (Γ := [.u64, .f64]) (.f64 wOne64) (.ofBits64 (v# 0))).evalM m poolW
        (.cons (absW x) (.cons x .nil)) = sub64M m (f64w wOne64) (d64 (absW x).toNat) := rfl
    obtain ⟨f2, y25, e2⟩ := tail_ok m poolW _ _ e1 f1
      (by rw [v1]; exact m1022.trans (by linarith only [l1])) (by rw [v1]; linarith only [l0])
    have e : erfcInv (val (sub64M m (f64w wOne64) (d64 (absW x).toNat))) = erfInv (|val x|) := by
      rw [v1]; unfold erfcInv; rw [sub_sub_cancel]
    rw [e] at y25 e2
    exact sgn_close fx f2 h (close35 (le_trans (by norm_num) y25) e2)

private theorem inv_nan (m : Mode) {x : Binary64}
    (h : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ExecFloat.Binary.isNaN (anyInv.runM m x) = true := by
  rw [inv_run, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact sp64_isNaN_nan

private theorem zero_mul (m : Mode) :
    mul64M m (d64 0) (f64w wHalfPi) = d64 0 ∧ mul64M m (d64 (2 ^ 63)) (f64w wHalfPi) = d64 (2 ^ 63) := by
  constructor <;> apply Configured.Family.toModel_injective <;> cases m <;> decide +kernel

private theorem inv_ends (m : Mode) : ErfinvEnds64 (anyInv.runM m) := by
  have hone : ∀ x : Binary64, Fin64 x → |val x| = 1 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
    intro x fx h
    obtain ⟨a, -, c⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_one] at a c
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000 with h' | h' | h'
    · exact absurd (a h') (by rw [h]; exact lt_irrefl _)
    · exact h'
    · exact absurd (c h') (by rw [h]; exact lt_irrefl _)
  refine ⟨fun x fx h => ?_, fun x fx h => ?_, fun x fx h => ?_, fun x fx h => inv_nan m ?_, ?_, ?_,
    fun x hx => inv_nan m ?_⟩
  · have z := sp64_zero fx h
    rw [inv_run, ite_eq_left (by rw [z]; norm_num), ite_eq_left (by rw [z]; norm_num)]
    have hlt := toNatBits_lt64 x
    have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by omega
    have ex : x = d64 (ExecFloat.Binary.toNatBits x) := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    rcases this with e | e <;> rw [e] at ex <;> rw [ex]
    · exact (zero_mul m).1
    · exact (zero_mul m).2
  · have h1 := hone x fx (by rw [h, abs_one])
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hge
      have := (val_word_sign x fx).2.1 (by omega); rw [h] at this; norm_num at this
    rw [inv_run, h1, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
      show bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) from rfl]
    unfold wSgn64
    rw [sp64_sign_mask _ (toNatBits_lt64 x), ite_eq_left hs]
    rfl
  · have h1 := hone x fx (by rw [h, abs_neg, abs_one])
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hlt
      have := (val_word_sign x fx).1 hlt; rw [h] at this; norm_num at this
    rw [inv_run, h1, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
      show bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) from rfl]
    unfold wSgn64
    rw [sp64_sign_mask _ (toNatBits_lt64 x), ite_eq_right hs]
    rfl
  · by_contra hge
    obtain ⟨a, b, -⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_one] at a b
    rcases lt_or_eq_of_le (not_lt.1 hge) with h' | h'
    · linarith only [a h', h]
    · linarith only [b h', h]
  · exact inv_nan m (by rw [sp64_inf_val]; norm_num)
  · exact inv_nan m (by rw [sp64_ninf_val]; norm_num)
  · have := sp64_nan_word hx; omega

/-- **`erfinv` in every mode.** -/
theorem inv_spec (m : Mode) : ErfinvSpec64 (anyInv.runM m) 2 :=
  ⟨fun _ fx h => inv_close m fx h, inv_ends m⟩

/-! ## `erfcinv` -/

/-- The shell in the mode `m`. -/
theorem invIR_evalM (m : Mode) {a b c z o : ℕ} (ha : a < 2 ^ 64) (hb : b + 1 < 2 ^ 64)
    (hc : c < 2 ^ 64) (hz : z < 2 ^ 64) (ho : o < 2 ^ 64) (tl mid tr : Exp [.u64, .f64] .f64)
    (x : Binary64) :
    (invIR a b c z o tl mid tr).evalM m poolW (.cons x .nil) =
      invF a b c z o (fun x => tl.evalM m poolW (.cons (bits64 x) (.cons x .nil)))
        (fun x => mid.evalM m poolW (.cons (bits64 x) (.cons x .nil)))
        (fun x => tr.evalM m poolW (.cons (bits64 x) (.cons x .nil))) x := by
  have hw := toNatBits_lt64 x
  have hn : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
  have h0 : (bits64 x = 0#64) ↔ ExecFloat.Binary.toNatBits x = 0 := by
    rw [← BitVec.toNat_inj, hn]; rfl
  have hc' : (bits64 x = BitVec.ofNat 64 c) ↔ ExecFloat.Binary.toNatBits x = c := by
    rw [← BitVec.toNat_inj, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  have hn0 : (bits64 x = wSgn64) ↔ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by
    rw [← BitVec.toNat_inj, hn]; rfl
  simp only [invIR, nanIR, Exp.evalM, Env.get, decide_eq_true_eq, invF]
  simp only [h0, hc', hn0, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc]
  split_ifs <;> first | rfl | simp only [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt ho]

noncomputable def erfcinvTailM (m : Mode) (x : Binary64) : Binary64 :=
  (Exp.ite (.ult (v# 0) (.word 0x0010000000000000#64)) (tailSubIR F64.Data.T (v# 1))
    (tailWIR F64.Data.T (v# 1)) : Exp [.u64, .f64] .f64).evalM m poolW (.cons (bits64 x) (.cons x .nil))

private noncomputable def midM (m : Mode) (x : Binary64) : Binary64 :=
  (Exp.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.f64 0)
    (cenWIR F64.Data.Z (.sub64 (.f64 wOne64) (v# 1))) : Exp [.u64, .f64] .f64).evalM m poolW
    (.cons (bits64 x) (.cons x .nil))

private noncomputable def upM (m : Mode) (x : Binary64) : Binary64 :=
  (Exp.neg64 (tailWIR F64.Data.T (.sub64 (.f64 0x4000000000000000) (v# 1))) :
    Exp [.u64, .f64] .f64).evalM m poolW (.cons (bits64 x) (.cons x .nil))

private theorem cinv_run (m : Mode) (x : Binary64) :
    anyCinv.runM m x = invF 0x3fe0000000000000 0x3ff8000000000000 0x4000000000000000
      0x7ff0000000000000 0xfff0000000000000 (erfcinvTailM m) (midM m) (upM m) x :=
  invIR_evalM m (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ x

theorem erfcinvTailM_ok (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1 / 2) :
    Fin64 (erfcinvTailM m x) ∧ 2 / 5 ≤ erfcInv (val x) ∧
      |val (erfcinvTailM m x) - erfcInv (val x)| ≤ 35 / 10 / 2 ^ 53 * erfcInv (val x) := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hge
    exact absurd ((val_word_sign x fx).2.1 (by omega)) (not_le.2 h0)
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have hne : ExecFloat.Binary.toNatBits x ≠ 0 := by
    intro e
    exact absurd ((val_word_sign x fx).2.2.2 (by rw [e]; norm_num)) h0.ne'
  have hn : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
  unfold erfcinvTailM
  by_cases hsub : ExecFloat.Binary.toNatBits x < 2 ^ 52
  · have hsub' : 1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 52 :=
      ⟨by omega, hsub⟩
    obtain ⟨f, y, e, r⟩ := tailSubM_spec m hsub'
    have ev : (Exp.ite (.ult (v# 0) (.word 0x0010000000000000#64)) (tailSubIR F64.Data.T (v# 1))
        (tailWIR F64.Data.T (v# 1)) : Exp [.u64, .f64] .f64).evalM m poolW
        (.cons (bits64 x) (.cons x .nil)) = tailSubM m F64.Data.T x := by
      simp only [Exp.evalM, Env.get, decide_eq_true_eq]
      rw [ite_eq_left (by rw [hn]; exact hsub)]
      exact sub_eval m poolW _ _ r
    rw [ev]; exact ⟨f, y, e⟩
  · have lo := word_ge fx (c := 2 ^ 52) (by norm_num) (by rw [hm]; exact hsub)
    rw [show wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) by unfold wordAbs; norm_num, abs_of_pos h0] at lo
    have ev : (Exp.ite (.ult (v# 0) (.word 0x0010000000000000#64)) (tailSubIR F64.Data.T (v# 1))
        (tailWIR F64.Data.T (v# 1)) : Exp [.u64, .f64] .f64).evalM m poolW
        (.cons (bits64 x) (.cons x .nil)) =
        (tailWIR F64.Data.T (v# 1) : Exp [.u64, .f64] .f64).evalM m poolW
          (.cons (bits64 x) (.cons x .nil)) := by
      simp only [Exp.evalM, Env.get, decide_eq_true_eq]
      rw [ite_eq_right (by rw [hn]; exact hsub)]
    rw [ev]
    exact tail_ok m poolW _ _ rfl fx lo h1.le

private theorem cinv_close (m : Mode) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x)
    (h2 : val x < 2) : Fin64 (anyCinv.runM m x) ∧
      |val (anyCinv.runM m x) - erfcInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfcInv (val x)) := by
  rw [cinv_run]
  refine invF_dom Erfcinv.F64.P2.Gen.cuts fx h0 h2 (fun r => Fin64 r ∧ |val r - erfcInv (val x)| ≤
    2 ^ (2 : ℤ) * ulp (erfcInv (val x))) (fun h => ?_) (fun h h' => ?_) (fun h => ?_)
  · obtain ⟨f1, hy, e1⟩ := erfcinvTailM_ok m fx h0 h
    exact ⟨f1, close35 (le_trans (by norm_num) hy) e1⟩
  · have hn : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := word64_toNat x
    have hw1 : (bits64 x = 0x3ff0000000000000#64) ↔
        ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
      rw [← BitVec.toNat_inj, hn]; rfl
    by_cases h1 : val x = 1
    · have hx : x = f64w wOne64 := eq_one fx h1
      have ew : ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 := by
        rw [hx]; decide +kernel
      have ev : midM m x = d64 0 := by
        unfold midM
        simp only [Exp.evalM, Env.get, decide_eq_true_eq]
        rw [ite_eq_left (hw1.2 ew)]
      obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      change Fin64 (d64 0) at f0
      change val (d64 0) = _ at v0
      have y0 : erfcInv 1 = 0 := by unfold erfcInv; rw [sub_self]; exact erfInv_zero
      refine ⟨by rw [ev]; exact f0, ?_⟩
      rw [ev, v0, h1, y0]; push_cast; rw [sub_zero, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (by positivity) (ulp64_ge_min _))
    · have ew : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000 := by
        intro e
        refine h1 ?_
        obtain ⟨-, -, -, vx⟩ := sp64_abs fx (by rw [e]; norm_num)
        rw [e, abs_of_pos h0] at vx
        rw [vx]; exact wa_one
      obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
      change Fin64 (f64w wOne64) at f1
      change val (f64w wOne64) = _ at v1
      push_cast at v1
      obtain ⟨n, hn'⟩ := exists_int_of_le (onGrid_val fx) (-1) (by
        rw [abs_of_pos h0]; norm_num; exact h)
      have en : (1 : ℝ) - val x = ((2 ^ 53 - n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
        rw [hn']; push_cast; norm_num; ring
      have half : |1 - val x| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith only [h, h']
      have low : 1 / 2 ^ 60 ≤ |1 - val x| := by
        have k : (2 : ℤ) ^ 53 - n ≠ 0 := by
          intro e
          rw [e] at en
          push_cast at en
          rw [MulZeroClass.zero_mul] at en
          exact h1 (by linarith only [en])
        have : (1 : ℝ) ≤ |((2 ^ 53 - n : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs k
        rw [en, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right this (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le)
        norm_num
      have hg : OnGrid (1 - val x) := by
        refine ⟨2 ^ 53 - n, -53, en, ?_, by norm_num⟩
        have h2' : |((2 ^ 53 - n : ℤ) : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := by
          have e2 : ((2 ^ 53 - n : ℤ) : ℝ) = (1 - val x) * 2 ^ 53 := by
            rw [en, mul_assoc, show (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 by norm_num, mul_one]
          rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)]
          have := mul_le_mul_of_nonneg_right half (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
          push_cast
          exact lt_of_le_of_lt this (by norm_num)
        rw [← Int.cast_abs] at h2'
        exact Int.cast_lt.1 h2'
      obtain ⟨f, v⟩ := subM_exact m (a := f64w wOne64) (b := x) f1 fx (by
        rw [v1]; exact half.trans (le_trans (by norm_num) big)) (by rw [v1]; exact hg)
      change Fin64 (sub64M m (f64w wOne64) x) at f
      change val (sub64M m (f64w wOne64) x) = _ at v
      rw [v1] at v
      have ev : midM m x = cenM m F64.Data.Z (sub64M m (f64w wOne64) x) := by
        unfold midM
        simp only [Exp.evalM, Env.get, decide_eq_true_eq, cenWIR_evalM]
        rw [ite_eq_right (fun e => ew (hw1.1 e))]
      obtain ⟨f2, e2⟩ := cenM_spec m f (by rw [v]; exact low) (by rw [v]; exact half)
      rw [v] at e2
      refine ⟨by rw [ev]; exact f2, ?_⟩
      rw [ev]
      refine close_tail (e2.trans ?_)
      rw [show u = 1 / 2 ^ 53 by norm_num [u]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · obtain ⟨f1, v1⟩ := of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)
    change Fin64 (f64w 0x4000000000000000) at f1
    change val (f64w 0x4000000000000000) = _ at v1
    push_cast at v1
    have hf := (Erfcinv.F64.P2.Gen.sub_ok (w := 0x4000000000000000) (k := 2) (by decide +kernel) fx
      (by linarith only [h]) (by push_cast; rw [abs_le]; constructor <;> linarith only [h, h2])).2
    change val (f64w 0x4000000000000000 - x) = ((2 : ℕ) : ℝ) - val x at hf
    push_cast at hf
    have hg : OnGrid (2 - val x) := by
      rw [← hf]
      have h1023 : |val (f64w 0x4000000000000000) - val x| ≤ 2 ^ (1023 : ℤ) := by
        rw [v1, abs_of_pos (by linarith only [h2])]
        exact le_trans (show 2 - val x ≤ 1 by linarith only [h]) big
      exact onGrid_val (sub_fin f1 fx h1023)
    obtain ⟨f, v⟩ := subM_exact m (a := f64w 0x4000000000000000) (b := x) f1 fx (by
      rw [v1, abs_of_pos (by linarith only [h2])]
      exact le_trans (show 2 - val x ≤ 1 by linarith only [h]) big) (by rw [v1]; exact hg)
    change Fin64 (sub64M m (f64w 0x4000000000000000) x) at f
    change val (sub64M m (f64w 0x4000000000000000) x) = _ at v
    rw [v1] at v
    have lo : 2 ^ (-1022 : ℤ) ≤ 2 - val x := by
      refine m1022.trans ?_
      obtain ⟨n, hn'⟩ := exists_int_of_le (onGrid_val fx) (-1) (by
        rw [abs_of_pos h0]; norm_num; exact le_trans (by norm_num) h.le)
      have en : (2 : ℝ) - val x = ((2 ^ 54 - n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
        rw [hn']; push_cast; norm_num; ring
      have k : (0 : ℤ) < 2 ^ 54 - n := by
        by_contra c
        have : ((2 ^ 54 - n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 c
        have := mul_nonpos_of_nonpos_of_nonneg this
          (zpow_pos (by norm_num : (0 : ℝ) < 2) (-53)).le
        linarith only [this, en, h2]
      have : (1 : ℝ) ≤ ((2 ^ 54 - n : ℤ) : ℝ) := by exact_mod_cast k
      rw [en]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right this (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le)
      norm_num
    have e0 : (Exp.sub64 (Γ := [.u64, .f64]) (.f64 0x4000000000000000) (v# 1)).evalM m poolW
        (.cons (bits64 x) (.cons x .nil)) = sub64M m (f64w 0x4000000000000000) x := rfl
    obtain ⟨f2, y25, e2⟩ := tail_ok m poolW _ _ e0 f (by rw [v]; exact lo)
      (by rw [v]; linarith only [h])
    have e : erfcInv (val (sub64M m (f64w 0x4000000000000000) x)) = -erfcInv (val x) := by
      rw [v, erfcInv_two_sub h0 h2]
    rw [e] at y25 e2
    refine ⟨neg_fin f2, close_tail ?_⟩
    change |val (-_) - _| ≤ _
    rw [val_neg f2, abs_of_neg (by linarith only [y25] : erfcInv (val x) < 0),
      show u = 1 / 2 ^ 53 by norm_num [u]]
    set z := val ((tailWIR F64.Data.T (.sub64 (.f64 0x4000000000000000) (v# 1)) :
      Exp [.u64, .f64] .f64).evalM m poolW (.cons (bits64 x) (.cons x .nil)))
    rw [show -z - erfcInv (val x) = -(z - -erfcInv (val x)) by ring, abs_neg]
    exact e2.trans (mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by norm_num) y25))

private theorem cinv_ends (m : Mode) : ErfcinvEnds64 (anyCinv.runM m) := by
  have e : anyCinv.runM m = invF 0x3fe0000000000000 0x3ff8000000000000 0x4000000000000000
      0x7ff0000000000000 0xfff0000000000000 (erfcinvTailM m) (midM m) (upM m) := funext (cinv_run m)
  rw [e]
  obtain ⟨a, b, c, d, e, f⟩ := invF_ends (z := 0x7ff0000000000000) (o := 0xfff0000000000000)
    (tl := erfcinvTailM m) (mid := midM m) (tr := upM m) Erfcinv.F64.P2.Gen.cuts
  refine ⟨fun x fx h => ?_, a, b, c, d, e, f⟩
  refine invF_dom Erfcinv.F64.P2.Gen.cuts fx (by rw [h]; norm_num) (by rw [h]; norm_num)
    (fun r => r = ExecFloat.Binary.ofNatBits 0) (fun h' => ?_) (fun _ _ => ?_) (fun h' => ?_)
  · rw [h] at h'; norm_num at h'
  · have hx : x = f64w wOne64 := eq_one fx h
    have ew : bits64 x = 0x3ff0000000000000#64 := by rw [hx]; decide +kernel
    unfold midM
    simp only [Exp.evalM, Env.get, decide_eq_true_eq]
    rw [ite_eq_left ew]
  · rw [h] at h'; norm_num at h'

/-- **`erfcinv` in every mode.** -/
theorem cinv_spec (m : Mode) : ErfcinvSpec64 (anyCinv.runM m) 2 :=
  ⟨fun _ fx h0 h2 => cinv_close m fx h0 h2, cinv_ends m⟩

/-! ## Running a program on every input outside round-to-nearest -/

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

theorem runAlt64_wEvery64 (f g : Fn1D) (m : Mode) (hm : m ≠ .nearest) :
    f.runAlt64 g wEvery64 m = g.runM m := funext fun x => by
  unfold Fn1D.runAlt64; exact ite_eq_left ⟨hm, every x⟩

theorem runAlt64_wEvery64_nearest (f g : Fn1D) : f.runAlt64 g wEvery64 .nearest = f.run := funext fun x => by
  unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 rfl)

end Mathri.Special.Erfinv.F64.AnyMode
