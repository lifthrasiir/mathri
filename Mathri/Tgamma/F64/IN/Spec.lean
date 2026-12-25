/-
**`tg64InFn` encloses `Γ(x)`** (`Mathri.Tgamma.TgammaSpec64In`), on the axiom
`Mathri.TMD.tgamma_tmd`:

* `tgInProg_eval`: the program as a case distinction on the word of `x`;
* `tgIn_encl`, `tgIn_spec`.
-/
module

public import Mathri.Tgamma.F64.IN.Fn
public import Mathri.Tgamma.Spec
public import Mathri.Tgamma.F64.CR.Spec
import Mathri.Tgamma.F64.CR.FastSpec
import Mathri.Tgamma.F64.CR.Bounds
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Word
import Mathri.Pow.F64.Shell
import Mathri.F64.Sign
import Mathri.F64.Word
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Tgamma.F64.CR.IntData (tgInt)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The program -/

/-- The accurate path's program on `x`. -/
def tgInAccP (x : Binary64) : Binary64 × Binary64 :=
  let r := tgInAcc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)
  (r.1, r.2.1)

/-- The ends of the cell `n` with the sign word `s`. -/
noncomputable def tgPair (s n : BitVec 64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.ofNatBits (tgInW s n).1.toNat,
    ExecFloat.Binary.ofNatBits (tgInW s n).2.toNat)

/-- Both ends the word `w`. -/
noncomputable def tgPoint (w : BitVec 64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.ofNatBits w.toNat, ExecFloat.Binary.ofNatBits w.toNat)

/-- The quiet NaNs. -/
noncomputable def tgNaNs : Binary64 × Binary64 :=
  (ExecFloat.Binary.ofNatBits 0x7ff8000000000000, ExecFloat.Binary.ofNatBits 0x7ff8000000000000)

/-- The table's cell at `x`. -/
def tgTblW (x : Binary64) : BitVec 64 :=
  (tgTableIR (Γ := [.f64]) (v# 0)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

/-- The program's value. -/
noncomputable def tgInV (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  if (tgA x).toNat < 0x7ff0000000000000 then
    if tgA x = 0#64 then
      tgPoint (0x7ff0000000000000#64 ||| (tgB x &&& 0x8000000000000000#64))
    else if decide (x < fw 0x406573fae561f648) then
      if yNotIntD (tgA x) then
        if (tgA x).toNat < 0x3950000000000000 then
          tgPair (tgB x &&& 0x8000000000000000#64) (tgTinyW x)
        else if decide (fw 0xc067000000000000 < x) then tgInM nf x (tgInAccP x)
        else tgPair (tgUnderW (tgA x)) 0#64
      else if (tgB x).toNat < 0x8000000000000000 then
        if decide (x < fw 0x4038000000000000) then tgPoint (cellExW 0#64 (tgTblW x))
        else tgPair 0#64 (tgTblW x)
      else tgNaNs
    else
      (ExecFloat.Binary.ofNatBits 0x7fefffffffffffff,
        ExecFloat.Binary.ofNatBits 0x7ff0000000000000)
  else if tgB x = 0xfff0000000000000#64 then tgNaNs
  else (x + x, x + x)

/-- A pair as the program returns it. -/
private def trip (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

private abbrev pool0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private theorem flag_eval {Γ : List Ty} {s t : Ty} (k : Flag) (a : Exp Γ s) (c : Exp Γ t)
    (σ : Env Γ) (q : Nat → Binary32) : (Exp.flag k a c).evalP q σ = c.evalP q σ := by
  simp only [Exp.evalP]

private theorem or_eval {Γ : List Ty} (a c : Exp Γ .u64) (σ : Env Γ) (q : Nat → Binary32) :
    (Exp.or a c).evalP q σ = a.evalP q σ ||| c.evalP q σ := by
  simp only [Exp.evalP]

private theorem table_eval (x : Binary64) (σ : Env [.u64, .u64, .f64])
    (h : σ.get (.succ (.succ .zero)) = x) :
    (tgTableIR (Γ := [.u64, .u64, .f64]) (v# 2)).evalP pool0 σ = tgTblW x := by
  unfold tgTblW
  simp only [tgTableIR, Exp.evalP, h]
  rfl

theorem tgInProg_eval (nf : Bool) (x : Binary64) : (tg64InFn nf).run x = tgInV nf x := by
  have e : (tg64InFn nf).run x =
      let r := (tgInProg nf).evalP pool0 (.cons x .nil)
      (r.1, r.2.1) := rfl
  have key : (tgInProg nf).evalP pool0 (.cons x .nil) = trip (tgInV nf x) := by
    set σ : Env [.u64, .u64, .f64] := .cons (tgA x) (.cons (tgB x) (.cons x .nil)) with hσ
    have g0 : σ.get .zero = tgA x := by rw [hσ, get0]
    have g1 : σ.get (.succ .zero) = tgB x := by rw [hσ, getS, get0]
    have g2 : σ.get (.succ (.succ .zero)) = x := by rw [hσ, getS, getS, get0]
    have point : (tgPointIR (.or (.word 0x7ff0000000000000#64)
        (.and (v# 1) (.word 0x8000000000000000#64)))).evalP pool0 σ =
        trip (tgPoint (0x7ff0000000000000#64 ||| (tgB x &&& 0x8000000000000000#64))) := by
      simp only [tgPointIR, ev_tcons, ev_tnil, ev_ofBits, or_eval, ev_and, ev_word, ev_var, g1]
      rfl
    have tiny : (Exp.let_ "n" (tgTinyIR (v# 2))
        (.let_ "s" (.and (v# 2) (.word 0x8000000000000000#64)) tgInCellIR)).evalP pool0 σ =
        trip (tgPair (tgB x &&& 0x8000000000000000#64) (tgTinyW x)) := by
      rw [ev_let, tgTinyIR_eval, ev_let, ev_and, ev_word, ev_var, getS, g1, tgInCellIR_eval,
        ev_var, g2]
      rfl
    have mid : (Exp.call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_tgin_main") .dontCare
        (tg64InIR nf "gam64_tgin_acc" tgInAcc) (.tcons (v# 2) .tnil)).evalP pool0 σ =
        trip (tgInM nf x (tgInAccP x)) := by
      rw [ev_call1, ev_var, g2]
      exact tg64InIR_eval nf _ _ x (tgInAccP x) rfl
    have under : (Exp.flag .underflow (.f64 1)
        (.let_ "n" (.word 0#64) (.let_ "s" (tgUnderIR (v# 1)) tgInCellIR))).evalP pool0 σ =
        trip (tgPair (tgUnderW (tgA x)) 0#64) := by
      rw [flag_eval, ev_let, ev_word, ev_let, tgUnderIR_eval, ev_var, getS, g0, tgInCellIR_eval]
      rfl
    have exact : (Exp.let_ "n" (tgTableIR (v# 2))
        (.let_ "s" (.word 0#64) cellExIR)).evalP pool0 σ =
        trip (tgPoint (cellExW 0#64 (tgTblW x))) := by
      rw [ev_let, table_eval x σ g2, ev_let, ev_word, cellExIR_eval]
      rfl
    have cell : (Exp.let_ "n" (tgTableIR (v# 2))
        (.let_ "s" (.word 0#64) tgInCellIR)).evalP pool0 σ =
        trip (tgPair 0#64 (tgTblW x)) := by
      rw [ev_let, table_eval x σ g2, ev_let, ev_word, tgInCellIR_eval]
      rfl
    have bad : (tgBadInIR (v# 2)).evalP pool0 σ = trip tgNaNs := by
      simp only [tgBadInIR, flag_eval, ev_tcons, ev_tnil, ev_ofBits, ev_word]
      rfl
    have over : (Exp.flag .overflow (.f64 0x7fe0000000000000)
        (.tcons (.ofBits64 (.word 0x7fefffffffffffff#64))
          (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) .tnil))).evalP pool0 σ =
        trip (ExecFloat.Binary.ofNatBits 0x7fefffffffffffff,
          ExecFloat.Binary.ofNatBits 0x7ff0000000000000) := by
      simp only [flag_eval, ev_tcons, ev_tnil, ev_ofBits, ev_word]
      rfl
    have nanx : (Exp.tcons (.add64 (v# 2) (v# 2))
        (.tcons (.add64 (v# 2) (v# 2)) .tnil)).evalP pool0 σ = trip (x + x, x + x) := by
      simp only [ev_tcons, ev_tnil, ev_add, ev_var, g2]
      rfl
    have eb : (Exp.bits64 (v# 0) : Exp [.f64] .u64).evalP pool0 (.cons x .nil) = tgB x := by
      rw [ev_bits, ev_var, get0]
    have ea : (Exp.and (v# 0) (.word 0x7fffffffffffffff#64) : Exp [.u64, .f64] .u64).evalP
        pool0 (.cons (tgB x) (.cons x .nil)) = tgA x := by
      rw [ev_and, ev_var, get0, ev_word]
    unfold tgInProg tgInV
    rw [ev_note, ev_note, ev_note, ev_let, eb, ev_let, ea, ← hσ]
    simp only [apply_ite trip]
    rw [ev_ite, ev_ite, ev_ite, ev_ite, ev_ite, ev_ite, ev_ite, ev_ite, ev_ite]
    simp only [ev_note]
    rw [flag_eval, point, tiny, mid, under, exact, cell, bad, over, nanx]
    simp only [ev_ult, ev_eq, ev_word, ev_var, g0, g1, g2, ev_lt, ev_f64, yNotIntDIR_eval,
      decide_eq_true_eq]
    rfl
  rw [e, key]
  rfl

/-! ## The finite arguments -/

-- The body is a variable: `simp` must not unfold the accurate program.
private theorem in_call (B : Exp [.f64] (.tup [.u64, .u64])) (x : Binary64) (s n : BitVec 64)
    (h : B.evalP pool0 (.cons x .nil) = (s, (n, ()))) :
    (Exp.unpack (names := ["s", "n"])
        (.call (ps := [.f64]) (params := ["x"]) "tgamma_cell" .cold B (.tcons (v# 0) .tnil))
        (.let_ "s" (v# 1) tgInCellIR)).evalP pool0 (.cons x .nil) = trip (tgPair s n) := by
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  exact tgInCellIR_eval s n _

/-- **The accurate path encloses `Γ x`** on its domain. -/
theorem tg_in_acc {x : Binary64} (fx : Fin64 x) (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|)
    (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop) (hni : ∀ j : ℤ, val x ≠ j) :
    EnclX (tgInAccP x).1 (tgInAccP x).2 (Real.Gamma (val x)) := by
  have v : tgInAccP x = tgPair (tgSgn x) (ow (tgAccN x)) := by
    have e : tgInAcc.evalP pool0 (.cons x .nil) = trip (tgPair (tgSgn x) (ow (tgAccN x))) :=
      in_call tgCellBody x _ _ (tg_acc_words fx h106 hlo hhi hni)
    change ((tgInAcc.evalP pool0 (.cons x .nil)).1,
      (tgInAcc.evalP pool0 (.cons x .nil)).2.1) = _
    rw [e]
    rfl
  have h50 : |val x| ≤ 2 ^ 50 := by
    have htop : TMD.tgammaTop ≤ 184 := by unfold TMD.tgammaTop; norm_num
    have : |val x| ≤ 184 := abs_le.2 ⟨hlo.le, hhi.le.trans htop⟩
    exact this.trans (by norm_num)
  obtain ⟨s, hs⟩ := tg_sign fx h50 hni
  rw [v, s]
  exact enclX_cell _ hs (acc_cellOK fx h106 hlo hhi hni)

private theorem tbl_small : ∀ n < 24, tgInt.getD (n - 1) 0 / 2 < 0x7fd0000000000000 := by
  decide +kernel

/-- **`Γ x` is enclosed** on every finite `x` that is no pole. -/
theorem tgIn_encl (nf : Bool) {x : Binary64} (fx : Fin64 x) (reg : Reg (val x)) :
    EnclX ((tg64InFn nf).run x).1 ((tg64InFn nf).run x).2 (Real.Gamma (val x)) := by
  rw [tgInProg_eval]
  have h0 : val x ≠ 0 := by
    have := reg 0
    rwa [Nat.cast_zero, neg_zero] at this
  have af : (tgA x).toNat < 0x7ff0000000000000 := by
    rw [ax_toNatD]
    exact (sp64_fin_lt fx).trans_le (by norm_num)
  have an : ¬ tgA x = 0#64 := by
    intro c
    have := congrArg BitVec.toNat c
    rw [ax_toNatD] at this
    exact h0 ((val_word_sign x fx).2.2.2 this)
  unfold tgInV
  rw [ite_eq_left af, ite_eq_right an]
  have top : Fin64 (fw 0x406573fae561f648) ∧
      val (fw 0x406573fae561f648) = (6038495938344520 / 2 ^ 45 : ℚ) :=
    of_decodes (by decide +kernel)
  have topv : val (fw 0x406573fae561f648) = TMD.tgammaTop := by
    rw [top.2]; unfold TMD.tgammaTop; push_cast; rfl
  have low : Fin64 (fw 0xc067000000000000) ∧ val (fw 0xc067000000000000) = (-184 : ℚ) :=
    of_decodes (by decide +kernel)
  have mid : Fin64 (fw 0x4038000000000000) ∧ val (fw 0x4038000000000000) = (24 : ℚ) :=
    of_decodes (by decide +kernel)
  have dt := lt_dec fx top.1
  rw [topv] at dt
  by_cases ht : decide (x < fw 0x406573fae561f648) = true
  swap
  · rw [ite_eq_right ht]
    have hx := not_lt.1 (mt dt.2 ht)
    have G := gamma_overflow hx
    have G0 : 0 < Real.Gamma (val x) := lt_of_lt_of_le (by positivity) G
    have c : CellOK64 |Real.Gamma (val x)| (2047 * 2 ^ 53) := by
      rw [abs_of_pos G0]
      exact ⟨fun d => absurd d (not_lt.2 G), fun _ => rfl, fun _ => G⟩
    have r := enclX_cell false (v := Real.Gamma (val x))
      ⟨fun d => absurd d (not_lt.2 G0.le), fun d => absurd d Bool.false_ne_true⟩ c
    have e1 : (tgInW (sgw false) (ow (2047 * 2 ^ 53))).1.toNat = 0x7fefffffffffffff := by
      decide +kernel
    have e2 : (tgInW (sgw false) (ow (2047 * 2 ^ 53))).2.toNat = 0x7ff0000000000000 := by
      decide +kernel
    rwa [e1, e2] at r
  rw [ite_eq_left ht]
  have hhi := dt.1 ht
  by_cases hi : yNotIntD (tgA x) = true
  swap
  · rw [ite_eq_right hi]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, val x = j := by
      have := mt (tg_notInt fx h0).2 hi
      push Not at this
      exact this
    have pos : 0 < val x := by
      rcases lt_or_gt_of_ne h0 with h | h
      · have j0 : j < 0 := by exact_mod_cast (hj ▸ h)
        refine absurd ?_ (reg (-j).toNat)
        have e : (((-j).toNat : ℕ) : ℤ) = -j := Int.toNat_of_nonneg (by omega)
        have e' : (((-j).toNat : ℕ) : ℝ) = -(j : ℝ) := by exact_mod_cast e
        rw [e', neg_neg, hj]
      · exact h
    have sb : (tgB x).toNat < 0x8000000000000000 := by
      rw [show (tgB x).toNat = ExecFloat.Binary.toNatBits x from ux_toNatD x]
      by_contra c
      exact absurd ((val_word_sign x fx).2.1 (not_lt.1 c)) (not_le.2 pos)
    rw [ite_eq_left sb]
    obtain ⟨n, n1, n2, hv, et⟩ := tg_table fx pos hhi hj
    obtain ⟨hk, G0, cases⟩ := tg_int_cell n1 n2
    have s : Real.Gamma n < 0 ↔ false = true :=
      ⟨fun c => absurd c (not_lt.2 G0.le), fun c => absurd c Bool.false_ne_true⟩
    have et' : tgTblW x = ow (tgInt.getD (n - 1) 0) := et
    have dm := lt_dec fx mid.1
    rw [mid.2] at dm
    push_cast at dm
    rw [et', hv]
    by_cases hm : decide (x < fw 0x4038000000000000) = true
    · rw [ite_eq_left hm]
      have n24 : n < 24 := by
        have := dm.1 hm
        rw [hv] at this
        exact_mod_cast this
      rcases cases with ⟨-, g, ev⟩ | ⟨c, -⟩
      swap
      · omega
      exact cellEx_enclX false (tbl_small n n24) ev g s
    · rw [ite_eq_right hm]
      have n24 : 24 ≤ n := by
        have := not_lt.1 (mt dm.2 hm)
        rw [hv] at this
        exact_mod_cast this
      rcases cases with ⟨c, -⟩ | ⟨-, c⟩
      · omega
      exact enclX_cell false s c
  rw [ite_eq_left hi]
  have hni := (tg_notInt fx h0).1 hi
  by_cases hs : (tgA x).toNat < 0x3950000000000000
  · rw [ite_eq_left hs]
    have small := (tg_small fx).1 hs
    obtain ⟨n, en, c⟩ := tgTinyW_ok fx h0 small
    have s : Real.Gamma (val x) < 0 ↔ decide (val x < 0) = true := by
      rw [decide_eq_true_eq]; exact tg_tiny_sign h0 small
    rw [tg_signbit fx h0, en]
    exact enclX_cell _ s c
  rw [ite_eq_right hs]
  have h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x| := not_lt.1 (mt (tg_small fx).2 hs)
  have dl := lt_dec low.1 fx
  rw [low.2] at dl
  push_cast at dl
  by_cases hl : decide (fw 0xc067000000000000 < x) = true
  · rw [ite_eq_left hl]
    have hlo := dl.1 hl
    exact tgInM_spec nf fx h106 hlo hhi hni (tg_in_acc fx h106 hlo hhi hni)
  rw [ite_eq_right hl]
  have hlo : val x ≤ -184 := not_lt.1 (mt dl.2 hl)
  have c := tg_under_cell fx hlo hni
  have eu : tgA x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNatD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num))
      (by norm_num))]
  rw [eu, tgUnder_sign fx hlo hni]
  exact enclX_cell _ (by rw [decide_eq_true_eq]) c

/-! ## The special values -/

private theorem add_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (x + x) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

private theorem nans_nan : ExecFloat.Binary.isNaN tgNaNs.1 = true ∧
    ExecFloat.Binary.isNaN tgNaNs.2 = true := by
  unfold tgNaNs
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem tgIn_spec (nf : Bool) : TgammaSpec64In (tg64InFn nf).run := by
  refine ⟨fun x fx reg => tgIn_encl nf fx reg, ?_, ?_, ?_, fun x hx => ?_, ?_,
    fun x fx n hn hv => ?_⟩
  all_goals rw [tgInProg_eval]
  · unfold tgInV
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    unfold tgPoint
    exact Prod.ext (by decide +kernel) (by decide +kernel)
  · unfold tgInV
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    unfold tgPoint
    exact Prod.ext (by decide +kernel) (by decide +kernel)
  · unfold tgInV
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
    exact Prod.ext (by decide +kernel) (by decide +kernel)
  · have hw := sp64_nan_word hx
    unfold tgInV
    rw [ite_eq_right (by rw [ax_toNatD]; omega)]
    have hne : ¬ tgB x = 0xfff0000000000000#64 := fun h => by
      have e : (0xfff0000000000000#64 &&& 0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 := by
        decide
      have c : tgA x = 0xfff0000000000000#64 &&& 0x7fffffffffffffff#64 := by
        unfold tgA; rw [h]
      rw [← c, ax_toNatD] at e
      omega
    rw [ite_eq_right hne]
    exact ⟨add_nan hx, add_nan hx⟩
  · unfold tgInV
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    exact nans_nan
  · have h1 : (1 : ℝ) ≤ |val x| := by
      rw [hv, abs_neg, Nat.abs_cast]; exact_mod_cast hn
    have h0 : val x ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith only [h1]
    have neg : val x < 0 := by
      rw [hv, neg_lt_zero]; exact_mod_cast hn
    have top : Fin64 (fw 0x406573fae561f648) ∧
        val (fw 0x406573fae561f648) = (6038495938344520 / 2 ^ 45 : ℚ) :=
      of_decodes (by decide +kernel)
    have dt := lt_dec fx top.1
    rw [top.2] at dt
    have htop : (0 : ℝ) < ((6038495938344520 / 2 ^ 45 : ℚ) : ℝ) := by
      push_cast; norm_num
    have hi : ¬ yNotIntD (tgA x) = true := fun c =>
      (tg_notInt fx h0).1 c (-(n : ℤ)) (by rw [hv]; push_cast; ring)
    have sb : ¬ (tgB x).toNat < 0x8000000000000000 := fun c => by
      rw [show (tgB x).toNat = ExecFloat.Binary.toNatBits x from ux_toNatD x] at c
      exact absurd ((val_word_sign x fx).1 c) (not_le.2 neg)
    have af : (tgA x).toNat < 0x7ff0000000000000 := by
      rw [ax_toNatD]
      exact (sp64_fin_lt fx).trans_le (by norm_num)
    have an : ¬ tgA x = 0#64 := by
      intro c
      have := congrArg BitVec.toNat c
      rw [ax_toNatD] at this
      exact h0 ((val_word_sign x fx).2.2.2 this)
    unfold tgInV
    rw [ite_eq_left af, ite_eq_right an, ite_eq_left (dt.2 (neg.trans htop)), ite_eq_right hi,
      ite_eq_right sb]
    exact nans_nan

/-! ## No `fail` -/

theorem tgInProg_nofail (nf : Bool) : (tgInProg nf).hasFail = false := by
  have c : ∀ (name : String) (acc : Exp [.f64] (.tup [.f64, .f64])), acc.hasFail = false →
      (tg64InIR nf name acc).hasFail = false := fun name acc h => by
    have p : (crPB nf).hasFail = false := crPB_nofail nf
    simp [tg64InIR, tgInBody, tgEndsIR, tgAccCall, crPIR, tgNearIR, tgRangeIR, tgScaleIR, absD,
      endsSIR, Exp.hasFail, h, p]
  have a : tgInAcc.hasFail = false := by
    have h := tgCellCall_nofail (Γ := [.f64]) (v# 0) rfl
    simp only [tgInAcc, Exp.hasFail, h]
    rfl
  have m := c "gam64_tgin_acc" _ a
  have cell : ∀ Γ : List Ty, (tgInCellIR (Γ := Γ)).hasFail = false := fun _ => rfl
  have ex : ∀ Γ : List Ty, (cellExIR (Γ := Γ)).hasFail = false := fun _ => rfl
  simp only [tgInProg, tgBadInIR, tgPointIR, tgTinyIR, tgTinyB, tgTableIR, tgUnderIR, yNotIntDIR,
    absD, Exp.hasFail, cell, ex, Bool.or_false, Bool.false_or]
  exact m

end Mathri.Tgamma
