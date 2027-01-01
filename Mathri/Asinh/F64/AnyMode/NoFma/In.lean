/-
The interval versions of `Mathri.Asinh.NF.Fn` in every rounding mode, on every input: the ends from the
kernel's `h + l` and width `w` where they pass (`Mathri.Asinh.NF.Ends`), else from the integer accurate paths of the
round-to-nearest `_in` versions (axioms `Mathri.TMD.asinh_in_tmd`, `acosh_in_tmd`, `atanh_in_tmd`); on the
tiny inputs of `asinh` and `atanh`, the ends of the round-to-nearest versions, which have no rounded
operation.
-/
module

public import Mathri.Asinh.F64.AnyMode.NoFma.Ends
public import Mathri.Asinh.F64.IN.Inst
public import Mathri.F64.InShellM
import Mathri.Asinh.F64.IN.NoFma
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log Mathri.NoFma
open Mathri.Log2 (AccIR64)

/-! ## The accurate paths -/

abbrev DA := Mathri.Atan.F64.CR.AccData.D
abbrev D2 := Mathri.Log2.F64.Data.D

private theorem zIR_noRnd (g : ℕ → Gen ℕ) (Γ : List Ty) : (zIR g Γ).noRnd = true :=
  compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _

private theorem accInG_noRnd (Z : List (ℕ × ℕ)) {e : Exp [.u64, .u64, .u64] .f64}
    (h : e.noRnd = true) : (accInG Z e).noRnd = true := by
  simp only [accInG, Exp.noRnd, Bool.true_and, Bool.and_true]
  exact excIR_noRnd rfl (by simp only [Exp.noRnd, h, Bool.and_self]) _

private theorem asCall_noRnd (Γ : List Ty) : (asInAccCall DA D2 Γ).noRnd = true := by
  simp only [asInAccCall, Exp.noRnd, Bool.and_self, Bool.and_true]
  exact accInG_noRnd _ (zIR_noRnd _ _)

private theorem acCall_noRnd (Γ : List Ty) : (acInAccCall DA D2 Γ).noRnd = true := by
  simp only [acInAccCall, Exp.noRnd, Bool.and_self, Bool.and_true]
  exact accInG_noRnd _ (zIR_noRnd _ _)

private theorem atCall_noRnd (Γ : List Ty) : (atInAccCall DA D2 Γ).noRnd = true := by
  simp only [atInAccCall, Exp.noRnd, Bool.and_self, Bool.and_true]
  exact accInG_noRnd _ (zIR_noRnd _ _)

/-- The ends by an accurate path `acc` on the word of `x`. -/
theorem slow_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : AccIR64 acc accF) {Γ : List Ty} (ux : Exp Γ .u64) (ρ : Env Γ) (x : Binary64)
    (hux : ux.evalP pool0 ρ = uxw x) :
    (slowIR acc ux).evalP pool0 ρ =
      ((truncEnds (accF (uxw x))).1, (truncEnds (accF (uxw x))).2, ()) := by
  unfold slowIR
  refine truncEndsIR_eval _ _ ?_
  simp only [Exp.evalP, hux]
  exact hir Γ ρ _

theorem inRange_eval {Γ : List Ty} (ax : Exp Γ .u64) (lo hi : BitVec 64) (ρ : Env Γ) {w : BitVec 64}
    (h : ax.evalP pool0 ρ = w) (hl : lo.toNat ≤ hi.toNat) :
    (inRangeIR ax lo hi).evalP pool0 ρ = true ↔ lo.toNat ≤ w.toNat ∧ w.toNat < hi.toNat := by
  unfold inRangeIR
  simp only [Exp.evalP, h, decide_eq_true_eq, BitVec.toNat_sub]
  have := w.isLt
  have := lo.isLt
  have := hi.isLt
  omega

/-! ## The words -/

theorem uxw_toNat (x : Binary64) : (uxw x).toNat = ExecFloat.Binary.toNatBits x := by
  unfold uxw; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

theorem axw_toNat (x : Binary64) : (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  unfold axw uxw; rw [word64_abs_toNat]

theorem abs_axw {x : Binary64} (hx : Fin64 x) : |val x| = wordVal (axw x).toNat := by
  rw [axw_toNat, abs_val_word hx]

theorem fin_axw (x : Binary64) : Fin64 x ↔ (axw x).toNat < 0x7ff0000000000000 := by
  change ExecFloat.Binary.isFinite x = true ↔ _
  rw [fin_iff_word64, axw_toNat]
  have := toNatBits_lt64 x
  omega

theorem le_abs {x : Binary64} (hx : Fin64 x) {n : ℕ} (h : n ≤ (axw x).toNat) :
    wordVal n ≤ |val x| := by
  rw [abs_axw hx]; exact wordVal_le h

theorem abs_lt {x : Binary64} (hx : Fin64 x) {n : ℕ} (h : (axw x).toNat < n) :
    |val x| < wordVal n := by
  rw [abs_axw hx]; exact wordVal_lt h

private theorem wv_26 : wordVal 0x3e50000000000000 = 1 / 2 ^ 26 := by
  have := nf_const (w := 0x3e50000000000000) (q := 1 / 2 ^ 26) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

private theorem wv_27 : wordVal 0x3e40000000000000 = 1 / 2 ^ 27 := by
  have := nf_const (w := 0x3e40000000000000) (q := 1 / 2 ^ 27) (by norm_num) (by decide +kernel)
  push_cast at this; exact this

/-! ## `asinh` -/

private theorem asnRest (x : Binary64) :
    (asnRestIR (asInAccCall DA D2)).evalP pool0 (E3 x) =
      if (axw x).toNat < 0x3e50000000000000 then
        ((endsSF x (F64.bits64 (-x))).1, (endsSF x (F64.bits64 (-x))).2, ())
      else if (axw x).toNat < 0x7ff0000000000000 then
        ((truncEnds (asInAccF DA D2 (uxw x))).1, (truncEnds (asInAccF DA D2 (uxw x))).2, ())
      else (x, x, ()) := by
  unfold asnRestIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval,
    slow_eval (asInAccCall_ir DA D2) (.var _ (.tail (.head _))) (E3 x) x rfl]
  rfl

/-- **`asinh_in`'s shell** around `hl`, which computes an `h`, `l` and `w` right below `top`. -/
theorem asinh_shellIn (name title : String) (m : Mode) {top : BitVec 64}
    (top0 : 0x3e53000000000000 ≤ top.toNat) (top1 : top.toNat ≤ 0x7ff0000000000000)
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])} {V : Binary64 → Binary64 × Binary64 × Binary64}
    (hV : ∀ x, hl.evalM m pool0 (E3 x) = ((V x).1, (V x).2.1, (V x).2.2, ()))
    (nk : ∀ x, Fin64 x → 0x3e53000000000000 ≤ (axw x).toNat → (axw x).toNat < top.toNat →
      NK (V x).1 (V x).2.1 (V x).2.2 (Real.arsinh (val x))) :
    AsinhSpec64In ((Fn1DI.mk name (shellIR title (inRangeIR (v# 0) w26i top) hl
      (slowIR (asInAccCall DA D2) (v# 7)) (asnRestIR (asInAccCall DA D2)))).runM m) := by
  set F : Fn1DI := Fn1DI.mk name (shellIR title (inRangeIR (v# 0) w26i top) hl
      (slowIR (asInAccCall DA D2) (v# 7)) (asnRestIR (asInAccCall DA D2))) with hF
  have inner := Mathri.Asinh.F64.IN.Inst.asinh_inNoFma.sound
  have run : ∀ x, F.runM m x =
      if (inRangeIR (v# 0) w26i top).evalP pool0 (E3 x) = true then
        endsW m (V x).1 (V x).2.1 (V x).2.2 (truncEnds (asInAccF DA D2 (uxw x)))
      else if (axw x).toNat < 0x3e50000000000000 then endsSF x (F64.bits64 (-x))
      else if (axw x).toNat < 0x7ff0000000000000 then truncEnds (asInAccF DA D2 (uxw x))
      else (x, x) := by
    intro x
    refine shell_run m _ (by rfl) ?_ ?_ name x (hV x)
      (S := truncEnds (asInAccF DA D2 (uxw x)))
      (R := if (axw x).toNat < 0x3e50000000000000 then endsSF x (F64.bits64 (-x))
        else if (axw x).toNat < 0x7ff0000000000000 then truncEnds (asInAccF DA D2 (uxw x))
        else (x, x)) (fun d ub lb => ?_) ?_
    · simp only [slowIR, truncEndsIR, Exp.noRnd, asCall_noRnd, Bool.true_and, Bool.and_true]
      rfl
    · simp only [asnRestIR, slowIR, truncEndsIR, Exp.noRnd, asCall_noRnd, Bool.true_and,
        Bool.and_true]
      rfl
    · exact slow_eval (asInAccCall_ir DA D2) _ _ x rfl
    · rw [asnRest]
      split_ifs <;> rfl
  have range : ∀ x : Binary64, (inRangeIR (v# 0) w26i top).evalP pool0 (E3 x) = true ↔
      0x3e53000000000000 ≤ (axw x).toNat ∧ (axw x).toNat < top.toNat := fun x =>
    inRange_eval _ _ _ _ rfl top0
  have low : ∀ x : Binary64, (axw x).toNat < 0x3e50000000000000 →
      F.runM m x =
        Mathri.Asinh.F64.IN.Inst.asinh_inNoFma.fn.run x := by
    intro x ht
    rw [run, ite_eq_right (by rw [range]; omega), ite_eq_left ht]
    exact (Mathri.Asinh.F64.IN.NoFma.asinh_tiny x (by rw [← axw_toNat]; exact ht)).symm
  have high : ∀ x : Binary64, 0x7ff0000000000000 ≤ (axw x).toNat →
      F.runM m x = (x, x) := by
    intro x h
    rw [run, ite_eq_right (by rw [range]; omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hfin := (fin_axw x).1 hx
    by_cases ht : (axw x).toNat < 0x3e50000000000000
    · rw [low x ht]; exact inner.1 x hx
    have h26 := le_abs hx (not_lt.1 ht)
    rw [wv_26] at h26
    have slow := enclX_trunc (Mathri.Asinh.F64.IN.Inst.asAccOK x hx h26)
    rw [run]
    split_ifs with hc
    · rw [range] at hc
      exact endsW_enclX m (nk x hx hc.1 hc.2) slow
    · exact slow
  · rw [high _ (by rw [axw_toNat]; decide)]
  · rw [high _ (by rw [axw_toNat]; decide)]
  · have : 0x7ff0000000000000 ≤ (axw x).toNat := by
      by_contra h
      have f := (fin_axw x).2 (not_le.1 h)
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans f)
    rw [high x this]; exact ⟨hx, hx⟩
  · have ht : (axw x).toNat < 0x3e50000000000000 := by
      rw [axw_toNat, sp64_zero hx h0]; norm_num
    rw [low x ht]; exact inner.2.2.2.2 x hx h0

theorem asinh_nfIn (name : String) (m : Mode) :
    AsinhSpec64In ((asnNfInFn KP (asInAccCall DA D2) name).runM m) :=
  asinh_shellIn name _ m (by decide) (by decide) (asnHL m) fun _ hx h0 h1 => asn_nk m hx rfl rfl h0 h1

/-! ## `acosh` -/

private theorem acnRest (top : BitVec 64) (x : Binary64) :
    (acnRestIR (acInAccCall DA D2) top).evalP pool0 (E3 x) =
      if uxw x = wOneW then (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0, ())
      else if (uxw x - top).toNat < (wInf - top).toNat then
        ((truncEnds (acInAccF DA D2 (uxw x))).1, (truncEnds (acInAccF DA D2 (uxw x))).2, ())
      else if uxw x = wInf then (x, x, ())
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ()) := by
  unfold acnRestIR nan2
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [slow_eval (acInAccCall_ir DA D2) (v# 1) (E3 x) x rfl]

/-- **`acosh_in`'s shell** around `hl`, which computes an `h`, `l` and `w` right below `top`. -/
theorem acosh_shellIn (name title : String) (m : Mode) {top : BitVec 64}
    (top0 : 0x3ff0000000000001 ≤ top.toNat) (top1 : top.toNat ≤ 0x7ff0000000000000)
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])} {V : Binary64 → Binary64 × Binary64 × Binary64}
    (hV : ∀ x, hl.evalM m pool0 (E3 x) = ((V x).1, (V x).2.1, (V x).2.2, ()))
    (nk : ∀ x, 0x3ff0000000000001 ≤ (uxw x).toNat → (uxw x).toNat < top.toNat →
      NK (V x).1 (V x).2.1 (V x).2.2 (Real.arcosh (val x))) :
    AcoshSpec64In ((Fn1DI.mk name (shellIR title (inRangeIR (v# 1) wOneUp top) hl
      (slowIR (acInAccCall DA D2) (v# 7)) (acnRestIR (acInAccCall DA D2) top))).runM m) := by
  set F : Fn1DI := Fn1DI.mk name (shellIR title (inRangeIR (v# 1) wOneUp top) hl
      (slowIR (acInAccCall DA D2) (v# 7)) (acnRestIR (acInAccCall DA D2) top)) with hF
  let R : Binary64 → Binary64 × Binary64 := fun x =>
    if uxw x = wOneW then (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0)
    else if (uxw x - top).toNat < (wInf - top).toNat then truncEnds (acInAccF DA D2 (uxw x))
    else if uxw x = wInf then (x, x)
    else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
      ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)
  have run : ∀ x, F.runM m x =
      if (inRangeIR (v# 1) wOneUp top).evalP pool0 (E3 x) = true then
        endsW m (V x).1 (V x).2.1 (V x).2.2 (truncEnds (acInAccF DA D2 (uxw x)))
      else R x := by
    intro x
    refine shell_run m _ (by rfl) ?_ ?_ name x (hV x)
      (S := truncEnds (acInAccF DA D2 (uxw x))) (R := R x) (fun d ub lb => ?_) ?_
    · simp only [slowIR, truncEndsIR, Exp.noRnd, acCall_noRnd, Bool.true_and, Bool.and_true]
      rfl
    · simp only [acnRestIR, nan2, slowIR, truncEndsIR, Exp.noRnd, acCall_noRnd, Bool.true_and,
        Bool.and_true]
      rfl
    · exact slow_eval (acInAccCall_ir DA D2) _ _ x rfl
    · rw [acnRest top]
      simp only [R]
      split_ifs <;> rfl
  have range : ∀ x : Binary64, (inRangeIR (v# 1) wOneUp top).evalP pool0 (E3 x) = true ↔
      0x3ff0000000000001 ≤ (uxw x).toNat ∧ (uxw x).toNat < top.toNat := fun x =>
    inRange_eval _ _ _ _ rfl top0
  have slowR : ∀ x : Binary64, (uxw x - top).toNat < (wInf - top).toNat ↔
      top.toNat ≤ (uxw x).toNat ∧ (uxw x).toNat < 0x7ff0000000000000 := by
    intro x
    rw [BitVec.toNat_sub, BitVec.toNat_sub, show wInf.toNat = 0x7ff0000000000000 from rfl]
    have := (uxw x).isLt
    omega
  have eqw : ∀ (x : Binary64) (w : BitVec 64), uxw x = w ↔ (uxw x).toNat = w.toNat :=
    fun x w => BitVec.toNat_inj.symm
  have o : wOneW.toNat = 0x3ff0000000000000 := rfl
  have i : wInf.toNat = 0x7ff0000000000000 := rfl
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hinf => ?_⟩
  · obtain ⟨e, lo, eq1, ne1⟩ := (acn_word hx).1 h1
    have hfin := (fin_axw x).1 hx
    rcases eq_or_ne (val x) 1 with h | h
    · have ew := eq1 h
      rw [run, ite_eq_right (by rw [range, ew, o]; omega)]
      simp only [R, ite_eq_left ew]
      have a0 : Real.arcosh (val x) = 0 := by rw [h]; simp [Real.arcosh]
      obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
      push_cast at vz
      rw [a0]
      exact ⟨by rw [← vz]; exact encl_self fz, fun h => absurd rfl h,
        fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0)⟩
    have lo' := ne1 h
    have h52 : 1 + 1 / 2 ^ 52 ≤ val x := by
      have := le_abs hx (n := 0x3ff0000000000001) (by omega)
      rwa [wv_wOneUp, abs_of_nonneg (le_trans zero_le_one h1)] at this
    have slow := enclX_trunc (Mathri.Asinh.F64.IN.Inst.acAccOK x hx h52)
    rw [run]
    split_ifs with hc
    · rw [range] at hc
      exact endsW_enclX m (nk x hc.1 hc.2) slow
    · rw [range] at hc
      simp only [R]
      rw [ite_eq_right (by rw [eqw, o]; omega), ite_eq_left (by rw [slowR]; omega)]
      exact slow
  · have ew : uxw (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = wOneW := by decide +kernel
    rw [run, ite_eq_right (by rw [range, ew, o]; omega)]
    simp only [R, ite_eq_left ew]
  · have ew : uxw inf64 = wInf := by decide +kernel
    rw [run, ite_eq_right (by rw [range, ew, i]; omega)]
    simp only [R]
    rw [ite_eq_right (by rw [ew]; decide), ite_eq_right (by rw [slowR, ew, i]; omega),
      ite_eq_left ew]
  · have key : (uxw x).toNat ≠ 0x3ff0000000000000 ∧ (uxw x).toNat ≠ 0x7ff0000000000000 ∧
        ((uxw x).toNat < 0x3ff0000000000000 ∨ 0x7ff0000000000000 < (uxw x).toNat) := by
      have ni : (uxw x).toNat ≠ 0x7ff0000000000000 := fun h => hinf (by
        rw [uxw_toNat] at h
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
        rfl)
      by_cases f : Fin64 x
      · have h1 : val x < 1 := not_le.1 fun h => hx ⟨f, h⟩
        obtain ⟨ne, h⟩ := (acn_word f).2 h1
        have ne' : (uxw x).toNat ≠ 0x3ff0000000000000 := fun h => ne ((eqw x wOneW).2 (h.trans o.symm))
        exact ⟨ne', ni, by omega⟩
      · rw [fin_axw, not_lt, axw_toNat] at f
        rw [uxw_toNat] at ni ⊢
        omega
    obtain ⟨k1, k2, k3⟩ := key
    rw [run, ite_eq_right (by rw [range]; omega)]
    simp only [R]
    rw [ite_eq_right (by rw [eqw, o]; exact k1), ite_eq_right (by rw [slowR]; omega),
      ite_eq_right (by rw [eqw, i]; exact k2)]
    exact ⟨by decide, by decide⟩

theorem acosh_nfIn (name : String) (m : Mode) :
    AcoshSpec64In ((acnNfInFn KP (acInAccCall DA D2) name).runM m) :=
  acosh_shellIn name _ m (by decide) (by decide) (acnHL m) fun _ h0 h1 => (acn_nk m rfl h0 h1).2.2

/-! ## `atanh` -/

private theorem atnRest (x : Binary64) :
    (atnRestIR (atInAccCall DA D2)).evalP pool0 (E3 x) =
      if (axw x).toNat < 0x3e40000000000000 then
        ((endsSF x (F64.bits64 x)).1, (endsSF x (F64.bits64 x)).2, ())
      else if axw x = wOneW then
        (ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat,
          ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat, ())
      else if (axw x).toNat < 0x3e48000000000000 then
        ((truncEnds (atInAccF DA D2 (uxw x))).1, (truncEnds (atInAccF DA D2 (uxw x))).2, ())
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ()) := by
  unfold atnRestIR nan2
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval,
    slow_eval (atInAccCall_ir DA D2) (.var _ (.tail (.head _))) (E3 x) x rfl]
  rfl

/-- **`atanh_in`'s shell** around `hl`, which computes an `h`, `l` and `w`. -/
theorem atanh_shellIn (name title : String) (m : Mode)
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])} {V : Binary64 → Binary64 × Binary64 × Binary64}
    (hV : ∀ x, hl.evalM m pool0 (E3 x) = ((V x).1, (V x).2.1, (V x).2.2, ()))
    (nk : ∀ x, Fin64 x → 0x3e48000000000000 ≤ (axw x).toNat → (axw x).toNat < 0x3ff0000000000000 →
      NK (V x).1 (V x).2.1 (V x).2.2 (Real.artanh (val x))) :
    AtanhSpec64In ((Fn1DI.mk name (shellIR title (inRangeIR (v# 0) w27i wOneW) hl
      (slowIR (atInAccCall DA D2) (v# 7)) (atnRestIR (atInAccCall DA D2)))).runM m) := by
  set F : Fn1DI := Fn1DI.mk name (shellIR title (inRangeIR (v# 0) w27i wOneW) hl
      (slowIR (atInAccCall DA D2) (v# 7)) (atnRestIR (atInAccCall DA D2))) with hF
  have inner := Mathri.Asinh.F64.IN.Inst.atanh_inNoFma.sound
  let R : Binary64 → Binary64 × Binary64 := fun x =>
    if (axw x).toNat < 0x3e40000000000000 then endsSF x (F64.bits64 x)
    else if axw x = wOneW then
      (ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat,
        ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat)
    else if (axw x).toNat < 0x3e48000000000000 then truncEnds (atInAccF DA D2 (uxw x))
    else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
      ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)
  have run : ∀ x, F.runM m x =
      if (inRangeIR (v# 0) w27i wOneW).evalP pool0 (E3 x) = true then
        endsW m (V x).1 (V x).2.1 (V x).2.2 (truncEnds (atInAccF DA D2 (uxw x)))
      else R x := by
    intro x
    refine shell_run m _ (by rfl) ?_ ?_ name x (hV x)
      (S := truncEnds (atInAccF DA D2 (uxw x))) (R := R x) (fun d ub lb => ?_) ?_
    · simp only [slowIR, truncEndsIR, Exp.noRnd, atCall_noRnd, Bool.true_and, Bool.and_true]
      rfl
    · simp only [atnRestIR, nan2, slowIR, truncEndsIR, Exp.noRnd, atCall_noRnd, Bool.true_and,
        Bool.and_true]
      rfl
    · exact slow_eval (atInAccCall_ir DA D2) _ _ x rfl
    · rw [atnRest]
      simp only [R]
      split_ifs <;> rfl
  have range : ∀ x : Binary64, (inRangeIR (v# 0) w27i wOneW).evalP pool0 (E3 x) = true ↔
      0x3e48000000000000 ≤ (axw x).toNat ∧ (axw x).toNat < 0x3ff0000000000000 := fun x =>
    inRange_eval _ _ _ _ rfl (by decide)
  have eqw : ∀ (x : Binary64) (w : BitVec 64), axw x = w ↔ (axw x).toNat = w.toNat :=
    fun x w => BitVec.toNat_inj.symm
  have o : wOneW.toNat = 0x3ff0000000000000 := rfl
  have low : ∀ x : Binary64, (axw x).toNat < 0x3e40000000000000 →
      F.runM m x =
        Mathri.Asinh.F64.IN.Inst.atanh_inNoFma.fn.run x := by
    intro x ht
    rw [run, ite_eq_right (by rw [range]; omega)]
    simp only [R, ite_eq_left ht]
    exact (Mathri.Asinh.F64.IN.NoFma.atanh_tiny x (by rw [← axw_toNat]; exact ht)).symm
  have one : ∀ x : Binary64, axw x = wOneW →
      F.runM m x =
        (ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat,
          ExecFloat.Binary.ofNatBits (wInf ^^^ (uxw x &&& 0x8000000000000000#64)).toNat) := by
    intro x h
    have h' : (axw x).toNat = 0x3ff0000000000000 := by rw [h, o]
    rw [run, ite_eq_right (by rw [range]; omega)]
    simp only [R]
    rw [ite_eq_right (by omega), ite_eq_left h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases ht : (axw x).toNat < 0x3e40000000000000
    · rw [low x ht]; exact inner.1 x hx h1
    have h27 := le_abs hx (not_lt.1 ht)
    rw [wv_27] at h27
    have slow := enclX_trunc (Mathri.Asinh.F64.IN.Inst.atAccOK x hx h27 h1)
    have lt1 : (axw x).toNat < 0x3ff0000000000000 := by
      by_contra h
      have := le_abs hx (not_lt.1 h)
      rw [wv_one] at this
      linarith only [this, h1]
    rw [run]
    split_ifs with hc
    · rw [range] at hc
      exact endsW_enclX m (nk x hx hc.1 hc.2) slow
    · rw [range] at hc
      simp only [R]
      rw [ite_eq_right ht, ite_eq_right (by rw [eqw, o]; omega), ite_eq_left (by omega)]
      exact slow
  · rw [one _ (by decide +kernel)]
    decide +kernel
  · rw [one _ (by decide +kernel)]
    decide +kernel
  · have key : 0x3ff0000000000000 < (axw x).toNat := by
      by_cases f : Fin64 x
      · have h1 : 1 < |val x| := not_le.1 fun h => hx ⟨f, h⟩
        by_contra h
        have := wordVal_le (not_lt.1 h)
        rw [wv_one, ← abs_axw f] at this
        linarith only [this, h1]
      · rw [fin_axw, not_lt] at f
        omega
    rw [run, ite_eq_right (by rw [range]; omega)]
    simp only [R]
    rw [ite_eq_right (by omega), ite_eq_right (by rw [eqw, o]; omega), ite_eq_right (by omega)]
    exact ⟨by decide, by decide⟩
  · have ht : (axw x).toNat < 0x3e40000000000000 := by
      rw [axw_toNat, sp64_zero hx h0]; norm_num
    rw [low x ht]; exact inner.2.2.2.2 x hx h0

theorem atanh_nfIn (name : String) (m : Mode) :
    AtanhSpec64In ((atnNfInFn KP (atInAccCall DA D2) name).runM m) :=
  atanh_shellIn name _ m (atnHL m) fun _ hx h0 h1 => (atn_nk m hx rfl rfl h0 h1).2

end Mathri.Asinh.NF
