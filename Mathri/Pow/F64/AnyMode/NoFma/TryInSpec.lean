/-
The fast paths of `Mathri.Pow.F64.AnyMode.NoFma.TryIn` keep the promises of the interval versions: what
they return when the lower end is not NaN, and the `Mathri.TryInF` entries.
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.TryIn
public import Mathri.Promise.TryInF
public import Mathri.Pow.Promise
import Mathri.Pow.F64.AnyMode.NoFma.Spec
import Mathri.Pow.F64.AnyMode.NoFma.Inst
import Mathri.Pow.F64.Far

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Pow.F64.AnyMode FloatLib.Floats
open Mathri.Pow.F64.Fs (tinyG powG' tinyIn)
open Mathri.Expm1 (nanPIR)

private abbrev P : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-! ## The endings -/

/-- `nanPIR` gives a NaN. -/
private theorem nanP (m : Mode) {Γ : List Ty} (ρ : Env Γ) :
    ExecFloat.Binary.isNaN ((nanPIR : Exp Γ (.tup [.f64, .f64])).evalM m P ρ).1 = false → False := by
  have e : ExecFloat.Binary.isNaN ((nanPIR : Exp Γ (.tup [.f64, .f64])).evalM m P ρ).1 = true := by
    change ExecFloat.Binary.isNaN Mathri.Expm1.nanB = true
    decide +kernel
  rw [e]; exact fun h => Bool.noConfusion h

/-- **The tail** of `pow`, from what the kernel gives. -/
private theorem tailP_evalM (m : Mode) (l h tl th : Binary64)
    (ρ : Env [.f64, .f64, .f64]) :
    powInTailIR.evalM m P
      (.cons (t := .f64) l (.cons (t := .f64) h (.cons (t := .f64) tl (.cons (t := .f64) th ρ)))) =
      if SureW th then
        ((bigV false (decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))).1,
          (bigV false (decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))).2, ())
      else ((inEndV m h l tl).1, (inEndV m h l tl).2, ()) := by
  simp only [powInTailIR, Exp.evalM]
  rw [inEndIR_evalM]
  simp only [Env.pushT, List.reverseAux, Env.get, sureIR_evalM, Exp.evalM, decide_eq_true_eq]
  split_ifs with s
  · refine bigPIR_evalM (neg := false) (up := _) m P _ _ _ ?_ ?_
    · exact iff_of_true rfl rfl
    · have w : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)).toNat = ExecFloat.Binary.toNatBits th := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
      change BitVec.ult (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)) wSgn = _
      rw [BitVec.ult_eq_decide, w, show wSgn.toNat = 2 ^ 63 from rfl]
  · rfl

/-- **The kernel** of `pow`, under its guard. -/
private theorem kernP_evalM (m : Mode) (x y : Binary64) :
    powInKernIR.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) =
      if kRange (kTh m y (rM m false Tl x) (s0M m Tl x)) (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
      then ((inEndV m (kH Ex m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
          (kL Ex m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
          (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))).1,
        (inEndV m (kH Ex m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
          (kL Ex m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
          (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))).2, ())
      else if SureW (kTh m y (rM m false Tl x) (s0M m Tl x)) then
        ((bigV false (decide (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63))).1,
          (bigV false (decide (ExecFloat.Binary.toNatBits (kTh m y (rM m false Tl x) (s0M m Tl x)) < 2 ^ 63))).2,
          ())
      else ((inEndV m nanD (d64 0) (d64 0)).1, (inEndV m nanD (d64 0) (d64 0)).2, ()) := by
  have s0 : ¬ SureW (d64 0) := by unfold SureW; decide +kernel
  have R := redKIRt_evalM false Tl Ex m P (Γ := [.f64, .f64]) (v# 1) finT outT
    (fun h l tl => (d64 0, tl, h, l, ())) (fun th _ => (th, d64 0, nanD, d64 0, ()))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x (.cons (t := .f64) y (.cons (t := .f64) x .nil))
  have Y : (v# 1 : Exp [.f64, .f64, .f64] .f64).evalM m P (.cons (t := .f64) x (.cons (t := .f64) y (.cons (t := .f64) x .nil))) = y := rfl
  rw [Y] at R
  change (Exp.unpack (ts := [.f64, .f64, .f64, .f64]) _ _ _).evalM m P
    (Env.cons (t := .f64) x (.cons (t := .f64) y (.cons (t := .f64) x .nil))) = _
  simp only [Exp.evalM]
  rw [R]
  by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x))
      (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
  · rw [ite_eq_left hr, ite_eq_left hr]
    refine (tailP_evalM m _ _ _ (d64 0) _).trans ?_
    rw [ite_eq_right s0]
  · rw [ite_eq_right hr, ite_eq_right hr]
    exact tailP_evalM m _ _ _ _ _

/-! ## `pow` and `powr` -/

/-- What a decided run of the programs of `pow` and `powr` gives. -/
structure PowDec (any : Bool) (x y lo hi : Binary64) : Prop where
  fx : Fin64 x
  x0 : val x ≠ 0
  fy : Fin64 y
  y0 : val y ≠ 0
  pos : any = false → 0 < val x
  int : val x < 0 → IsInt (val y)
  ne1 : ExecFloat.Binary.toNatBits x ≠ 0x3ff0000000000000
  encl : EnclX lo hi (powR (val x) (val y))

private theorem guardI_runM (name : String) (c : IR.Note) (k o : Exp [.f64, .f64] (.tup [.f64, .f64])) (m : Mode)
    (x y : Binary64) :
    (⟨name, .note c (.ite powG' k o)⟩ : Fn2DI).runM m x y =
      if powDom x y = true then
        ((k.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))).1,
          (k.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))).2.1)
      else ((o.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))).1,
        (o.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))).2.1) := by
  have e : powG'.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = powDom x y := rfl
  change (let r := if powG'.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true then
      k.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))
    else o.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)); (r.1, r.2.1)) = _
  rw [e]
  split_ifs <;> rfl

theorem powIn_dec (any : Bool) (name : String) (m : Mode) (x y : Binary64)
    (h : ExecFloat.Binary.isNaN ((⟨name, powInIR any⟩ : Fn2DI).runM m x y).1 = false) :
    PowDec any x y ((⟨name, powInIR any⟩ : Fn2DI).runM m x y).1
      ((⟨name, powInIR any⟩ : Fn2DI).runM m x y).2 := by
  unfold powInIR at h ⊢
  rw [guardI_runM] at h ⊢
  by_cases hd : powDom x y = true
  · rw [ite_eq_left hd] at h ⊢
    obtain ⟨fx, x0, b, fy, y0⟩ := Mathri.Pow.F64.Fs.powG'_dom (show powG'.evalP Mathri.Pow.F64.Fs.P0
      (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true from hd)
    have mk : ∀ lo hi : Binary64, EnclX lo hi (powR (val x) (val y)) → PowDec any x y lo hi := fun lo hi c =>
      ⟨fx, x0.ne', fy, y0, fun _ => x0, fun c => absurd c (not_lt.2 x0.le), b, c⟩
    rw [kernP_evalM] at h ⊢
    by_cases hr : kRange (kTh m y (rM m false Tl x) (s0M m Tl x))
        (kTl m false y (rM m false Tl x) (s0M m Tl x) (llM Tl x))
    · rw [ite_eq_left hr] at h ⊢
      obtain ⟨X, e, K⟩ := pow_ker false m hd hr
      exact mk _ _ (inEnd_encl m (K.toSg e) h)
    rw [ite_eq_right hr] at h ⊢
    by_cases hs : SureW (kTh m y (rM m false Tl x) (s0M m Tl x))
    swap
    · rw [ite_eq_right hs] at h
      exact absurd (h.symm.trans (inEnd_nan m)) (by simp)
    rw [ite_eq_left hs]
    obtain ⟨X, eX, u, l⟩ := sure_dom m hd hs
    refine mk _ _ ?_
    rw [eX]
    exact big_encl false (fun h => u (of_decide_eq_true h)) (fun h => l (of_decide_eq_false h))
  rw [ite_eq_right hd] at h ⊢
  have o : (powInOutIR any).evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) =
      if tinyG.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true then tinyIn.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))
      else if (hugeG any).evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true then
        (bigPIR (.word 0#64) upHugeIR).evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil))
      else (nanPIR : Exp [.f64, .f64] _).evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) := rfl
  rw [o] at h ⊢
  by_cases ht : tinyG.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true
  · rw [ite_eq_left ht]
    have htP : tinyG.evalP Mathri.Pow.F64.Fs.P0 (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true := ht
    obtain ⟨fx, x0, b, fy, y0, -, -⟩ := Mathri.Pow.F64.Fs.tinyG_dom htP
    exact ⟨fx, x0.ne', fy, y0, fun _ => x0, fun c => absurd c (not_lt.2 x0.le), b,
      Mathri.Pow.F64.Fs.tiny_in htP⟩
  rw [ite_eq_right ht] at h ⊢
  by_cases hg : (hugeG any).evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true
  swap
  · rw [ite_eq_right hg] at h
    exact (nanP m _ h).elim
  rw [ite_eq_left hg]
  have hgP : (hugeG any).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (t := .f64) y (.cons (t := .f64) x .nil)) = true := by
    cases any <;> exact hg
  obtain ⟨fx, x0, fy, ⟨k, hk⟩, y0, mx, pos, X, Pe, hi, lo⟩ := huge_facts hgP
  have U : upHugeIR.evalM m P (.cons (t := .f64) y (.cons (t := .f64) x .nil)) =
      decide (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63) := by
    have wx : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wMag).toNat = mag x := by
      rw [wMag, word64_abs_toNat]
    have wy : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat = ExecFloat.Binary.toNatBits y := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    have e : ∀ (a b : Prop) [Decidable a] [Decidable b],
        ((if a then 1#64 else 0#64) = (if b then 1#64 else 0#64)) ↔ (a ↔ b) := by
      intro a b _ _
      by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
    simp only [upHugeIR, Exp.evalM, Env.get]
    rw [decide_eq_decide, e, decide_eq_true_eq, decide_eq_true_eq, wx, wy]
    rfl
  have B := bigPIR_evalM m P (.word 0#64) upHugeIR (.cons (t := .f64) y (.cons (t := .f64) x .nil)) false
    (decide (0x3ff0000000000000 < mag x ↔ ExecFloat.Binary.toNatBits y < 2 ^ 63)) (iff_of_true rfl rfl) U
  rw [B]
  refine ⟨fx, x0, fy, y0, pos, fun _ => ⟨k + k, hk⟩, fun c => mx ?_, ?_⟩
  · unfold mag
    rw [c]
    norm_num
  rw [Pe]
  exact big_encl false (fun h => le_trans (by norm_num) (hi (of_decide_eq_true h)))
    (fun h => (lo (of_decide_eq_false h)).trans (by norm_num))

def powTryIn : Mathri.TryInF where
  F := powIn
  onRun := PowSpec64In
  promise_iff f := by
    change PowSpec64In f.run f.fails ↔ PowSpec64In (f.runM .nearest) f.fails
    rw [Fn2DI.runM_nearest]
  fn := powInFn
  anyMode m f fl hf := by
    obtain ⟨e, b1, b2, nf⟩ := hf
    have d := fun x y => powIn_dec true "mathri_pow_in" m x y
    change PowSpec64In (fun x y => if ExecFloat.Binary.isNaN (powInFn.runM m x y).1 then f x y
        else powInFn.runM m x y)
      (fun x y => if ExecFloat.Binary.isNaN (powInFn.runM m x y).1 then fl x y else false)
    refine ⟨fun x y hd nofail => ?_, ?_, ?_, fun x y h => ?_⟩
    · cases c : ExecFloat.Binary.isNaN (powInFn.runM m x y).1
      · simp only [c, Bool.false_eq_true, ite_false]; exact (d x y c).encl
      · simp only [c, ite_true] at nofail ⊢; exact e x y hd nofail
    · refine PowEnds.patchExact b1 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64 fun x y => ?_
      cases c : ExecFloat.Binary.isNaN (powInFn.runM m x y).1
      · have D := d x y c
        exact .inr ⟨D.fx, D.x0, D.fy, D.int, fun h => h.elim (fun h => absurd h D.y0) (fun h => absurd h D.ne1)⟩
      · exact .inl (by simp only [c, ite_true])
    · refine PowEnds.patchExact b2 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64 fun x y => ?_
      cases c : ExecFloat.Binary.isNaN (powInFn.runM m x y).1
      · have D := d x y c
        exact .inr ⟨D.fx, D.x0, D.fy, D.int, fun h => h.elim (fun h => absurd h D.y0) (fun h => absurd h D.ne1)⟩
      · exact .inl (by simp only [c, ite_true])
    · change (if ExecFloat.Binary.isNaN (powInFn.runM m x y).1 then fl x y else false) = false
      split_ifs
      · exact nf x y h
      · rfl
  theorem_ := "Mathri.Pow.F64.AnyMode.NoFma.powTryIn"

def powrTryIn : Mathri.TryInF where
  F := powrIn
  onRun := PowrSpec64In
  promise_iff f := by
    change PowrSpec64In f.run f.fails ↔ PowrSpec64In (f.runM .nearest) f.fails
    rw [Fn2DI.runM_nearest]
  fn := powrInFn
  anyMode m f fl hf := by
    obtain ⟨e, b1, b2, nf⟩ := hf
    have d := fun x y => powIn_dec false "mathri_powr_in" m x y
    change PowrSpec64In (fun x y => if ExecFloat.Binary.isNaN (powrInFn.runM m x y).1 then f x y
        else powrInFn.runM m x y)
      (fun x y => if ExecFloat.Binary.isNaN (powrInFn.runM m x y).1 then fl x y else false)
    refine ⟨fun x y hd nofail => ?_, ?_, ?_, fun x y h => ?_⟩
    · cases c : ExecFloat.Binary.isNaN (powrInFn.runM m x y).1
      · simp only [c, Bool.false_eq_true, ite_false]; exact (d x y c).encl
      · simp only [c, ite_true] at nofail ⊢; exact e x y hd nofail
    · refine PowrEnds.patchExact b1 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64 fun x y => ?_
      cases c : ExecFloat.Binary.isNaN (powrInFn.runM m x y).1
      · have D := d x y c
        exact .inr ⟨D.fx, D.pos rfl, D.fy,
          fun h => h.elim (fun h => absurd h D.y0) (fun h => absurd h D.ne1)⟩
      · exact .inl (by simp only [c, ite_true])
    · refine PowrEnds.patchExact b2 Mathri.Pow.F64.Fs.nan_fin64 Mathri.Pow.F64.Fs.one_bits64 fun x y => ?_
      cases c : ExecFloat.Binary.isNaN (powrInFn.runM m x y).1
      · have D := d x y c
        exact .inr ⟨D.fx, D.pos rfl, D.fy,
          fun h => h.elim (fun h => absurd h D.y0) (fun h => absurd h D.ne1)⟩
      · exact .inl (by simp only [c, ite_true])
    · change (if ExecFloat.Binary.isNaN (powrInFn.runM m x y).1 then fl x y else false) = false
      split_ifs
      · exact nf x y h
      · rfl
  theorem_ := "Mathri.Pow.F64.AnyMode.NoFma.powrTryIn"

/-! ## `pown` -/

/-- **The tail** of `pown`. -/
private theorem tailN_evalM (m : Mode) (l h tl th ax : Binary64) (n : BitVec 64)
    (x : Binary64) :
    pownInTailIR.evalM m P (.cons l (.cons h (.cons tl (.cons th (.cons ax (.cons (t := .u64) n
        (.cons (t := .f64) x .nil))))))) =
      if SureW th then
        ((bigV (negN x n) (decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))).1,
          (bigV (negN x n) (decide (ExecFloat.Binary.toNatBits th < 2 ^ 63))).2, ())
      else if w54.toNat < (n + w53).toNat then
        ((Mathri.Expm1.nanB), Mathri.Expm1.nanB, ())
      else ((inEndV m (flipB (negN x n) h) (flipB (negN x n) l) tl).1,
        (inEndV m (flipB (negN x n) h) (flipB (negN x n) l) tl).2, ()) := by
  have F : ∀ {Γ : List Ty} (w sw : Exp Γ .u64) (ρ : Env Γ),
      (flipIR w sw).evalM m P ρ =
        ExecFloat.Binary.ofNatBits (w.evalM m P ρ ^^^ (sw.evalM m P ρ &&& wSgn)).toNat :=
    fun _ _ _ => rfl
  have B : ∀ {Γ : List Ty} (e : Exp Γ .f64) (ρ : Env Γ),
      (Exp.bits64 e).evalM m P ρ = word64 (e.evalM m P ρ) := fun _ _ => rfl
  have S : (word64 x &&& (n <<< 63)) = 0#64 ↔ negN x n = false := by
    rw [sw_eq]
    cases negN x n
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by decide) (by decide)
  have FL : ∀ w : Binary64, (ExecFloat.Binary.ofNatBits (word64 w ^^^ ((word64 x &&& (n <<< 63)) &&& wSgn)).toNat
      : Binary64) = flipB (negN x n) w := fun w => flip_word x n w
  simp only [pownInTailIR, Exp.evalM, Env.get]
  simp only [F, Exp.evalM, Env.get]
  simp only [FL]
  rw [inEndIR_evalM]
  simp only [Env.pushT, List.reverseAux, Exp.evalM, Env.get, sureIR_evalM, decide_eq_true_eq]
  by_cases s : SureW th
  · rw [ite_eq_left s, ite_eq_left s]
    refine bigPIR_evalM (neg := negN x n) (up := _) m P _ _ _ S ?_
    have w : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)).toNat = ExecFloat.Binary.toNatBits th := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    change BitVec.ult (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th)) wSgn = _
    rw [BitVec.ult_eq_decide, w, show wSgn.toNat = 2 ^ 63 from rfl]
  rw [ite_eq_right s, ite_eq_right s]
  have c : BitVec.ult w54 (n + w53) = decide (w54.toNat < (n + w53).toNat) := BitVec.ult_eq_decide ..
  split_ifs <;> rfl

/-- **The kernel** of `pown`. -/
private theorem kernN_evalM (m : Mode) (x : Binary64) (n : BitVec 64) :
    pownInKernIR.evalM m P (.cons n (.cons x .nil)) =
      if kRange (thN m x n) (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
          (llM Tl (axV x))) then
        if SureW (d64 0) then
          ((bigV (negN x n) (decide (ExecFloat.Binary.toNatBits (d64 0) < 2 ^ 63))).1,
            (bigV (negN x n) (decide (ExecFloat.Binary.toNatBits (d64 0) < 2 ^ 63))).2, ())
        else if w54.toNat < (n + w53).toNat then (Mathri.Expm1.nanB, Mathri.Expm1.nanB, ())
        else
          let H := flipB (negN x n) (kH Ex m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
            (llM Tl (axV x)))
          let L := flipB (negN x n) (kL Ex m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
            (llM Tl (axV x)))
          let T := kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x)) (llM Tl (axV x))
          ((inEndV m H L T).1, (inEndV m H L T).2, ())
      else if SureW (thN m x n) then
        ((bigV (negN x n) (decide (ExecFloat.Binary.toNatBits (thN m x n) < 2 ^ 63))).1,
          (bigV (negN x n) (decide (ExecFloat.Binary.toNatBits (thN m x n) < 2 ^ 63))).2, ())
      else if w54.toNat < (n + w53).toNat then (Mathri.Expm1.nanB, Mathri.Expm1.nanB, ())
      else ((inEndV m (flipB (negN x n) nanD) (flipB (negN x n) (d64 0)) (d64 0)).1,
        (inEndV m (flipB (negN x n) nanD) (flipB (negN x n) (d64 0)) (d64 0)).2, ()) := by
  set y := cvt64M m n with hy
  set r := rM m false Tl (axV x) with hr'
  set s0 := s0M m Tl (axV x) with hs0
  set ll := llM Tl (axV x) with hll
  have R : (redKIRt false Tl Ex (.cvt64 (v# 1)) finT outT).evalM m P
      (Env.cons (Γ := [.u64, .f64]) (t := .f64) (axV x) (.cons (t := .u64) n (.cons (t := .f64) x .nil))) =
      if kRange (thN m x n) (kTl m false y r s0 ll) then
        (d64 0, kTl m false y r s0 ll, kH Ex m false y r s0 ll, kL Ex m false y r s0 ll, ())
      else (thN m x n, d64 0, nanD, d64 0, ()) := by
    have R0 := redKIRt_evalM false Tl Ex m P (Γ := [.u64, .f64]) (.cvt64 (v# 1)) finT outT
      (fun h l tl => (d64 0, tl, h, l, ())) (fun th _ => (th, d64 0, nanD, d64 0, ()))
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (axV x) (.cons n (.cons x .nil))
    have Y : (Exp.cvt64 (v# 1)).evalM m P
        (Env.cons (Γ := [.u64, .f64]) (t := .f64) (axV x) (.cons (t := .u64) n (.cons (t := .f64) x .nil))) = y :=
      rfl
    rw [Y] at R0
    exact R0
  have ax : axIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil)) = axV x := rfl
  change (Exp.unpack (ts := [.f64, .f64, .f64, .f64]) _ _ _).evalM m P
    (Env.cons (t := .f64) (axIR.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil)))
      (.cons (t := .u64) n (.cons (t := .f64) x .nil))) = _
  rw [ax]
  simp only [Exp.evalM]
  rw [R]
  by_cases hr : kRange (thN m x n) (kTl m false y r s0 ll)
  · rw [ite_eq_left hr, ite_eq_left hr]
    exact tailN_evalM m _ _ _ (d64 0) (axV x) n x
  rw [ite_eq_right hr, ite_eq_right hr]
  exact tailN_evalM m (d64 0) nanD (d64 0) (thN m x n) (axV x) n x

/-- `|x|` normal, `x` finite and not zero. -/
private theorem norm_fin {x : Binary64}
    (h : ((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat) :
    Fin64 x ∧ val x ≠ 0 := by
  have w : (word64 x &&& wMag).toNat = mag x := by rw [word64, wMag, word64_abs_toNat]
  have m : 0 < mag x ∧ mag x < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, w] at h
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
    unfold mag at h ⊢
    simp only [BitVec.toNat_ofNat] at h
    omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by simp only [mag] at m; omega)
  exact ⟨fx, (val_word_sign x fx).2.2.1 (by simp only [mag] at m; omega)⟩

/-- What a decided run of the program of `pown` gives. -/
structure PownDec (x : Binary64) (n : BitVec 64) (lo hi : Binary64) : Prop where
  fx : Fin64 x
  x0 : val x ≠ 0
  zero : n = 0#64 → lo = d64 0x3ff0000000000000 ∧ hi = d64 0x3ff0000000000000
  encl : EnclX lo hi (val x ^ n.toInt)

/-- The kernel, under its guard. -/
private theorem kernN_dec (m : Mode) (x : Binary64) (n : BitVec 64)
    (G : GdOK x n)
    (h : ExecFloat.Binary.isNaN (pownInKernIR.evalM m P (.cons n (.cons x .nil))).1 = false) :
    PownDec x n (pownInKernIR.evalM m P (.cons n (.cons x .nil))).1
      (pownInKernIR.evalM m P (.cons n (.cons x .nil))).2.1 := by
  obtain ⟨fx, x0⟩ := norm_fin G.norm
  have s0 : ¬ SureW (d64 0) := by unfold SureW; decide +kernel
  have nn : ExecFloat.Binary.isNaN Mathri.Expm1.nanB = true := by decide +kernel
  have mk : ∀ lo hi : Binary64, EnclX lo hi (val x ^ n.toInt) → PownDec x n lo hi := fun lo hi c =>
    ⟨fx, x0, fun h => absurd h G.n0, c⟩
  rw [kernN_evalM] at h ⊢
  by_cases hr : kRange (thN m x n) (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
    (llM Tl (axV x)))
  · rw [ite_eq_left hr, ite_eq_right s0] at h ⊢
    by_cases b : w54.toNat < (n + w53).toNat
    · rw [ite_eq_left b] at h; exact absurd (h.symm.trans nn) (by simp)
    rw [ite_eq_right b] at h ⊢
    exact mk _ _ (inEnd_encl m (kern_ok m G b hr) h)
  rw [ite_eq_right hr] at h ⊢
  by_cases hs : SureW (thN m x n)
  swap
  · rw [ite_eq_right hs] at h
    split_ifs at h
    · exact absurd (h.symm.trans nn) (by simp)
    · have e : ExecFloat.Binary.isNaN (inEndV m (flipB (negN x n) nanD) (flipB (negN x n) (d64 0)) (d64 0)).1
          = true := by
        cases negN x n <;> cases m <;> decide +kernel
      exact absurd (h.symm.trans e) (by simp)
  rw [ite_eq_left hs]
  obtain ⟨X, u, l, e⟩ := sure_ok m G hs
  refine mk _ _ ?_
  rw [e]
  exact big_encl (negN x n) u (fun c => l (by simpa using c))

private theorem sel_runM (name : String) (c : IR.Note) (e : Exp [.u64, .f64] (.tup [.f64, .f64])) (m : Mode)
    (x : Binary64) (n : BitVec 64) :
    let k := e.evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil))
    let nrm := ((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat
    (⟨name, .note c (pownSelIR e)⟩ : Fn2NDI).runM m x n =
      (if nrm then (if n = 0#64 then d64 0x3ff0000000000000 else if n = 1#64 then x else k.1) else k.1,
        if nrm then (if n = 0#64 then d64 0x3ff0000000000000 else if n = 1#64 then x else k.2.1)
        else k.2.1) := by
  intro k nrm
  have t : BitVec.ult ((word64 x &&& wMag) - 0x0010000000000000#64) 0x7fe0000000000000#64 = decide nrm :=
    BitVec.ult_eq_decide ..
  change ((if BitVec.ult ((word64 x &&& wMag) - 0x0010000000000000#64) 0x7fe0000000000000#64 = true then
        (if decide (n = 0#64) = true then d64 0x3ff0000000000000
          else if decide (n = 1#64) = true then x else k.1) else k.1),
      (if BitVec.ult ((word64 x &&& wMag) - 0x0010000000000000#64) 0x7fe0000000000000#64 = true then
        (if decide (n = 0#64) = true then d64 0x3ff0000000000000
          else if decide (n = 1#64) = true then x else k.2.1) else k.2.1)) = _
  simp only [t, decide_eq_true_eq]

theorem pownIn_dec (name : String) (m : Mode) (x : Binary64) (n : BitVec 64)
    (h : ExecFloat.Binary.isNaN ((⟨name, pownInIR⟩ : Fn2NDI).runM m x n).1 = false) :
    PownDec x n ((⟨name, pownInIR⟩ : Fn2NDI).runM m x n).1 ((⟨name, pownInIR⟩ : Fn2NDI).runM m x n).2 := by
  set k := (Exp.ite pownGd pownInKernIR nanPIR).evalM m P (.cons (t := .u64) n (.cons (t := .f64) x .nil)) with hk
  set nrm : Prop := ((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat
    with hnrm
  set one : Binary64 := d64 0x3ff0000000000000 with hone
  have g : (⟨name, pownInIR⟩ : Fn2NDI).runM m x n =
      (if nrm then (if n = 0#64 then one else if n = 1#64 then x else k.1) else k.1,
        if nrm then (if n = 0#64 then one else if n = 1#64 then x else k.2.1) else k.2.1) := by
    unfold pownInIR
    rw [sel_runM]
  rw [g] at h ⊢
  have kern : ¬ (nrm ∧ (n = 0#64 ∨ n = 1#64)) → ExecFloat.Binary.isNaN k.1 = false → PownDec x n k.1 k.2.1 := by
    intro _ hk1
    have e : k = if pownGd.evalM m P (.cons n (.cons x .nil)) = true then
        pownInKernIR.evalM m P (.cons n (.cons x .nil))
      else (nanPIR : Exp [.u64, .f64] _).evalM m P (.cons n (.cons x .nil)) := by
      rw [hk]; rfl
    by_cases hd : pownGd.evalM m P (.cons n (.cons x .nil)) = true
    · rw [e, ite_eq_left hd] at hk1 ⊢
      exact kernN_dec m x n (gd_spec hd) hk1
    · rw [e, ite_eq_right hd] at hk1
      exact (nanP m _ hk1).elim
  by_cases c : nrm ∧ (n = 0#64 ∨ n = 1#64)
  · obtain ⟨cn, c0 | c1⟩ := c
    · obtain ⟨fx, x0⟩ := norm_fin cn
      simp only [cn, c0, ite_true]
      obtain ⟨f1, v1⟩ : Fin64 one ∧ val one = 1 := by
        have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
        exact ⟨this.1, by rw [hone]; unfold d64; rw [this.2]; norm_num⟩
      refine ⟨fx, x0, fun _ => ⟨rfl, rfl⟩, ?_⟩
      rw [show (0#64).toInt = 0 from rfl, zpow_zero, ← v1]
      exact enclX_self f1
    · obtain ⟨fx, x0⟩ := norm_fin cn
      have n0 : ¬ n = 0#64 := by rw [c1]; decide
      simp only [cn, n0, ite_true, ite_false]
      simp only [c1, ite_true]
      refine ⟨fx, x0, fun h => absurd h (by decide), ?_⟩
      rw [show (1#64).toInt = 1 from rfl, zpow_one]
      exact enclX_self fx
  have s : ∀ z : Binary64, (if nrm then (if n = 0#64 then one else if n = 1#64 then x else z) else z) = z := by
    intro z
    by_cases cn : nrm
    · rw [ite_eq_left cn, ite_eq_right (fun h => c ⟨cn, .inl h⟩), ite_eq_right (fun h => c ⟨cn, .inr h⟩)]
    · rw [ite_eq_right cn]
  simp only [s] at h ⊢
  exact kern c h

def pownTryIn : Mathri.TryInF where
  F := pownIn
  onRun := PownSpec64In
  promise_iff f := by
    change PownSpec64In f.run f.fails ↔ PownSpec64In (f.runM .nearest) f.fails
    rw [Fn2NDI.runM_nearest]
  fn := pownInFn
  anyMode m f fl hf := by
    obtain ⟨e, b1, b2, nf⟩ := hf
    have d := fun x n => pownIn_dec "mathri_pown_in" m x n
    change PownSpec64In (fun x n => if ExecFloat.Binary.isNaN (pownInFn.runM m x n).1 then f x n
        else pownInFn.runM m x n)
      (fun x n => if ExecFloat.Binary.isNaN (pownInFn.runM m x n).1 then fl x n else false)
    refine ⟨fun x n fx x0 nofail => ?_, ?_, ?_, fun x n h => ?_⟩
    · cases c : ExecFloat.Binary.isNaN (pownInFn.runM m x n).1
      · simp only [c, Bool.false_eq_true, ite_false]; exact (d x n c).encl
      · simp only [c, ite_true] at nofail ⊢; exact e x n fx x0 nofail
    · refine PownEnds.patchExact b1 Mathri.Pow.F64.Fs.nan_fin64 fun x n => ?_
      cases c : ExecFloat.Binary.isNaN (pownInFn.runM m x n).1
      · have D := d x n c
        exact .inr ⟨D.fx, D.x0, fun h => by
          simp only [c, Bool.false_eq_true, ite_false]; exact (D.zero h).1⟩
      · exact .inl (by simp only [c, ite_true])
    · refine PownEnds.patchExact b2 Mathri.Pow.F64.Fs.nan_fin64 fun x n => ?_
      cases c : ExecFloat.Binary.isNaN (pownInFn.runM m x n).1
      · have D := d x n c
        exact .inr ⟨D.fx, D.x0, fun h => by
          simp only [c, Bool.false_eq_true, ite_false]; exact (D.zero h).2⟩
      · exact .inl (by simp only [c, ite_true])
    · change (if ExecFloat.Binary.isNaN (pownInFn.runM m x n).1 then fl x n else false) = false
      split_ifs
      · exact nf x n h
      · rfl
  theorem_ := "Mathri.Pow.F64.AnyMode.NoFma.pownTryIn"

end Mathri.Pow.F64.AnyMode.NoFma
