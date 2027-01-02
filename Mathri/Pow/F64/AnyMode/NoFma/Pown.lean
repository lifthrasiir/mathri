/-
`pown` without FMA in the caller's mode: the kernel of `Mathri.Pow.F64.AnyMode` on `|x|`, with the sign put
on `h + l`, for `x` of either sign and every `n ≠ 0`. Where `th` is past `±1100` the result is sure to
overflow or underflow and is made at once, for `|n| > 2^53` too, whose conversion to `y` is not exact: those
results are the only ones decided. So inputs uniform in their logarithm do not fall back to the guarded
program. `nfFix` is the faithful program, `nfCr` the correctly rounded one (`nfFix_alt`, `nfCr_dir`).
-/
module

public import Mathri.Pow.F64.AnyMode.NoFma.Words
public import Mathri.Pow.F64.AnyMode.OnN
import Mathri.F64.Mode
import Mathri.F64.SignBit
import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.Pow.F64.CR.FastPow
import Mathri.Pow.F64.CR.DdData
import Mathri.Pow.F64.FastWrap
import Mathri.Pow.F64.AnyMode.Inst

@[expose] public section

namespace Mathri.Pow.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Pow.F64.AnyMode FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2200

/-! ## The program -/

/-- `|x|`, on `[n, x]`. -/
def axIR : Exp [.u64, .f64] .f64 := .ofBits64 (.and (.bits64 (v# 1)) (.word wMag))

/-- `|x|` is normal and not `1`, and `n ≠ 0`. -/
def pownGd : Exp [.u64, .f64] .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word wMag)) (.word 0x0010000000000000#64))
      (.word 0x7fe0000000000000#64)) (.word 0#64) (.word 1#64))
    (.ite (.eq (.and (.bits64 (v# 1)) (.word wMag)) (.word wOneW)) (.word 1#64) (.word 0#64)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- `2^53` and `2^54`: `n + 2^53` past `2^54` is `|n| > 2^53`. -/
def w53 : BitVec 64 := 0x20000000000000#64
def w54 : BitVec 64 := 0x40000000000000#64

/-- The word `w` with its sign flipped where that of `sw` is set. -/
def flipIR {Γ : List Ty} (w sw : Exp Γ .u64) : Exp Γ .f64 := .ofBits64 (.xor w (.and sw (.word wSgn)))

/-- A sure overflow or underflow, of the sign of `sw`, `th` the kernel's. -/
def sureN (cr : Bool) {Γ : List Ty} (th : Exp Γ .f64) (sw : Exp Γ .u64) : Exp Γ .f64 :=
  match cr with
  | true => .mul64 (flipIR (bigIR th) sw) (.ofBits64 (bigIR th))
  | false => flipIR (.ite (.ult (.bits64 th) (.word wSgn)) (.word 0x7ff0000000000000#64) (.word 0#64)) sw

/-- The sign, the ending, and the sure results, on `[l, h, tl, th, ax, n, x]`. -/
def tailIR (cr : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .u64, .f64] .f64 :=
    .note (.rem "The sign of x^n, on h + l: negative for x < 0 and an odd n.") <|
      .let_ "sw" (.and (.bits64 (v# 6)) (.shl (v# 5) 63))
      (.let_ "tn" (v# 3)
      (.let_ "hn" (flipIR (.bits64 (v# 3)) (v# 1))
      (.let_ "ln" (flipIR (.bits64 (v# 3)) (v# 2))
      (.let_ "v" (endIR cr)
        (.note (.rem "|th| >= 1100: x^n is past every binary64, or below every subnormal. An |n| > 2^53,
          which y =") <|
          .note (.rem "(double)n does not hold exactly, is decided only so.") <|
          .let_ "big" (.ite (.ult (.word w54) (.iadd (v# 10) (.word w53))) (.word 1#64) (.word 0#64))
          (.let_ "sure" (.ite (sureIR (v# 9)) (.word 1#64) (.word 0#64))
            (.ite (.expect (.ult (.word 0#64) (.or (v# 1) (v# 0))) false)
              (.ite (.ult (.word 0#64) (v# 0)) (sureN cr (v# 10) (v# 6)) nanIR)
              (v# 2))))))))

/-- The kernel of `pown` on `[n, x]`, under its guard. -/
def kIRn (cr : Bool) : Exp [.u64, .f64] .f64 :=
  .let_ "x" axIR
  (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["th", "tl", "h", "l"])
    (redKIRt false Tl Ex (.cvt64 (v# 1)) finT outT)
    (tailIR cr))

/-- The kernel under its guard, NaN elsewhere. -/
def nfIR (cr : Bool) : Exp [.u64, .f64] .f64 := .ite pownGd (kIRn cr) nanIR

/-- `|x|` is normal, on `[r, n, x]`. -/
def xNorm : Exp [.f64, .u64, .f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 2)) (.word wMag)) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)

/-- The faithful program, and `x^0 = 1`. -/
def nfFix : Fn2ND := onN 0#64 xNorm oneE ⟨"mathri_pown_nofma_any", nfIR false⟩

/-- The rounded one, and `x^0 = 1`, `x^1 = x`, which are exact. -/
def nfCr : Fn2ND := onN 1#64 xNorm (v# 2) (onN 0#64 xNorm oneE ⟨"mathri_pown_cr_nofma_any", nfIR true⟩)

/-! ## The sign -/

/-- `w`, its sign flipped where `neg`. -/
def flipB (neg : Bool) (w : Binary64) : Binary64 :=
  if neg then ExecFloat.Binary.ofNatBits (word64 w ^^^ 0x8000000000000000#64).toNat else w

theorem flip_word (x : Binary64) (n : BitVec 64) (w : Binary64) :
    (ExecFloat.Binary.ofNatBits (word64 w ^^^ ((word64 x &&& (n <<< 63)) &&& wSgn)).toNat : Binary64) =
      flipB (negN x n) w := by
  rw [sw_and]
  unfold flipB
  split
  · rfl
  · rw [BitVec.xor_zero]
    have : (word64 w).toNat = ExecFloat.Binary.toNatBits w := by
      rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 w)]
    rw [this, ExecFloat.Binary.ofNatBits_toNatBits]

theorem flipB_val (neg : Bool) {w : Binary64} (f : Fin64 w) :
    Fin64 (flipB neg w) ∧ val (flipB neg w) = sg neg (val w) := by
  unfold flipB
  cases neg
  · exact ⟨f, rfl⟩
  · have e : (ExecFloat.Binary.ofNatBits (word64 w).toNat : Binary64) = w := by
      rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 w), ExecFloat.Binary.ofNatBits_toNatBits]
    have := val_xor_sign (word64 w) (by rw [e]; exact f)
    rw [e] at this
    exact this

/-- The kernel's `h + l`, signed, for the signed value. -/
theorem sgOK_flip {X : ℝ} {h l tl : Binary64} (K : KerOK false X h l tl) (neg : Bool) :
    SgOK false (sg neg ((2 : ℝ) ^ X)) (flipB neg h) (flipB neg l) tl := by
  have S := K.toSg rfl
  obtain ⟨fh, vh⟩ := flipB_val neg K.fh
  obtain ⟨fl, vl⟩ := flipB_val neg K.fl
  have a : ∀ a : ℝ, |sg neg a| = |a| := fun a => by cases neg <;> simp [sg]
  refine ⟨fh, fl, S.ft, S.tl_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a]; exact S.lo
  · rw [a]; exact S.hi
  · rw [vh, a, a]; exact S.h1
  · rw [vh, a, a]; exact S.h2
  · rw [vh, vl, a]
    have : sg neg (val h) + sg neg (val l) - sg neg ((2 : ℝ) ^ X) = sg neg (val h + val l - (2 : ℝ) ^ X) := by
      cases neg
      · rfl
      · simp only [sg, ite_true]; ring
    rw [this, a]; exact S.err
  · rw [vl, a, a]; exact S.l_le

/-! ## The guard -/

/-- What the guard gives. -/
structure GdOK (x : Binary64) (n : BitVec 64) : Prop where
  norm : ((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat
  ne1 : word64 x &&& wMag ≠ wOneW
  n0 : n ≠ 0#64

theorem gd_spec {m : Mode} {pool : Nat → Binary32} {x : Binary64} {n : BitVec 64}
    (h : pownGd.evalM m pool (.cons n (.cons x .nil)) = true) : GdOK x n := by
  simp only [pownGd, Exp.evalM, Env.get, decide_eq_true_eq] at h
  by_cases a : ((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat <;>
    by_cases b : word64 x &&& wMag = wOneW <;> by_cases c : n = 0#64 <;>
    simp only [a, b, c, ite_true, ite_false, BitVec.or_zero, BitVec.zero_or, BitVec.or_self] at h
  all_goals first | exact ⟨a, b, c⟩ | exact absurd h (by decide)

/-- The guard of the fast path of `pown`, on `|x|` and an exponent up to `2^53`. -/
theorem dom_ax {x : Binary64} {n k : BitVec 64} (G : GdOK x n)
    (hk : (k + w53).toNat < (0x40000000000001#64).toNat) (k0 : k ≠ 0#64) : pownDom (axV x) k = true := by
  change Mathri.Pow.pq64FastNCRW (word64 (axV x)) k = true
  rw [word_axV]
  unfold Mathri.Pow.pq64FastNCRW
  have a := G.norm
  have b : word64 x &&& wMag ≠ 0x3ff0000000000000#64 := G.ne1
  unfold w53 at hk
  simp only [a, hk, b, k0, decide_true, decide_false, Bool.false_eq_true, ite_true,
    ite_false, BitVec.or_self]

/-- What `|x|` gives the kernel. -/
theorem ax_in (md : Mode) {x : Binary64} {n : BitVec 64} (G : GdOK x n) :
    Fin64 x ∧ val x ≠ 0 ∧ val (axV x) = |val x| ∧
      InLm (Real.logb 2 |val x|) (rM md false Tl (axV x)) (s0M md Tl (axV x)) (llM Tl (axV x)) := by
  have d := dom_ax (k := 1#64) G (by decide) (by decide)
  have hg : Mathri.Pow.F64.Fs.pownG'.evalP Mathri.Pow.F64.Fs.P0 (.cons 1#64 (.cons (axV x) .nil)) = true := d
  have hT : Mathri.Pow.F64.Dd.ddTabOK T0 = true := Mathri.Pow.F64.CR.DdData.ok
  obtain ⟨fa, hlo⟩ := Mathri.Pow.F64.Fs.pownG'_norm hg
  obtain ⟨-, a0, -⟩ := Mathri.Pow.F64.Fs.pownG'_dom hg
  obtain ⟨-, hX, -⟩ := Mathri.Pow.F64.Fs.pownG'_red hT hg
  have fx : Fin64 x := by
    rw [axV_eq] at fa
    unfold Fin64 ExecFloat.Binary.isFinite at fa ⊢
    rwa [ExecFloat.Binary.toModel_abs, Model.isFinite_abs] at fa
  have v : val (axV x) = |val x| := by rw [axV_eq]; exact val_abs fx
  refine ⟨fx, fun h => ?_, v, ?_⟩
  · rw [v, h, abs_zero] at a0; exact lt_irrefl _ a0
  · rw [← v]; exact (inL_m false md fa hlo hX).toM

/-! ## The kernel's value -/

/-- A sure overflow or underflow of `pown`, of the sign `neg`. -/
def sureW' (cr neg : Bool) (m : Mode) (th : Binary64) : Binary64 :=
  if cr then
    ExecFloat.Binary.mul (d64 (if decide (ExecFloat.Binary.toNatBits th < 2 ^ 63) then wHuge neg else wMin neg))
      (d64 (if decide (ExecFloat.Binary.toNatBits th < 2 ^ 63) then wHuge false else wMin false)) m
  else d64 (if decide (ExecFloat.Binary.toNatBits th < 2 ^ 63) then
    (if neg then 0xfff0000000000000 else 0x7ff0000000000000) else (if neg then 0x8000000000000000 else 0))

private theorem sureN_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (th : Exp Γ .f64)
    (sw : Exp Γ .u64) (ρ : Env Γ) (x : Binary64) (n : BitVec 64)
    (hs : sw.evalM m pool ρ = word64 x &&& (n <<< 63)) :
    (sureN cr th sw).evalM m pool ρ = sureW' cr (negN x n) m (th.evalM m pool ρ) := by
  have w : (word64 (th.evalM m pool ρ)).toNat = ExecFloat.Binary.toNatBits (th.evalM m pool ρ) := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have lt : BitVec.ult (word64 (th.evalM m pool ρ)) wSgn =
      decide (ExecFloat.Binary.toNatBits (th.evalM m pool ρ) < 2 ^ 63) := by
    rw [BitVec.ult_eq_decide, w, show wSgn.toNat = 2 ^ 63 from rfl]
  have big : (bigIR th).evalM m pool ρ =
      if decide (ExecFloat.Binary.toNatBits (th.evalM m pool ρ) < 2 ^ 63) = true then 0x7fe0000000000000#64
      else 0x0010000000000000#64 := by
    rw [← lt]; rfl
  have fl : ∀ v : Exp Γ .u64, (flipIR v sw).evalM m pool ρ =
      ExecFloat.Binary.ofNatBits (v.evalM m pool ρ ^^^ (if negN x n then wSgn else 0#64)).toNat := by
    intro v
    rw [← sw_and, ← hs]; rfl
  cases cr
  · have e : (Exp.ite (.ult (.bits64 th) (.word wSgn)) (.word 0x7ff0000000000000#64) (.word 0#64)).evalM
        m pool ρ = if decide (ExecFloat.Binary.toNatBits (th.evalM m pool ρ) < 2 ^ 63) = true
          then 0x7ff0000000000000#64 else 0#64 := by
      rw [← lt]; rfl
    refine (fl _).trans ?_
    rw [e]
    unfold sureW' d64
    cases negN x n <;> split <;> rfl
  · change ExecFloat.Binary.mul ((flipIR (bigIR th) sw).evalM m pool ρ)
      (ExecFloat.Binary.ofNatBits ((bigIR th).evalM m pool ρ).toNat) m = _
    rw [fl, big]
    unfold sureW' d64 wHuge wMin
    cases negN x n <;> split <;> rfl

private theorem endNaN_flip (cr neg : Bool) (m : Mode) :
    ExecFloat.Binary.isNaN (endV cr m (flipB neg nanD) (flipB neg (d64 0)) (d64 0)) = true := by
  cases cr <;> cases neg <;> cases m <;> decide +kernel

/-- The kernel's `th`. -/
noncomputable def thN (m : Mode) (x : Binary64) (n : BitVec 64) : Binary64 :=
  kTh m (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))

set_option maxRecDepth 4000 in
/-- **The tail**, from what the kernel gives. -/
private theorem tail_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) (l h tl th ax : Binary64)
    (n : BitVec 64) (x : Binary64) :
    (tailIR cr).evalM m pool (.cons l (.cons h (.cons tl (.cons th (.cons ax (.cons (t := .u64) n
        (.cons (t := .f64) x .nil))))))) =
      if w54.toNat < (n + w53).toNat ∨ SureW th then
        if SureW th then sureW' cr (negN x n) m th else nanD
      else endV cr m (flipB (negN x n) h) (flipB (negN x n) l) tl := by
  have E : ∀ {Γ : List Ty} (h l tl : Binary64) (ρ : Env Γ),
      (endIR cr).evalM m pool (.cons (t := .f64) l (.cons (t := .f64) h (.cons (t := .f64) tl ρ))) =
        endV cr m h l tl := by
    intro Γ h l tl ρ
    cases cr
    · exact Mathri.F64.fixDDIR_evalM m pool h l _
    · exact zivVIR_evalM m false pool h l tl _
  have F : ∀ {Γ : List Ty} (w sw : Exp Γ .u64) (ρ : Env Γ),
      (flipIR w sw).evalM m pool ρ =
        ExecFloat.Binary.ofNatBits (w.evalM m pool ρ ^^^ (sw.evalM m pool ρ &&& wSgn)).toNat :=
    fun _ _ _ => rfl
  have B : ∀ {Γ : List Ty} (e : Exp Γ .f64) (ρ : Env Γ),
      (Exp.bits64 e).evalM m pool ρ = word64 (e.evalM m pool ρ) := fun _ _ => rfl
  have cold : ∀ (p q : Prop) [Decidable p] [Decidable q], ((0#64).toNat <
      ((if p then 1#64 else 0#64) ||| (if q then 1#64 else 0#64)).toNat) ↔ (p ∨ q) := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have pos : ∀ (q : Prop) [Decidable q], (0#64).toNat < (if q then 1#64 else 0#64).toNat ↔ q := by
    intro q _
    by_cases hq : q <;> simp [hq]
  simp only [tailIR, Exp.evalM, Env.get]
  simp only [F, Exp.evalM, Env.get]
  simp only [E, flip_word, sureIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq, cold, pos]
  by_cases c : w54.toNat < (n + w53).toNat ∨ SureW th
  swap
  · rw [ite_eq_right c, ite_eq_right c]
  rw [ite_eq_left c, ite_eq_left c]
  by_cases hs : SureW th
  swap
  · simp only [hs, ite_false]; rfl
  simp only [hs, ite_true]
  refine sureN_evalM cr m pool _ _ _ x n ?_
  rfl

/-- **The kernel** of `pown`, under its guard. -/
private theorem kIRn_evalM (cr : Bool) (m : Mode) (pool : Nat → Binary32) (x : Binary64) (n : BitVec 64) :
    (kIRn cr).evalM m pool (.cons n (.cons x .nil)) =
      if kRange (thN m x n) (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
          (llM Tl (axV x))) then
        if w54.toNat < (n + w53).toNat then nanD else
          endV cr m
            (flipB (negN x n) (kH Ex m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
              (llM Tl (axV x))))
            (flipB (negN x n) (kL Ex m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
              (llM Tl (axV x))))
            (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x)) (llM Tl (axV x)))
      else if SureW (thN m x n) then sureW' cr (negN x n) m (thN m x n)
      else if w54.toNat < (n + w53).toNat then nanD
      else endV cr m (flipB (negN x n) nanD) (flipB (negN x n) (d64 0)) (d64 0) := by
  set y := cvt64M m n with hy
  set r := rM m false Tl (axV x) with hr'
  set s0 := s0M m Tl (axV x) with hs0
  set ll := llM Tl (axV x) with hll
  set neg := negN x n with hneg
  have s0' : ¬ SureW (d64 0) := by unfold SureW; decide +kernel
  have R : (redKIRt false Tl Ex (.cvt64 (v# 1)) finT outT).evalM m pool (Env.cons (Γ := [.u64, .f64]) (t := .f64) (axV x) (.cons (t := .u64) n (.cons (t := .f64) x .nil))) =
      if kRange (thN m x n) (kTl m false y r s0 ll) then
        (d64 0, kTl m false y r s0 ll, kH Ex m false y r s0 ll, kL Ex m false y r s0 ll, ())
      else (thN m x n, d64 0, nanD, d64 0, ()) :=
    by
      have R0 := redKIRt_evalM false Tl Ex m pool (Γ := [.u64, .f64]) (.cvt64 (v# 1)) finT outT
        (fun h l tl => (d64 0, tl, h, l, ())) (fun th _ => (th, d64 0, nanD, d64 0, ()))
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (axV x) (.cons n (.cons x .nil))
      have Y : (Exp.cvt64 (v# 1)).evalM m pool (Env.cons (Γ := [.u64, .f64]) (t := .f64) (axV x) (.cons (t := .u64) n (.cons (t := .f64) x .nil))) = y := rfl
      rw [Y] at R0
      exact R0
  have ax : axIR.evalM m pool (.cons (t := .u64) n (.cons (t := .f64) x .nil)) = axV x := rfl
  change (Exp.unpack (ts := [.f64, .f64, .f64, .f64]) _ _ _).evalM m pool
    (Env.cons (t := .f64) (axIR.evalM m pool (.cons (t := .u64) n (.cons (t := .f64) x .nil)))
      (.cons (t := .u64) n (.cons (t := .f64) x .nil))) = _
  rw [ax]
  simp only [Exp.evalM]
  rw [R]
  by_cases hr : kRange (thN m x n) (kTl m false y r s0 ll)
  · rw [ite_eq_left hr, ite_eq_left hr]
    refine (tail_evalM cr m pool (kL Ex m false y r s0 ll) (kH Ex m false y r s0 ll) (kTl m false y r s0 ll)
      (d64 0) (axV x) n x).trans ?_
    simp only [s0', or_false, ite_false]
    rfl
  rw [ite_eq_right hr, ite_eq_right hr]
  refine (tail_evalM cr m pool (d64 0) nanD (d64 0) (thN m x n) (axV x) n x).trans ?_
  by_cases hs : SureW (thN m x n)
  · rw [ite_eq_left (.inr hs), ite_eq_left hs, ite_eq_left hs]
  rw [ite_eq_right hs]
  simp only [hs, or_false, ite_false]
  rfl

/-! ## What the programs return -/

/-- **In the kernel's range**, `|n| ≤ 2^53`: `h + l`, with the sign, stands for `x^n`. -/
theorem kern_ok (m : Mode) {x : Binary64} {n : BitVec 64} (G : GdOK x n) (b : ¬ w54.toNat < (n + w53).toNat)
    (hr : kRange (thN m x n) (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
      (llM Tl (axV x)))) :
    SgOK false (val x ^ n.toInt)
      (flipB (negN x n) (kH Ex m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x)) (llM Tl (axV x))))
      (flipB (negN x n) (kL Ex m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x)) (llM Tl (axV x))))
      (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x)) (llM Tl (axV x))) := by
  obtain ⟨fx, x0, va, -⟩ := ax_in m G
  have k : (n + w53).toNat < (0x40000000000001#64).toNat := by
    unfold w54 at b
    rw [show (0x40000000000000#64).toNat = 2 ^ 54 from rfl] at b
    rw [show (0x40000000000001#64).toNat = 2 ^ 54 + 1 from rfl]; omega
  have d := dom_ax G k G.n0
  obtain ⟨X, e, K⟩ := pown_ker false m d hr
  have S := sgOK_flip K (negN x n)
  rw [e, va, ← zpow_sign fx x0 n] at S
  exact S

/-- **A sure overflow or underflow**: `x^n` is `±2^X` past the range, on the side of `th`. -/
theorem sure_ok (m : Mode) {x : Binary64} {n : BitVec 64} (G : GdOK x n) (hs : SureW (thN m x n)) :
    ∃ X : ℝ, (decide (ExecFloat.Binary.toNatBits (thN m x n) < 2 ^ 63) = true → 1076 ≤ X) ∧
      (decide (ExecFloat.Binary.toNatBits (thN m x n) < 2 ^ 63) = false → X ≤ -1076) ∧
      val x ^ n.toInt = sg (negN x n) ((2 : ℝ) ^ X) := by
  obtain ⟨fx, x0, va, H⟩ := ax_in m G
  have zs := zpow_sign fx x0 n
  have a0 : 0 < |val x| := abs_pos.2 x0
  have eX : ∀ t : ℝ, (2 : ℝ) ^ (t * Real.logb 2 |val x|) = |val x| ^ t := fun t => by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) a0]
  have eZ : (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 |val x|) = |val x| ^ n.toInt := by
    rw [eX, Real.rpow_intCast]
  obtain ⟨fy, vy⟩ := cvt64M_spec m n
  have nz : |(n.toInt : ℝ)| ≤ 2 ^ 63 := by
    have h1 := n.toInt_lt
    have h2 := n.le_toInt
    have : |n.toInt| ≤ 2 ^ 63 := abs_le.2 ⟨by omega, by omega⟩
    rw [← Int.cast_abs]; exact_mod_cast this
  have n1 : 1 ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs fun h => G.n0 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have ye : |val (cvt64M m n) - n.toInt| ≤ |(n.toInt : ℝ)| / 2 ^ 50 := by
    rw [vy]
    have e := roundAtM_err m (n.toInt : ℝ)
    rw [u, η] at e
    refine e.trans ?_
    have t : (2 : ℝ) * (1 / 2 ^ 1075) ≤ 1 / 2 ^ 60 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
    linarith only [t, n1]
  have y2 : |val (cvt64M m n)| ≤ 2 ^ 64 := by
    have t := abs_sub_abs_le_abs_sub (val (cvt64M m n)) (n.toInt : ℝ)
    linarith only [t, ye, nz]
  obtain ⟨up, lo⟩ := sure_th m H fy y2 hs
  set L := Real.logb 2 |val x| with hL
  have P : |val (cvt64M m n) * L - n.toInt * L| ≤ |val (cvt64M m n) * L| / 2 ^ 40 := by
    rw [← sub_mul, abs_mul, abs_mul, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have t := abs_sub_abs_le_abs_sub (n.toInt : ℝ) (val (cvt64M m n))
    rw [abs_sub_comm (n.toInt : ℝ)] at t
    linarith only [t, ye, n1]
  obtain ⟨q1, q2⟩ := abs_le.1 P
  refine ⟨n.toInt * L, ?_, ?_, ?_⟩
  · intro h
    have a := up (of_decide_eq_true h)
    rw [abs_of_nonneg (le_trans (by norm_num) a)] at q2
    linarith only [a, q2]
  · intro h
    have a := lo (of_decide_eq_false h)
    rw [abs_of_nonpos (a.trans (by norm_num))] at q1
    linarith only [a, q1]
  · rw [zs, hL, eZ]

/-- The value of the program under its guard: NaN, a sure result, or the ending of the kernel. -/
private theorem nf_cases (cr : Bool) (m : Mode) (x : Binary64) (n : BitVec 64) (name : String)
    (h : ExecFloat.Binary.isNaN ((⟨name, nfIR cr⟩ : Fn2ND).runM m x n) = false) :
    Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
      ((∃ (up : Bool) (X : ℝ), (up = true → 1076 ≤ X) ∧ (up = false → X ≤ -1076) ∧
          val x ^ n.toInt = sg (negN x n) ((2 : ℝ) ^ X) ∧
          (⟨name, nfIR cr⟩ : Fn2ND).runM m x n =
            (if cr then ExecFloat.Binary.mul (d64 (if up then wHuge (negN x n) else wMin (negN x n)))
              (d64 (if up then wHuge false else wMin false)) m
            else d64 (if up then (if negN x n then 0xfff0000000000000 else 0x7ff0000000000000)
              else (if negN x n then 0x8000000000000000 else 0)))) ∨
        ∃ h l tl : Binary64, SgOK false (val x ^ n.toInt) h l tl ∧
          (⟨name, nfIR cr⟩ : Fn2ND).runM m x n = endV cr m h l tl) := by
  have g : (⟨name, nfIR cr⟩ : Fn2ND).runM m x n =
      if pownGd.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
      then (kIRn cr).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil))
      else (nanIR (Γ := [.u64, .f64])).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) :=
    rfl
  have nn : ExecFloat.Binary.isNaN (nanD) = true := by decide +kernel
  rw [g] at h ⊢
  by_cases hd : pownGd.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) = true
  swap
  · rw [ite_eq_right hd] at h
    exact absurd (h.symm.trans (show _ = true from nn)) (by simp)
  rw [ite_eq_left hd] at h ⊢
  have G := gd_spec hd
  obtain ⟨fx, x0, -, -⟩ := ax_in m G
  refine ⟨fx, x0, G.n0, ?_⟩
  rw [kIRn_evalM] at h ⊢
  simp only [] at h ⊢
  by_cases hr : kRange (thN m x n) (kTl m false (cvt64M m n) (rM m false Tl (axV x)) (s0M m Tl (axV x))
    (llM Tl (axV x)))
  · rw [ite_eq_left hr] at h ⊢
    by_cases b : w54.toNat < (n + w53).toNat
    · rw [ite_eq_left b, nn] at h; exact absurd h (by simp)
    rw [ite_eq_right b]
    exact .inr ⟨_, _, _, kern_ok m G b hr, rfl⟩
  rw [ite_eq_right hr] at h ⊢
  by_cases hs : SureW (thN m x n)
  swap
  · rw [ite_eq_right hs] at h
    split_ifs at h
    · rw [nn] at h; exact absurd h (by simp)
    · rw [endNaN_flip] at h; exact absurd h (by simp)
  rw [ite_eq_left hs]
  refine .inl ?_
  obtain ⟨X, u, l, e⟩ := sure_ok m G hs
  refine ⟨decide (ExecFloat.Binary.toNatBits (thN m x n) < 2 ^ 63), X, u, l, e, ?_⟩
  cases cr <;> rfl

/-- **What the faithful program returns** when it is not NaN. -/
theorem nf_alt {p : ℤ} (hp : 0 ≤ p) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64)
    (n : BitVec 64) (name : String)
    (h : ExecFloat.Binary.isNaN ((⟨name, nfIR false⟩ : Fn2ND).runM m x n) = false) :
    Fin64 x ∧ val x ≠ 0 ∧ n ≠ 0#64 ∧
      Close64 ((⟨name, nfIR false⟩ : Fn2ND).runM m x n) (val x ^ n.toInt) p := by
  obtain ⟨fx, x0, n0, c⟩ := nf_cases false m x n name h
  refine ⟨fx, x0, n0, ?_⟩
  rcases c with ⟨up, X, u, l, e, r⟩ | ⟨h', l', tl, S, r⟩
  · rw [r, e]
    exact sure_close (negN x n) hp u l
  · obtain ⟨f, d⟩ := fix_of_sg hm S
    rw [r]
    exact Inst.close_of_ulp hp f d

/-- **What the rounded program returns**: NaN, or `x^n` rounded in the mode. -/
theorem nf_dir (m : Mode) (x : Binary64) (n : BitVec 64) (name : String) :
    ExecFloat.Binary.isNaN ((⟨name, nfIR true⟩ : Fn2ND).runM m x n) = true ∨
      (Fin64 x ∧ val x ≠ 0 ∧ IsRound m (val x ^ n.toInt) ((⟨name, nfIR true⟩ : Fn2ND).runM m x n)) := by
  cases h : ExecFloat.Binary.isNaN ((⟨name, nfIR true⟩ : Fn2ND).runM m x n)
  swap
  · exact .inl rfl
  obtain ⟨fx, x0, -, c⟩ := nf_cases true m x n name h
  refine .inr ⟨fx, x0, ?_⟩
  rcases c with ⟨up, X, u, l, e, r⟩ | ⟨h', l', tl, S, r⟩
  · rw [r, e]
    exact sure_round m (negN x n) u l
  · rw [r] at h ⊢
    rcases cr_of_sg m S with z | z
    · change endV true m h' l' tl = _ at z
      rw [z] at h
      exact absurd h (by decide +kernel)
    · exact z

/-- `|x|` normal gives a finite nonzero `x`. -/
theorem xNorm_spec {m : Mode} {pool : Nat → Binary32} {r x : Binary64} {n : BitVec 64}
    (h : xNorm.evalM m pool (.cons r (.cons n (.cons x .nil))) = true) : Fin64 x ∧ val x ≠ 0 := by
  replace h : ((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    simp only [xNorm, Exp.evalM, Env.get] at h
    change decide (((word64 x &&& wMag) - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat) = true at h
    exact of_decide_eq_true h
  have G : GdOK x 1#64 ∨ word64 x &&& wMag = wOneW := by
    by_cases e : word64 x &&& wMag = wOneW
    · exact .inr e
    · exact .inl ⟨h, e, by decide⟩
  rcases G with G | e
  · obtain ⟨fx, x0, -⟩ := ax_in m G
    exact ⟨fx, x0⟩
  · have a : axV x = d64 0x3ff0000000000000 := by
      unfold axV; rw [e]; rfl
    have o := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    rw [axV_eq] at a
    have fx : Fin64 x := by
      have f : Fin64 (ExecFloat.Binary.abs x) := a ▸ o.1
      unfold Fin64 ExecFloat.Binary.isFinite at f ⊢
      rwa [ExecFloat.Binary.toModel_abs, Model.isFinite_abs] at f
    refine ⟨fx, fun z => ?_⟩
    have v := val_abs fx
    rw [a, z, abs_zero] at v
    have o2 : val (d64 0x3ff0000000000000) = 1 := by unfold d64; rw [o.2]; norm_num
    rw [o2] at v
    exact one_ne_zero v

end Mathri.Pow.F64.AnyMode.NoFma
