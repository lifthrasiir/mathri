/-
The tail of the correctly rounded binary64 `atan2pi` as a MathriIR program (`a2pTail64CRIR`), in the
context of a tail (`Mathri.Atan2.Tail64Ctx`): `atan2`'s fast pair (`Mathri.Atan2.a2Fast`) times
`1/π` after a Fast2Sum (`ap64MulZ`), Ziv's test at `40·2^-69` (`ap64Ziv`), and, when the test fails,
the cold call `atan2pi_accurate(|y|, x, code, wb, wa)`. That function runs the accurate path's word
program `w` on the words of `A`, `B` and the code of `xpos`, `inv` (`Mathri.Atan2.a2Code`) in a call
of its own, and returns the binary64 of the word, or fails (`fail`, reporting `|y|` and `x`) when
the word is `0`.

* `a2pTail64CRIR_ok`: the program computes `a2pTail64CR` around `Mathri.Atan2.a2AccM`.
* `a2pTail64CRIR_fails`: it fails exactly when Ziv's test fails and the word is `0`.
* `a2pAccWIR`: the accurate path's word program (`Mathri.Atan2.gA2XG` with the output `gA2pOut`),
  computing `a2pAcc` where `atan2`'s accurate path's precondition holds (`a2pAccWIR_eval`).
-/
module

public import Mathri.Atanpi.F64.CR.Fn
public import Mathri.Atanpi.F64.Atan2AccSpec
public import Mathri.Atan2.F64.CR.Fn
import Mathri.Atan.F64.FnEval
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64CRWords a64Pool)
open Mathri.Atan2 (A2AccData A2LinOK A2AccPre a2Fast a2FastIR a2CodeIR a2Code a2WordF a2AccM
  Tail64Ctx Tail64OK gA2XG gA2Out gA2Out_out)

/-! ## The accurate path's word program -/

/-- The accurate path as a word program on `[wa, wb, code]`. -/
def a2pAccWIR (D : A2AccData) : Exp [.u64, .u64, .u64] .u64 :=
  Lin.compile (fun _ e => e) _ (gA2XG (gA2pOut gA2Out) D 0).1 (gA2XG (gA2pOut gA2Out) D 0).2

theorem a2pAccWIR_nf (pool : Nat → Binary32) (D : A2AccData) (ρ : Env [.u64, .u64, .u64]) :
    (a2pAccWIR D).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- Its word: `a2pAcc` where the program's precondition holds. -/
theorem a2pAccWIR_eval (pool : Nat → Binary32) {D : A2AccData} (hL : A2LinOK D = true)
    {wa wb : BitVec 64} {xpos inv : Bool} (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    a2WordF pool (a2pAccWIR D) wa wb (BitVec.ofNat 64 (a2Code xpos inv)) =
      BitVec.ofNat 64 (a2pAcc D wa.toNat wb.toNat xpos inv) := by
  unfold a2WordF a2pAccWIR
  refine Lin.compile_spec pool _ (fun _ e => e) _ _
    (· = BitVec.ofNat 64 (a2pAcc D wa.toNat wb.toNat xpos inv)) fun _ _ e he => ?_
  rw [he]
  exact Mathri.Atan2.gA2XG_run _ (gA2pOut_out gA2Out_out) hL (word_cons_zero _ _)
    (by rw [word_cons_succ, word_cons_zero]) (by rw [word_cons_succ, word_cons_succ, word_cons_zero]) hP

/-! ## The program -/

/-- The accurate path's function, on `[wa, wb, code, x, |y|]`: the word of the word program `w` on
`wa`, `wb`, `code` as a binary64, or a failure when it is `0`. -/
def a2pAccBodyIR (w : Exp [.u64, .u64, .u64] .u64) : Exp [.u64, .u64, .u64, .f64, .f64] .f64 :=
  -- [word, wa, wb, code, x, |y|]
  .let_ "word" (.note (.rem "Accurate path: the word of the result, 0 when it cannot decide.")
      (.call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"])
        "atan2pi_accurate_word" .dontCare w
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
    (.ite (.ult (.word 0#64) (v# 0)) (.ofBits64 (v# 0))
      (.fail (ps := [.f64, .f64]) (.tcons (v# 5) (.tcons (v# 4) .tnil))))

/-- **The tail** of the correctly rounded `atan2pi`, around the accurate path's word program `w`. -/
def a2pTail64CRIR (fm : Bool) (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} :
    Exp (Tail64Ctx Γ) .f64 :=
  -- [l, h, A, B, xpos, inv, |y|, x, …]
  .unpack (names := ["h", "l"]) (ap64MulZIR fm (a2FastIR fm W))
  -- [e, l, h, …]
  (.let_ "e" (.note (.rem "Ziv test on the fast (h, l) ~ atan2/pi: e = h*40*2^-69.")
      (.mul64 (v# 1) (.f64 wEZ)))
  -- [lb, e, l, h, …]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h, A, B, xpos, inv, |y|, x, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.note (.rem "h + (l - e) and h + (l + e) differ: the accurate path.") <|
      .call (ps := [.f64, .f64, .u64, .u64, .u64]) (params := ["ay", "x", "code", "wb", "wa"])
        "atan2pi_accurate" .cold (a2pAccBodyIR w)
      (.tcons (v# 9) (.tcons (v# 10) (.tcons (a2CodeIR (v# 7) (v# 8))
        (.tcons (.bits64 (v# 6)) (.tcons (.bits64 (v# 5)) .tnil))))))
    (v# 1)))))

/-! ## The models -/

/-- The fast path's pair times `1/π`. -/
def a2pFastZ (fm : Bool) (W : A64CRWords) (A B : Binary64) (xp iv : Bool) : Binary64 × Binary64 :=
  ap64MulZ fm (a2Fast fm W A B xp iv)

/-- **The tail of `atan2pi_cr`**, around the accurate path `acc`. -/
def a2pTail64CR (fm : Bool) (W : A64CRWords) (acc : Binary64 → Binary64 → Bool → Bool → Binary64)
    (A B : Binary64) (xp iv : Bool) : Binary64 :=
  if 0 < (bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).1 ^^^
      bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).2).toNat then acc A B xp iv
  else (ap64Ziv (a2pFastZ fm W A B xp iv)).1

/-- Whether the tail fails: Ziv's test fails, and so does the accurate path (word `0`). -/
def a2pTailFails (fm : Bool) (W : A64CRWords) (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (A B : Binary64) (xp iv : Bool) : Bool :=
  decide (0 < (bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).1 ^^^
      bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).2).toNat) &&
    decide ((wF (bits64 A) (bits64 B) (BitVec.ofNat 64 (a2Code xp iv))).toNat = 0)

/-! ## The program computes the models -/

section
variable (pool : Nat → Binary32)

private theorem a2pAccBodyIR_eval (w : Exp [.u64, .u64, .u64] .u64) (wa wb c : BitVec 64)
    (xv yv : Binary64) :
    (a2pAccBodyIR w).evalP pool (.cons wa (.cons wb (.cons c (.cons xv (.cons yv .nil))))) =
      d64 (a2WordF pool w wa wb c).toNat := by
  show (if decide ((0#64).toNat < (a2WordF pool w wa wb c).toNat) = true then _ else _) = _
  by_cases h : (0#64).toNat < (a2WordF pool w wa wb c).toNat
  · rw [ite_eq_left (decide_eq_true h)]; rfl
  · rw [ite_eq_right (by simpa using h)]
    have : (a2WordF pool w wa wb c).toNat = 0 := by simp only [BitVec.toNat_ofNat] at h; omega
    rw [this]; rfl

private theorem a2pAccBodyIR_fails (w : Exp [.u64, .u64, .u64] .u64)
    (hw : ∀ ρ, w.failsP pool ρ = false) (wa wb c : BitVec 64) (xv yv : Binary64) :
    (a2pAccBodyIR w).failsP pool (.cons wa (.cons wb (.cons c (.cons xv (.cons yv .nil))))) =
      decide ((a2WordF pool w wa wb c).toNat = 0) := by
  simp only [a2pAccBodyIR, Exp.failsP, Exp.evalP, Env.pushT, Env.get, Bool.false_or,
    Bool.or_false, a2WordF]
  by_cases h : (w.evalP pool (.cons wa (.cons wb (.cons c .nil)))).toNat = 0 <;> simp [h, hw]
  omega

private theorem a2CodeIR_eval {Γ : List Ty} (xp iv : Exp Γ .bool) (ρ : Env Γ) :
    (a2CodeIR xp iv).evalP pool ρ = BitVec.ofNat 64 (a2Code (xp.evalP pool ρ) (iv.evalP pool ρ)) := by
  unfold a2CodeIR
  simp only [Exp.evalP]
  cases xp.evalP pool ρ <;> cases iv.evalP pool ρ <;> rfl

end

private theorem a2pFastZIR_eval (W : A64CRWords) {Γ : List Ty} (A B : Binary64) (xp iv : Bool)
    (ρ : Env Γ) :
    (ap64MulZIR fm (a2FastIR fm W)).evalP a64Pool (.cons A (.cons B (.cons xp (.cons iv ρ)))) =
      ((a2pFastZ fm W A B xp iv).1, (a2pFastZ fm W A B xp iv).2, ()) :=
  ap64MulZIR_eval fm _ _ (Mathri.Atan2.a2FastIR_eval a64Pool W A B xp iv ρ)

private theorem a2pFastZIR_nf (W : A64CRWords) {Γ : List Ty}
    (ρ : Env (.f64 :: .f64 :: .bool :: .bool :: Γ)) :
    (ap64MulZIR fm (a2FastIR fm W)).failsP a64Pool ρ = false :=
  Exp.failsP_of_hasFail a64Pool _ (by cases fm <;> rfl) ρ

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (Mathri.Atan.a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (Mathri.Atan.a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

/-- **The tail's program computes its model**. -/
theorem a2pTail64CRIR_ok (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) :
    Tail64OK a64Pool (a2pTail64CRIR fm W w) (a2pTail64CR fm W (a2AccM (a2WordF a64Pool w))) := by
  intro Γ' A B xp iv yv xv ρ
  unfold a2pTail64CRIR a2pTail64CR
  rw [Mathri.Atan.a64unpack_eval, a2pFastZIR_eval]
  by_cases h : 0 < (bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).1 ^^^
      bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).2).toNat
  · rw [ite_eq_left h]
    iteT h
    show (a2pAccBodyIR w).evalP a64Pool (.cons (bits64 A) (.cons (bits64 B)
      (.cons ((a2CodeIR (v# 7) (v# 8)).evalP a64Pool _) (.cons xv (.cons yv .nil))))) = _
    rw [a2pAccBodyIR_eval]
    cases xp <;> cases iv <;> rfl
  · rw [ite_eq_right h]
    iteF h
    rfl

private theorem unpack_fails {nms : List String} {Γ : List Ty} {ts : List Ty} {t : Ty} (c : Exp Γ (.tup ts))
    (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).failsP a64Pool ρ =
      (c.failsP a64Pool ρ || b.failsP a64Pool (Env.pushT (c.evalP a64Pool ρ) ρ)) :=
  rfl

private theorem let_nf {nm : String} {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t)
    (he : e.hasFail = false) (ρ : Env Γ) :
    (Exp.let_ nm e b).failsP a64Pool ρ = b.failsP a64Pool (.cons (e.evalP a64Pool ρ) ρ) := by
  simp [Exp.failsP, Exp.failsP_of_hasFail a64Pool e he]

private theorem ite_nfT {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t)
    (hc : c.hasFail = false) (ρ : Env Γ) (h : c.evalP a64Pool ρ = true) :
    (Exp.ite c a b).failsP a64Pool ρ = a.failsP a64Pool ρ := by
  simp [Exp.failsP, Exp.failsP_of_hasFail a64Pool c hc, h]

private theorem ite_nfF {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t)
    (hc : c.hasFail = false) (ρ : Env Γ) (h : c.evalP a64Pool ρ = false) :
    (Exp.ite c a b).failsP a64Pool ρ = b.failsP a64Pool ρ := by
  simp [Exp.failsP, Exp.failsP_of_hasFail a64Pool c hc, h]

private theorem call_nf {prm : List String} {Γ ps : List Ty} {t : Ty} (name : String) (hint : Inline)
    (body : Exp (ps.reverseAux []) t) (args : Exp Γ (.tup ps)) (ha : args.hasFail = false)
    (ρ : Env Γ) :
    (Exp.call name hint body args prm).failsP a64Pool ρ =
      body.failsP a64Pool (Env.pushT (args.evalP a64Pool ρ) .nil) := by
  simp [Exp.failsP, Exp.failsP_of_hasFail a64Pool args ha]

/-- **The tail fails** exactly when Ziv's test fails and the word is `0`, if the word program
never fails. -/
theorem a2pTail64CRIR_fails (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64)
    (hw : ∀ ρ, w.failsP a64Pool ρ = false) {Γ' : List Ty} (A B : Binary64) (xp iv : Bool)
    (yv xv : Binary64) (ρ : Env Γ') :
    (a2pTail64CRIR fm W w).failsP a64Pool
        (.cons A (.cons B (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      a2pTailFails fm W (a2WordF a64Pool w) A B xp iv := by
  unfold a2pTail64CRIR a2pTailFails
  rw [unpack_fails, a2pFastZIR_nf, a2pFastZIR_eval, Bool.false_or, let_nf _ _ rfl,
    let_nf _ _ rfl, let_nf _ _ rfl]
  by_cases h : 0 < (bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).1 ^^^
      bits64 (ap64Ziv (a2pFastZ fm W A B xp iv)).2).toNat
  · refine (ite_nfT _ _ _ (by rfl) _ (by exact decide_eq_true h)).trans ?_
    rw [Exp.failsP]
    refine (call_nf _ _ _ _ (by rfl) _).trans ?_
    show (a2pAccBodyIR w).failsP a64Pool (.cons (bits64 A) (.cons (bits64 B)
      (.cons ((a2CodeIR (v# 7) (v# 8)).evalP a64Pool _) (.cons xv (.cons yv .nil))))) = _
    rw [a2pAccBodyIR_fails a64Pool w hw, decide_eq_true h, Bool.true_and]
    cases xp <;> cases iv <;> rfl
  · refine (ite_nfF _ _ _ (by rfl) _ (by exact decide_eq_false h)).trans ?_
    rw [decide_eq_false h, Bool.false_and]
    rfl

end Mathri.Atanpi
