/-
The tail of the correctly rounded binary64 `atan2` as a MathriIR program (`a2TailCRIR`), in the
context of a tail (`Mathri.Atan2.Tail64Ctx`): the fast path (`Mathri.Atan2.a2Fast`), Ziv's test,
and, when the test fails, the cold call `atan2_accurate(|y|, x, code, wb, wa)`. That function runs
the accurate path's word program `w` on the words of `A`, `B` and the code of `xpos`, `inv`
(`Mathri.Atan2.a2Code`), in a call of its own (so that its word depends on those three alone), and
returns the binary64 of the word, or fails (`fail`, reporting `|y|` and `x`) when the word is `0`.

* `a2TailCRIR_ok`: the program computes `a2TailCR` around `a2AccM`, the binary64 of the word.
* `a2TailCRIR_fails`: it fails exactly when Ziv's test fails and the word is `0` (`a2TailFails`).
* `atan2IR_fails`: the whole program fails exactly when its general case reaches a tail that fails
  (`atan2Fails`, `a2GenK` on the failures), if its tiny branch never fails.
-/
module

import Mathri.Atan.F64.CR.FnEval
public import Mathri.Atan.F64.CR.FnK2
import Mathri.Atan.F64.CR.FnRun
public import Mathri.Atan2.F64.CR.Fast
public import Mathri.Atan2.F64.CR.LinAcc
import Mathri.Atan2.F64.Fn

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64CRWords a64DivS a64K2 a64Comb2Sub a64Comb2Add a64Ziv a64Sel wE63A wPI2h wPI2l
  wPIh wPIl a64DivSIR a64K2IR a64Comb2SubIR a64Comb2AddIR a64PairIR)

/-! ## The program -/

/-- The code of `xpos`, `inv` as a word (`Mathri.Atan2.a2Code`). -/
def a2CodeIR {Γ : List Ty} (xp iv : Exp Γ .bool) : Exp Γ .u64 :=
  .ite xp (.ite iv (.word 3#64) (.word 1#64)) (.ite iv (.word 2#64) (.word 0#64))

/-- The accurate path's function, on `[wa, wb, code, x, |y|]`: the word of the word program `w` on
`wa`, `wb`, `code` (its parameters, in a call of its own) as a binary64, or a failure when it is
`0`. -/
def a2AccBodyIR (w : Exp [.u64, .u64, .u64] .u64) : Exp [.u64, .u64, .u64, .f64, .f64] .f64 :=
  -- [word, wa, wb, code, x, |y|]
  .let_ "word" (.note (.rem "The accurate path on its three words; the word 0 means it cannot") <|
                .note (.rem "decide: fail, reporting |y| and x.")
      (.call (ps := [.u64, .u64, .u64]) "atan2_accurate_word" .dontCare w
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))) (params := ["code", "wb", "wa"])))
    (.ite (.ult (.word 0#64) (v# 0)) (.ofBits64 (v# 0))
      (.fail (ps := [.f64, .f64]) (.tcons (v# 5) (.tcons (v# 4) .tnil))))

/-- The fast path's double-double (`a2Fast`), on `[A, B, xpos, inv, …]`. -/
def a2FastIR (fm : Bool) (W : A64CRWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .bool :: .bool :: Γ) (.tup [.f64, .f64]) :=
  -- [ql, qh, A, B, xpos, inv, …]
  .unpack (names := ["qh", "ql"]) (a64DivSIR fm (v# 0) (.f64 wZero64) (v# 1))
  -- [L, H, ql, qh, A, B, xpos, inv, …]
  (.unpack (names := ["H", "L"]) (a64K2IR W (v# 1) (v# 0))
  (.ite (.note (.rem "Fast path: (qh, ql) = A/B and (H, L) = arctan of it as double-doubles;") <|
         .note (.rem "then the quadrant: K, pi/2 - K, pi/2 + K or pi - K by xpos and inv.")
      (v# 6))
    (.ite (v# 7) (a64Comb2SubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0))) (a64PairIR (v# 1) (v# 0)))
    (.ite (v# 7) (a64Comb2AddIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
      (a64Comb2SubIR wPIh wPIl (a64PairIR (v# 1) (v# 0))))))

/-- **The tail** of the correctly rounded `atan2`, around the accurate path's word program `w`. -/
def a2TailCRIR (fm : Bool) (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} :
    Exp (Tail64Ctx Γ) .f64 :=
  -- [l, h, A, B, xpos, inv, |y|, x, …]
  .unpack (names := ["h", "l"]) (a2FastIR fm W)
  -- [e, l, h, …]
  (.let_ "e" (.note (.rem "\nZiv test: the error of h + l is at most e = h*2^-63. If lb = h +") <|
              .note (.rem "(l - e) and ub = h + (l + e) are the same binary64, that is the") <|
              .note (.rem "result.")
      (.mul64 (v# 1) (.f64 wE63A)))
  -- [lb, e, l, h, …]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h, A, B, xpos, inv, |y|, x, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.call (ps := [.f64, .f64, .u64, .u64, .u64]) "atan2_accurate" .cold (a2AccBodyIR w)
      (.tcons (v# 9) (.tcons (v# 10) (.tcons (a2CodeIR (v# 7) (v# 8))
        (.tcons (.bits64 (v# 6)) (.tcons (.bits64 (v# 5)) .tnil)))))
      (params := ["ay", "x", "code", "wb", "wa"]))
    (v# 1)))))

/-! ## The models -/

section
variable (pool : Nat → Binary32)

/-- The word of the word program `w` on `wa`, `wb`, `c`. -/
def a2WordF (w : Exp [.u64, .u64, .u64] .u64) (wa wb c : BitVec 64) : BitVec 64 :=
  w.evalP pool (.cons wa (.cons wb (.cons c .nil)))

end

/-- The accurate path's answer on `A`, `B`: the binary64 of the word `wF` gives on their words and
the code. -/
def a2AccM (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (A B : Binary64) (xp iv : Bool) :
    Binary64 :=
  d64 (wF (bits64 A) (bits64 B) (BitVec.ofNat 64 (a2Code xp iv))).toNat

/-- Whether the tail fails: Ziv's test fails, and so does the accurate path (word `0`). -/
def a2TailFails (fm : Bool) (W : A64CRWords) (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64)
    (A B : Binary64) (xp iv : Bool) : Bool :=
  decide (0 < (bits64 (a64Ziv (a2Fast fm W A B xp iv)).1 ^^^
      bits64 (a64Ziv (a2Fast fm W A B xp iv)).2).toNat) &&
    decide ((wF (bits64 A) (bits64 B) (BitVec.ofNat 64 (a2Code xp iv))).toNat = 0)

/-- Whether the magnitude fails, around the general case's failures `gF` (`Mathri.Atan2.a2Mag`). -/
def a2MagFails (gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool) (ux ax ay : BitVec 64) : Bool :=
  if ay.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x7ff0000000000000#64).toNat then
      if ay.toNat < (1#64).toNat then false
      else if ax.toNat < (1#64).toNat then false else gF ux ax ay
    else false
  else false

/-- Whether `atan2(y, x)` fails, around the general case's failures `gF` (`Mathri.Atan2.atan2G`). -/
def atan2Fails (gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool) (y x : Binary64) : Bool :=
  let uy := bits64 y
  let ux := bits64 x
  let ay := uy &&& 0x7fffffffffffffff#64
  let ax := ux &&& 0x7fffffffffffffff#64
  if ay.toNat < (0x7ff0000000000001#64).toNat then
    if ax.toNat < (0x7ff0000000000001#64).toNat then a2MagFails gF ux ax ay else false
  else false

/-- `a2GenK` commutes with a map of its values. -/
theorem a2GenK_map {α β : Type} (f : α → β) (k : Binary64 → α) (tn : Binary64 → Binary64 → α)
    (tl : Binary64 → Binary64 → Bool → Bool → α) (ux ax ay : BitVec 64) :
    f (a2GenK k tn tl ux ax ay) =
      a2GenK (fun z => f (k z)) (fun a b => f (tn a b)) (fun A B xp iv => f (tl A B xp iv))
        ux ax ay := by
  unfold a2GenK; dsimp only; split_ifs <;> rfl

/-! ## The program computes the models -/

section
variable (pool : Nat → Binary32)

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (Mathri.Atan.a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (Mathri.Atan.a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem a2CodeIR_eval {Γ : List Ty} (xp iv : Exp Γ .bool) (ρ : Env Γ) :
    (a2CodeIR xp iv).evalP pool ρ = BitVec.ofNat 64 (a2Code (xp.evalP pool ρ) (iv.evalP pool ρ)) := by
  unfold a2CodeIR
  simp only [Exp.evalP]
  cases xp.evalP pool ρ <;> cases iv.evalP pool ρ <;> rfl

private theorem a2AccBodyIR_eval (w : Exp [.u64, .u64, .u64] .u64) (wa wb c : BitVec 64) (xv yv : Binary64) :
    (a2AccBodyIR w).evalP pool (.cons wa (.cons wb (.cons c (.cons xv (.cons yv .nil))))) =
      d64 (a2WordF pool w wa wb c).toNat := by
  show (if decide ((0#64).toNat < (a2WordF pool w wa wb c).toNat) = true then _ else _) = _
  by_cases h : (0#64).toNat < (a2WordF pool w wa wb c).toNat
  · rw [ite_eq_left (decide_eq_true h)]; rfl
  · rw [ite_eq_right (by simpa using h)]
    have : (a2WordF pool w wa wb c).toNat = 0 := by simp only [BitVec.toNat_ofNat] at h; omega
    rw [this]; rfl

private theorem a2AccBodyIR_fails (w : Exp [.u64, .u64, .u64] .u64)
    (hw : ∀ ρ, w.failsP pool ρ = false) (wa wb c : BitVec 64) (xv yv : Binary64) :
    (a2AccBodyIR w).failsP pool (.cons wa (.cons wb (.cons c (.cons xv (.cons yv .nil))))) =
      decide ((a2WordF pool w wa wb c).toNat = 0) := by
  simp only [a2AccBodyIR, Exp.failsP, Exp.evalP, Env.pushT, Env.get, Bool.false_or,
    Bool.or_false, a2WordF]
  by_cases h : (w.evalP pool (.cons wa (.cons wb (.cons c .nil)))).toNat = 0 <;> simp [h, hw]
  omega

theorem a2FastIR_eval (W : A64CRWords) {Γ : List Ty} (A B : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (a2FastIR fm W).evalP pool (.cons A (.cons B (.cons xp (.cons iv ρ)))) =
      ((a2Fast fm W A B xp iv).1, (a2Fast fm W A B xp iv).2, ()) := by
  unfold a2FastIR a2Fast a2Quad
  rw [Mathri.Atan.a64unpack_eval, Mathri.Atan.a64DivSIR_eval, Mathri.Atan.a64unpack_eval,
    Mathri.Atan.a64K2IR_eval]
  cases xp <;> cases iv
  · exact Mathri.Atan.a64Comb2SubIR_eval _ _ _ _ _ rfl
  · exact Mathri.Atan.a64Comb2AddIR_eval _ _ _ _ _ rfl
  · rfl
  · exact Mathri.Atan.a64Comb2SubIR_eval _ _ _ _ _ rfl

private theorem a2FastIR_nf (W : A64CRWords) {Γ : List Ty} (ρ : Env (.f64 :: .f64 :: .bool :: .bool :: Γ)) :
    (a2FastIR fm W).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (by cases fm <;> rfl) ρ

/-- **The tail's program computes its model**. -/
theorem a2TailCRIR_ok (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) :
    Tail64OK pool (a2TailCRIR fm W w) (a2TailCR fm W (a2AccM (a2WordF pool w))) := by
  intro Γ' A B xp iv yv xv ρ
  unfold a2TailCRIR a2TailCR a64Sel
  rw [Mathri.Atan.a64unpack_eval, a2FastIR_eval]
  by_cases h : 0 < (bits64 (a64Ziv (a2Fast fm W A B xp iv)).1 ^^^
      bits64 (a64Ziv (a2Fast fm W A B xp iv)).2).toNat
  · rw [ite_eq_left h]
    iteT h
    show (a2AccBodyIR w).evalP pool (.cons (bits64 A) (.cons (bits64 B)
      (.cons ((a2CodeIR (v# 7) (v# 8)).evalP pool _) (.cons xv (.cons yv .nil))))) = _
    rw [a2AccBodyIR_eval]
    cases xp <;> cases iv <;> rfl
  · rw [ite_eq_right h]
    iteF h
    rfl

private theorem a2unpack_fails {nms : List String} {Γ : List Ty} {ts : List Ty} {t : Ty}
    (c : Exp Γ (.tup ts)) (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ) :
    (Exp.unpack c b nms).failsP pool ρ =
      (c.failsP pool ρ || b.failsP pool (Env.pushT (c.evalP pool ρ) ρ)) :=
  rfl

private theorem a2let_nf {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (he : e.hasFail = false)
    (ρ : Env Γ) {n : String} :
    (Exp.let_ n e b).failsP pool ρ = b.failsP pool (.cons (e.evalP pool ρ) ρ) := by
  simp [Exp.failsP, Exp.failsP_of_hasFail pool e he]

private theorem a2ite_nfT {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (hc : c.hasFail = false)
    (ρ : Env Γ) (h : c.evalP pool ρ = true) : (Exp.ite c a b).failsP pool ρ = a.failsP pool ρ := by
  simp [Exp.failsP, Exp.failsP_of_hasFail pool c hc, h]

private theorem a2ite_nfF {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (hc : c.hasFail = false)
    (ρ : Env Γ) (h : c.evalP pool ρ = false) : (Exp.ite c a b).failsP pool ρ = b.failsP pool ρ := by
  simp [Exp.failsP, Exp.failsP_of_hasFail pool c hc, h]

private theorem a2call_nf {prm : List String} {Γ ps : List Ty} {t : Ty} (name : String) (hint : Inline)
    (body : Exp (ps.reverseAux []) t)
    (args : Exp Γ (.tup ps)) (ha : args.hasFail = false) (ρ : Env Γ) :
    (Exp.call name hint body args prm).failsP pool ρ =
      body.failsP pool (Env.pushT (args.evalP pool ρ) .nil) := by
  simp [Exp.failsP, Exp.failsP_of_hasFail pool args ha]

/-- **The tail fails** exactly when Ziv's test fails and the word is `0`, if the word program
never fails. -/
theorem a2TailCRIR_fails (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64)
    (hw : ∀ ρ, w.failsP pool ρ = false) {Γ' : List Ty} (A B : Binary64) (xp iv : Bool)
    (yv xv : Binary64) (ρ : Env Γ') :
    (a2TailCRIR fm W w).failsP pool (.cons A (.cons B (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) =
      a2TailFails fm W (a2WordF pool w) A B xp iv := by
  unfold a2TailCRIR a2TailFails
  rw [a2unpack_fails, a2FastIR_nf, a2FastIR_eval, Bool.false_or, a2let_nf _ _ _ rfl,
    a2let_nf _ _ _ rfl, a2let_nf _ _ _ rfl]
  by_cases h : 0 < (bits64 (a64Ziv (a2Fast fm W A B xp iv)).1 ^^^
      bits64 (a64Ziv (a2Fast fm W A B xp iv)).2).toNat
  · refine (a2ite_nfT pool _ _ _ (by rfl) _ (by exact decide_eq_true h)).trans ?_
    refine (a2call_nf pool _ _ _ _ (by rfl) _).trans ?_
    show (a2AccBodyIR w).failsP pool (.cons (bits64 A) (.cons (bits64 B)
      (.cons ((a2CodeIR (v# 7) (v# 8)).evalP pool _) (.cons xv (.cons yv .nil))))) = _
    rw [a2AccBodyIR_fails pool w hw, decide_eq_true h, Bool.true_and]
    cases xp <;> cases iv <;> rfl
  · refine (a2ite_nfF pool _ _ _ (by rfl) _ (by exact decide_eq_false h)).trans ?_
    rw [decide_eq_false h, Bool.false_and]
    rfl

/-- The general case fails exactly where it reaches a tail that fails. -/
private theorem a2GenIR_fails {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    (htn : ∀ {Γ' : List Ty} (ρ : Env (Tiny64Ctx Γ')), tn.failsP pool ρ = false)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64} {tlF : Binary64 → Binary64 → Bool → Bool → Bool}
    (htl : ∀ {Γ' : List Ty} (A B : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ'),
      tl.failsP pool (.cons A (.cons B (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) = tlF A B xp iv)
    {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ) :
    (a2GenIR tn tl).failsP pool (.cons ux (.cons ax (.cons ay ρ))) =
      a2GenK (fun _ => false) (fun _ _ => false) tlF ux ax ay := by
  simp only [a2GenIR, a2NormIR, Exp.failsP, Exp.evalP, Env.get, htl, htn, Bool.false_or,
    Bool.or_false, ite_self]
  unfold a2GenK
  simp only [ite_self]
  rfl

private theorem a2MagIR_fails {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.failsP pool (.cons ux (.cons ax (.cons ay ρ))) = gF ux ax ay)
    {Γ : List Ty} (ax ay ux : BitVec 64) (ρ : Env Γ) :
    (a2MagIR gen).failsP pool (.cons ax (.cons ay (.cons ux ρ))) = a2MagFails gF ux ax ay := by
  simp only [a2MagIR, Exp.failsP, Exp.evalP, Env.get, hgen, Bool.false_or, Bool.or_false,
    ite_self, decide_eq_true_eq]
  rfl

/-- **The program fails** exactly where its general case does. -/
private theorem atan2IR_fails {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.failsP pool (.cons ux (.cons ax (.cons ay ρ))) = gF ux ax ay)
    (y x : Binary64) :
    (atan2IR gen).failsP pool (.cons x (.cons y .nil)) = atan2Fails gF y x := by
  simp only [atan2IR, Exp.failsP, Exp.evalP, Env.get, a2MagIR_fails pool hgen, Bool.false_or,
    Bool.or_false, decide_eq_true_eq]
  rfl

end

/-- **The function fails** exactly where its general case reaches a tail that fails. -/
theorem atan2Fn_fails {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    (htn : ∀ {Γ' : List Ty} (ρ : Env (Tiny64Ctx Γ')),
      tn.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64} {tlF : Binary64 → Binary64 → Bool → Bool → Bool}
    (htl : ∀ {Γ' : List Ty} (A B : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ'),
      tl.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons A (.cons B (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) = tlF A B xp iv)
    (name : String) (y x : Binary64) :
    (atan2Fn tn tl name).fails y x = atan2Fails (a2GenK (fun _ => false) (fun _ _ => false) tlF) y x :=
  atan2IR_fails _ (fun ux ax ay ρ => a2GenIR_fails _ htn htl ux ax ay ρ) y x

end Mathri.Atan2
