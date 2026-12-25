/-
The tail of the binary64 `atan2pi_in` as a MathriIR program (`a2pTail64InIR`), in the context of a
tail (`Mathri.Atan2.Tail64Ctx`): `cr`'s fast pair times `1/π` (`a2pFastZ`) and the selection of the
binary64 `_in` programs (`Mathri.Atan.arc64InSel`): the pair's rounding `y` with the sign word of
`d = (h - y) + l` when `|d|` exceeds `2^-62·|y|`, else the accurate path's truncation (the cold call
`atan2pi_in_accurate` on the words of `A`, `B` and the code) with its own word; the ends are
`endsSF` of that pair.

`a2pAccInWIR` is the accurate path's word program (`Mathri.Atan2.gA2XG` with the output
`gA2pOut gA2OutZ`), computing `a2pAccIn` (`a2pAccInWIR_eval`).
-/
module

public import Mathri.Atanpi.F64.CR.Atan2Fn
public import Mathri.Atan2.F64.IN.Fn
public import Mathri.Atan2.F64.IN.LinOut
import Mathri.Atan.F64.FnEval
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Atan (A64CRWords a64Pool arc64InSel)
open Mathri.Atan2 (A2AccData A2LinOK A2AccPre a2FastIR a2CodeIR a2Code a2WordF a2AccM
  Tail64Ctx Tail64InOK gA2XG gA2OutZ gA2OutZ_out a2PairIR)

/-! ## The accurate path's word program -/

/-- The interval accurate path as a word program on `[wa, wb, code]`. -/
def a2pAccInWIR (D : A2AccData) : Exp [.u64, .u64, .u64] .u64 :=
  Lin.compile (fun _ e => e) _ (gA2XG (gA2pOut gA2OutZ) D 0).1 (gA2XG (gA2pOut gA2OutZ) D 0).2

/-- Its word: `a2pAccIn` where the program's precondition holds. -/
theorem a2pAccInWIR_eval (pool : Nat → Binary32) {D : A2AccData} (hL : A2LinOK D = true)
    {wa wb : BitVec 64} {xpos inv : Bool} (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    a2WordF pool (a2pAccInWIR D) wa wb (BitVec.ofNat 64 (a2Code xpos inv)) =
      BitVec.ofNat 64 (a2pAccIn D wa.toNat wb.toNat xpos inv) := by
  unfold a2WordF a2pAccInWIR
  refine Lin.compile_spec pool _ (fun _ e => e) _ _
    (· = BitVec.ofNat 64 (a2pAccIn D wa.toNat wb.toNat xpos inv)) fun _ _ e he => ?_
  rw [he]
  exact Mathri.Atan2.gA2XG_run _ (gA2pOut_out gA2OutZ_out) hL (word_cons_zero _ _)
    (by rw [word_cons_succ, word_cons_zero]) (by rw [word_cons_succ, word_cons_succ, word_cons_zero]) hP

/-! ## The model and the program -/

/-- **The tail of `atan2pi_in`**: the selection on the fast pair times `1/π`, with the accurate
path `acc`, and its ends. -/
def a2pTail64In (fm : Bool) (W : A64CRWords) (acc : Binary64 → Binary64 → Bool → Bool → Binary64)
    (A B : Binary64) (xpos inv : Bool) : Binary64 × Binary64 :=
  endsSF (arc64InSel (a2pFastZ fm W A B xpos inv) (acc A B xpos inv)).1
    (arc64InSel (a2pFastZ fm W A B xpos inv) (acc A B xpos inv)).2

section
variable {Γ : List Ty}

/-- The accurate path's call on `[d, y, l, h, A, B, xpos, inv, …]`: the binary64 of the word
program `w` on `wa`, `wb` and the code. -/
def a2pAccInIR (w : Exp [.u64, .u64, .u64] .u64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Tail64Ctx Γ) .f64 :=
  .call (ps := [.u64, .u64, .u64]) (params := ["code", "wb", "wa"]) "atan2pi_in_accurate"
    .cold (.ofBits64 w)
    (.tcons (a2CodeIR (v# 6) (v# 7)) (.tcons (.bits64 (v# 5)) (.tcons (.bits64 (v# 4)) .tnil)))

/-- **The tail of `atan2pi_in`**, around the accurate path's word program `w`. -/
def a2pTail64InIR (fm : Bool) (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) :
    Exp (Tail64Ctx Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["lo", "hi"]) (Mathri.Atan.arcEndsIR
    -- [l, h, A, B, xpos, inv, …]
    (.unpack (names := ["h", "l"]) (ap64MulZIR fm (a2FastIR fm W))
    -- [y, l, h, …]
    (.let_ "y" (.note (.rem "\ny = the rounded fast pair h + l of atan2(y, x)/pi, d = its error.")
        (.add64 (v# 1) (v# 0)))
    -- [d, y, l, h, A, B, xpos, inv, …]
    (.let_ "d"
        (.note (.rem "If |d| > 2^-62*|y|, the sign of d gives the ends; else the accurate path.")
        (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)))
      (.ite (.lt64 (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
            (.f64 Mathri.Exp2.wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
        (Mathri.Log2.withBitsIR (a2pAccInIR w)))))))
    (a2PairIR (v# 1) (v# 0))

end

private theorem a2pAccInIR_eval (w : Exp [.u64, .u64, .u64] .u64) {Γ' : List Ty}
    (d y l h A B : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ') :
    (a2pAccInIR (Γ := Γ') w).evalP a64Pool
        (.cons d (.cons y (.cons l (.cons h (.cons A (.cons B (.cons xp (.cons iv
          (.cons yv (.cons xv ρ)))))))))) =
      a2AccM (a2WordF a64Pool w) A B xp iv := by
  cases xp <;> cases iv <;> rfl

/-- **The tail's program computes its model.** -/
theorem a2pTail64InIR_ok (W : A64CRWords) (w : Exp [.u64, .u64, .u64] .u64) :
    Tail64InOK a64Pool (a2pTail64InIR fm W w) (a2pTail64In fm W (a2AccM (a2WordF a64Pool w))) := by
  intro Γ' A B xp iv yv xv ρ
  unfold a2pTail64InIR a2pTail64In
  rw [Mathri.Atan.a64unpack_eval]
  rw [Mathri.Atan.arcEndsIR_eval (c := (arc64InSel (a2pFastZ fm W A B xp iv)
      (a2AccM (a2WordF a64Pool w) A B xp iv)).1)
    (e := (arc64InSel (a2pFastZ fm W A B xp iv) (a2AccM (a2WordF a64Pool w) A B xp iv)).2)]
  · rfl
  rw [Mathri.Atan.a64unpack_eval,
    ap64MulZIR_eval fm _ _ (Mathri.Atan2.a2FastIR_eval a64Pool W A B xp iv _)]
  unfold arc64InSel
  simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq,
    Mathri.Log2.withBitsIR_eval, Mathri.Log2.withBits, a2pAccInIR_eval]
  by_cases hc : Mathri.Exp2.absF ((a2pFastZ fm W A B xp iv).1 + (a2pFastZ fm W A B xp iv).2) *
      d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF ((a2pFastZ fm W A B xp iv).1 -
        ((a2pFastZ fm W A B xp iv).1 + (a2pFastZ fm W A B xp iv).2) +
          (a2pFastZ fm W A B xp iv).2) <;>
  · simp only [Mathri.Exp2.absF] at hc ⊢
    simp only [a2pFastZ] at hc ⊢
    simp only [hc, ↓reduceIte]

end Mathri.Atanpi
