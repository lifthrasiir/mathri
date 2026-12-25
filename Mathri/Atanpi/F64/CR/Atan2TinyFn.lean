/-
The tiny branch of the correctly rounded binary64 `atan2pi` as a MathriIR program (`a2pTinyCRIR`),
in the context `[word(b), word(a), b, a, …]` of a tiny branch (`Mathri.Atan2.Tiny64Ctx`): the fast
branch `Mathri.Atanpi.a2pFixIR` on the grid of half an ulp, rounded to nearest on words
(`a2pTinyRnIR`), and where it is undecided the accurate path (`a2pTinyAccIR`): the cold
call `atan2pi_tiny(a, b)`, which takes `a1 = a·2^64` for a subnormal `a` (`a` otherwise), runs the
word program `w` on the words of `a1`, `b` and the flag `s` of the `2^64` in a call of its own, and
returns the binary64 of the word, with underflow (`Flag`) where it is subnormal or zero, or fails
(`fail`, reporting `a` and `b`) when the word is `paUnd`.

* `a2tWIR`: the word program of the accurate tiny path (`gA2pTinyX` with an output `out`), computing
  `a2tOut F` (`a2tWIR_eval`), with `pow`'s output `gTOut`/`paOut` for `_cr`.
* `a2pTinyCRIR_ok`, `a2pTinyCRIR_fails`: the program computes `a2pTinyCR` and fails exactly when
  the fast branch is undecided and the word is `paUnd`.
-/
module

public import Mathri.Atanpi.F64.LinAtan2Tiny
public import Mathri.Atanpi.F64.Atan2TinyFix
public import Mathri.Atan2.F64.CR.Fn
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (A2AccData A2LinOK a2WordF Tiny64Ctx Tiny64OK)
open Mathri.Pow (paUnd)

/-! ## The word program -/

/-- The accurate tiny path as a word program on `[wa1, wb, s]`. -/
def a2tWIR (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (D : A2AccData) : Exp [.u64, .u64, .u64] .u64 :=
  Lin.compile (fun _ e => e) _ (gA2pTinyX out D 0).1 (gA2pTinyX out D 0).2

theorem a2tWIR_nf (pool : Nat → Binary32) (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (D : A2AccData)
    (ρ : Env [.u64, .u64, .u64]) : (a2tWIR out D).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- Its word: `a2tOut F` on the words, for `s < 2`. -/
theorem a2tWIR_eval (pool : Nat → Binary32) {out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ}
    {F : ℕ → ℕ → ℕ} (hout : A2TOutSpec out F) {D : A2AccData} (hL : A2LinOK D = true)
    (wa wb s : BitVec 64) (hs : s.toNat < 2) :
    a2WordF pool (a2tWIR out D) wa wb s = ow (a2tOut F D wa.toNat wb.toNat s.toNat) := by
  unfold a2WordF a2tWIR
  refine Lin.compile_spec pool _ (fun _ e => e) _ _
    (· = ow (a2tOut F D wa.toNat wb.toNat s.toNat)) fun _ _ e he => ?_
  rw [he]
  exact gA2pTinyX_run _ hout hL (word_cons_zero _ _) (by rw [word_cons_succ, word_cons_zero])
    (by rw [word_cons_succ, word_cons_succ, word_cons_zero]) hs

/-! ## The program -/

/-- The tiny branch's function, on `[b, a]`. -/
def a2pTinyBodyIR (w : Exp [.u64, .u64, .u64] .u64) : Exp [.f64, .f64] .f64 :=
  -- [sub, b, a]
  .note (.rem "atan2(y, x)/pi for a tiny ratio a/b, with a1 = a*2^64 if a is subnormal.") <|
  .let_ "sub" (.ult (.bits64 (v# 1)) (.word 0x0010000000000000#64))
  -- [a1, sub, b, a]
  (.let_ "a1" (.ite (v# 0) (.mul64 (v# 2) (.f64 w2p64)) (v# 2))
  -- [word, a1, sub, b, a]
  (.let_ "word" (.note
      (.rem "Accurate integer path on the words of a1, b and the flag of the 2^64.")
    (.call (ps := [.u64, .u64, .u64]) (params := ["s", "wb", "wa"]) "atan2pi_tiny_word" .dontCare w
      (.tcons (.ite (v# 1) (.word 1#64) (.word 0#64)) (.tcons (.bits64 (v# 2))
        (.tcons (.bits64 (v# 0)) .tnil)))))
    (.note (.rem "Underflow if subnormal or zero; an undecided word fails.") <|
    .ite (.ult (v# 0) (.word (BitVec.ofNat 64 paUnd)))
      (.flag .underflow (.ofBits64 (.or (v# 0) (.word 1#64))) (.ofBits64 (v# 0)))
      (.fail (ps := [.f64, .f64]) (.tcons (v# 4) (.tcons (v# 3) .tnil))))))

/-- The accurate path on `a`, `b`, around the word program `w`. -/
def a2pTinyAccIR (w : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} (a b : Var Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["a", "b"]) "atan2pi_tiny" .cold (a2pTinyBodyIR w)
    (.tcons (.var a) (.tcons (.var b) .tnil))

/-- **The tiny branch** of the correctly rounded `atan2pi`, around the word program `w`. -/
def a2pTinyCRIR (fm : Bool) (w : Exp [.u64, .u64, .u64] .u64) {Γ : List Ty} : Exp (Tiny64Ctx Γ) .f64 :=
  a2pFixIR fm 1086#64 (a2pFixOrIR (a2pTinyAccIR w fixVa fixVb) a2pTinyRnIR)

/-! ## The models -/

/-- The word of the tiny branch on `a`, `b`: `w` on `a1`, `b`, `s`. -/
def a2pTinyW (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) : BitVec 64 :=
  let sub := decide ((bits64 a).toNat < (0x0010000000000000#64).toNat)
  wF (bits64 (if sub then a * d64 w2p64 else a)) (bits64 b) (if sub then 1#64 else 0#64)

/-- The accurate path of the tiny branch: the binary64 of the word, `+0` where it fails. -/
def a2pTinyAcc (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) : Binary64 :=
  if decide ((a2pTinyW wF a b).toNat < (BitVec.ofNat 64 paUnd).toNat) = true then
    d64 (a2pTinyW wF a b).toNat
  else d64 0

/-- Whether the accurate path of the tiny branch fails. -/
def a2pTinyAccFails (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) : Bool :=
  !decide ((a2pTinyW wF a b).toNat < (BitVec.ofNat 64 paUnd).toNat)

/-- **The tiny branch of `atan2pi_cr`**. -/
def a2pTinyCR (fm : Bool) (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) :
    Binary64 :=
  if (a2pFix fm 1086#64 a b).bad = true then a2pTinyAcc wF a b
  else (a2pFix fm 1086#64 a b).rn

/-- **The tiny branch's failures**. -/
def a2pTinyFails (fm : Bool) (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) :
    Bool :=
  (a2pFix fm 1086#64 a b).bad && a2pTinyAccFails wF a b

/-! ## The program computes the models -/

/-- The pool of the program: its binary32 constants. -/
local notation "pl" => fun w => ExecFloat.Binary.ofNatBits w

theorem a2pTinyCRIR_ok (fm : Bool) (w : Exp [.u64, .u64, .u64] .u64) :
    Tiny64OK pl (a2pTinyCRIR fm w) (a2pTinyCR fm (a2WordF pl w)) := by
  intro Γ' a b ρ
  obtain ⟨f, s, p, B, A, w1, a1, sub, h⟩ := a2pFixIR_eval fm 1086#64
    (a2pFixOrIR (a2pTinyAccIR w fixVa fixVb) a2pTinyRnIR) a b ρ
  refine Eq.trans h ?_
  rw [a2pFixOrIR_eval]
  unfold a2pTinyCR
  generalize a2pFix fm 1086#64 a b = W
  split <;> rfl

private theorem a2pTinyAccIR_fails (w : Exp [.u64, .u64, .u64] .u64) (hw : ∀ ρ, w.failsP pl ρ = false)
    {Γ' : List Ty} (a b : Binary64) (va vb : Var Γ' .f64) (ρ : Env Γ') (ha : ρ.get va = a)
    (hb : ρ.get vb = b) :
    (a2pTinyAccIR w va vb).failsP pl ρ = a2pTinyAccFails (a2WordF pl w) a b := by
  subst ha hb
  unfold a2pTinyAccFails
  generalize ha : ρ.get va = a
  generalize hb : ρ.get vb = b
  simp only [a2pTinyAccIR, a2pTinyBodyIR, Exp.failsP, Exp.evalP, ha, hb, Bool.false_or, Bool.or_false,
    ite_self]
  erw [hw, Bool.false_or]
  show (if decide ((a2pTinyW (a2WordF pl w) a b).toNat < (BitVec.ofNat 64 paUnd).toNat) = true
    then false else true) = _
  cases decide ((a2pTinyW (a2WordF pl w) a b).toNat < (BitVec.ofNat 64 paUnd).toNat) <;> rfl

theorem a2pTinyCRIR_fails (fm : Bool) (w : Exp [.u64, .u64, .u64] .u64)
    (hw : ∀ ρ, w.failsP pl ρ = false) {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ') :
    (a2pTinyCRIR fm w).failsP pl (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) =
      a2pTinyFails fm (a2WordF pl w) a b := by
  obtain ⟨f, s, p, B, A, w1, a1, sub, h⟩ := a2pFixIR_fails fm 1086#64
    (a2pFixOrIR (a2pTinyAccIR w fixVa fixVb) a2pTinyRnIR) a b ρ
  refine Eq.trans h ?_
  rw [a2pFixOrIR_fails _ _ rfl, a2pTinyAccIR_fails w hw a b fixVa fixVb _ rfl rfl]
  rfl

end Mathri.Atanpi
