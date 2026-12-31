/-
The binary64 `cosh` of the directed modes without FMA on every finite `x`, as a MathriIR program and its
Lean model, every operation rounding in the mode `m`. With `a = |x|`:

    (t1, q1), (t2, q2)   `exp`'s kernel of every mode (`Mathri.Exp.expTQ`) on a and -a, e^±a ≈ t + t·q
    hi, lo               t1, t2 ordered
    s = hi + lo,  l = lo - (s - hi) + (t1·q1 + t2·q2)
    fixDD(s, l)·(1/2)

for `2^-26 ≤ a < 690`. Below this range return 1. From 690 on use `shNfHuge`, half the square of
`e^(a/2)` up to overflow.

`mathri_cosh_pN` runs it outside round-to-nearest (`Mathri.AltMode64`).
-/
module

public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.F64.ModeOut
public import Mathri.IR.Mode64
public import Mathri.Expm1.F64.AnyMode.NoFma.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 fixDD fixDDIR fixDDIR_evalM)
open Mathri.Exp (wExpAny acKerNf acKerNfIR acKerNfIR_evalM expTQ wInvLn2 wNL2H wNL2L wE2 wE3 wE4 wE5)
open Mathri.Expm1 (wNfHuge wNfMax wNfInf emNfOvf emNfOvfIR emNfOvfIR_evalM emNfSqH emNfSqHIR emNfSqHIR_evalM)
open Mathri.Exp2 (wSH43 anyTF anyTrF tab512IR)

/-- The words of `1/2` and of `1`. -/
def wNfHalf : Nat := 0x3fe0000000000000
def wNfOne : Nat := 0x3ff0000000000000

/-- `(t, q)` with `e^x ≈ t + t·q` on `x` (variable 0): `Mathri.Exp.expnAnyIR` up to `q`. -/
def chNfTQIR (T : List (BitVec 64)) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "e^x is about t + t*q, for |x| < 690 in any rounding mode: s = 1.5*2^43 + n/512.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wInvLn2)) (.f64 wSH43))
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  (.note (.rem "z = x - n*log(2)/512, with the constant in two parts.") <|
    .let_ "z" (.add64 (.add64 (v# 2) (.mul64 (v# 0) (.f64 wNL2H))) (.mul64 (v# 0) (.f64 wNL2L)))
  (.note (.rem "Table lookup: n is in the low bits of s; 2^(n/512) is about t*(1 + tr).") <|
    .let_ "sb" (.bits64 (v# 2))
  (.let_ "" (v# 0)
  -- t, tr: [tr, t, sb, sb, …]
  (.unpack (names := ["t", "tr"]) (tab512IR T (v# 0))
  (.note (.rem "Polynomial: q is about e^z - 1 plus the table's tail tr.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  (.let_ "P" (.add64 (.add64 (.f64 wE2) (.mul64 (v# 5) (.f64 wE3)))
      (.mul64 (v# 0) (.add64 (.f64 wE4) (.mul64 (v# 5) (.f64 wE5)))))
  (.let_ "q" (.add64 (.add64 (v# 6) (v# 2)) (.mul64 (v# 1) (v# 0)))
    (.tcons (v# 4) (.tcons (v# 0) .tnil))))))))))

theorem chNfTQIR_evalM (T : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (chNfTQIR T).evalM m pool (.cons x .nil) =
      ((expTQ true T m x).1, (expTQ true T m x).2, ()) := by
  unfold chNfTQIR tab512IR expTQ Mathri.Exp.expSB Mathri.Exp.expZ Mathri.Exp.expK Mathri.Exp.expS anyTF anyTrF
    Mathri.Exp.expnQF
  simp only [Exp.evalM, Env.pushT, Env.get, ↓reduceIte, d64]
  rfl

/-- `a < b` on the words. -/
def chNfLt (a b : Binary64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat <
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)).toNat)

/-- At least `1`, which `cosh x` is. -/
def chNfClamp (y : Binary64) : Binary64 := bif chNfLt y (d64 wNfOne) then d64 wNfOne else y

/-- The end of the program, from the two kernel values ordered as `hi`, `lo`, and
`A = t1·q1 + t2·q2`. -/
noncomputable def chNfEnd (m : Mode) (hi lo A : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.add hi lo m
  let l := ExecFloat.Binary.add (ExecFloat.Binary.sub lo (ExecFloat.Binary.sub s hi m) m) A m
  chNfClamp (ExecFloat.Binary.mul (fixDD m s l) (d64 wNfHalf) m)

/-- The program on `a = |x|`. -/
noncomputable def chNfMain (T : List (BitVec 64)) (m : Mode) (a : Binary64) : Binary64 :=
  let u := expTQ true T m a
  let v := expTQ true T m (-a)
  chNfEnd m (bif chNfLt u.1 v.1 then v.1 else u.1) (bif chNfLt u.1 v.1 then u.1 else v.1)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul u.1 u.2 m) (ExecFloat.Binary.mul v.1 v.2 m) m)

/-- `|x|`, by its word. -/
def chNfAbs (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat

/-- The word of the largest `a` with `cosh a < 2^1024`. -/
def wNfTopH : BitVec 64 := 0x408633ce8fb9f87d#64

/-- `cosh a` and `sinh a` from `690` up: half the square of `e^(a/2)`, `+∞` on overflow. -/
noncomputable def shNfHuge (m : Mode) (a : Binary64) : Binary64 :=
  if wNfTopH.toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat then emNfOvf m
  else
    let r := acKerNf m (ExecFloat.Binary.mul a (d64 wNfHalf) m)
    emNfSqH m r.1 r.2.1 r.2.2

/-- The program on `a = |x|` (variable 0). -/
def shNfHugeIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "a >= 690: e^-a does not count; (e^(a/2))^2/2.") <|
  .ite (.ult (.word wNfTopH) (.bits64 (v# 0))) emNfOvfIR
    (.let_ "h" (.mul64 (v# 0) (.f64 wNfHalf))
      (.unpack (names := ["th", "fl", "sb"]) acKerNfIR emNfSqHIR))

theorem shNfHugeIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : shNfHugeIR.evalM m pool (.cons a ρ) = shNfHuge m a := by
  unfold shNfHugeIR shNfHuge d64
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acKerNfIR_evalM, emNfOvfIR_evalM,
    emNfSqHIR_evalM, decide_eq_true_eq]

/-- The word of `2^-26`. Below it, 1 is faithful. -/
def wChTiny : BitVec 64 := 0x3e50000000000000#64

private theorem chNf_middle (w : BitVec 64) :
    (w - wChTiny).toNat < (wExpAny - wChTiny).toNat ↔
      wChTiny.toNat ≤ w.toNat ∧ w.toNat < wExpAny.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub, show wChTiny.toNat = 0x3e50000000000000 from rfl,
    show wExpAny.toNat = 0x4085900000000000 from rfl]
  have := w.isLt
  omega

/-- At either end a single product suffices. It raises overflow only at the upper end. -/
def chNfLimitIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Below 2^-26, 1 <= cosh x < 1 + 2^-52. On overflow raise the flag and give +inf.") <|
  .let_ "b" (.ite (.ult (.bits64 (v# 0)) (.word wChTiny)) (.f64 wNfOne) (.f64 wNfHuge))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
    (.ite (.ult (.word wNfMax) (.bits64 (v# 0))) (.ofBits64 (.word wNfInf)) (v# 0)))

private theorem chNfLimitIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : chNfLimitIR.evalM m pool (.cons a ρ) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < wChTiny.toNat then
        d64 wNfOne else emNfOvf m := by
  unfold chNfLimitIR emNfOvf d64
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < wChTiny.toNat
  · simp only [h, ↓reduceIte]
    cases m <;> decide +kernel
  · simp only [h, ↓reduceIte]

private theorem chNf_upper (w : BitVec 64) :
    (w - wExpAny).toNat < (wNfTopH + 1 - wExpAny).toNat ↔
      wExpAny.toNat ≤ w.toNat ∧ ¬wNfTopH.toNat < w.toNat := by
  rw [BitVec.toNat_sub, show (wNfTopH + 1 - wExpAny).toNat = 0xa3ce8fb9f87e from rfl,
    show wExpAny.toNat = 0x4085900000000000 from rfl, show wNfTopH.toNat = 0x408633ce8fb9f87d from rfl]
  have := w.isLt
  omega

/-- `cosh` on every finite `x`. -/
noncomputable def chNfAll (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  let u := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (chNfAbs x))
  if u.toNat < wChTiny.toNat then d64 wNfOne
  else if u.toNat < wExpAny.toNat then
    chNfMain T m (chNfAbs x)
  else shNfHuge m (chNfAbs x)

/-- The program on `x` (variable 0). -/
def chNfIR (T : List (BitVec 64)) : Exp [.f64] .f64 :=
  .note (.rem "cosh x = (e^a + e^-a)/2, a = |x|.") <|
  .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.note (.rem "One unsigned test for 2^-26 <= a < 690.") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wChTiny)) (.word (wExpAny - wChTiny))) true)
  (.unpack (ts := [.f64, .f64]) (names := ["t1", "q1"])
    (.call (ps := [.f64]) (params := ["x"]) "cosh_any_nf_exp" .hot (chNfTQIR T) (.tcons (v# 0) .tnil))
  (.unpack (ts := [.f64, .f64]) (names := ["t2", "q2"])
    (.call (ps := [.f64]) (params := ["x"]) "cosh_any_nf_exp" .hot (chNfTQIR T)
      (.tcons (.neg64 (v# 2)) .tnil))
  (.let_ "A" (.add64 (.mul64 (v# 3) (v# 2)) (.mul64 (v# 1) (v# 0)))
  (.note (.rem "The two ordered, for Fast2Sum (their words order as they do).") <|
    .let_ "lt" (.ult (.bits64 (v# 4)) (.bits64 (v# 2)))
  (.let_ "hi" (.ite (v# 0) (v# 3) (v# 5))
  (.let_ "lo" (.ite (v# 1) (v# 6) (v# 4))
  (.let_ "s" (.add64 (v# 1) (v# 0))
  (.let_ "l" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (v# 4))
  (.let_ "y" (.mul64 fixDDIR (.f64 wNfHalf))
  (.note (.rem "cosh x >= 1: without this, rounding down could give the number below 1.") <|
    .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wNfOne))) (.f64 wNfOne) (v# 0)))))))))))
    (.note (.rem "Use the scaled square from 690 up to the overflow threshold.") <|
      .ite (.ult (.isub (.bits64 (v# 0)) (.word wExpAny)) (.word (wNfTopH + 1 - wExpAny)))
        (.let_ "h" (.mul64 (v# 0) (.f64 wNfHalf))
          (.unpack (names := ["th", "fl", "sb"]) acKerNfIR emNfSqHIR))
        chNfLimitIR))

/-- The program, named `name`. -/
def chNfFn (T : List (BitVec 64)) (name : String) : Fn1D := ⟨name, chNfIR T⟩

set_option maxHeartbeats 600000 in
theorem chNfFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (chNfFn T name).runM m x = chNfAll T m x := by
  unfold chNfFn Fn1D.runM chNfIR chNfAll chNfMain chNfEnd chNfClamp chNfLt chNfAbs
  have h1 : ExecFloat.Binary.toNatBits (d64 wNfOne) = wNfOne := by decide +kernel
  rw [h1]
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, chNfTQIR_evalM, fixDDIR_evalM,
    chNfLimitIR_evalM, acKerNfIR_evalM, emNfSqHIR_evalM, shNfHuge, d64, Bool.cond_eq_ite,
    decide_eq_true_eq, chNf_middle, chNf_upper]
  have h : wChTiny.toNat ≤ wExpAny.toNat := by decide +kernel
  split_ifs <;> first | omega | rfl

end Mathri.Sinh
