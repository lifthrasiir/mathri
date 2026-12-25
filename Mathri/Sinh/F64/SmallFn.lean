/-
A path for small arguments, `2^-27 ≤ |x| < 1/16`, in front of which the `sinh` and `tanh` programs on
tables leave them: the polynomials of `mathri_sinh_cr` and `mathri_tanh_cr` (`Mathri.Sinh.shPolyCRF`,
`thPolyCRF`) on the signed `x`, `x + n ≈ f(x)` with `|n| ≤ 0.35·|x|³`.

    if the table's range:  main(x)
    else if 2^-27 ≤ |x| < 1/16:  x + n                  (`…_p0` and below)
                                 the neighbour test on x + (n ∓ w)        (`…_in`)
    else slow(x)                       itself x below 2^-27 (`tinyFn`; `tanhTailFn`, with ±1 from 20),
                                       then the earlier program

A vector gives each arm a constant for the lanes it does not answer (`maskShellIR`).

`main` is a whole program that tests its range again, which the C compiler sees; so nothing of its
proof is repeated here.
-/
module

public import Mathri.IR.Rename
public import Mathri.Promise.Far
public import Mathri.F64.EndsSIR
public import Mathri.F64.NbrIR
public import Mathri.F64.Word
public import Mathri.Sinh.F64.CR.SinhFastFn
public import Mathri.Sinh.F64.CR.TanhFastPoly
public import Mathri.Exp2.F64.CR.QuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word of `2^-27`. -/
def wSmallLo : BitVec 64 := 0x3e40000000000000#64
/-- The word of `1/16`. -/
def wSmallHi : BitVec 64 := 0x3fb0000000000000#64
/-- `53·2^52 + δ·2^53` for `δ = 16/512`. -/
def wNbrS : BitVec 64 := 0x0351000000000000#64

/-! ## The polynomials -/

/-- `n` for `sinh`. -/
def shSmallF (x : Binary64) : Binary64 :=
  let z := x * x
  x * z * (d64 wS3d + z * (d64 wS5d + z * (d64 wS7d + z * d64 wS9d)))

/-- `n` for `tanh`. -/
def thSmallF (x : Binary64) : Binary64 :=
  let z := x * x
  let h13 := ExecFloat.Binary.fma z (d64 wTC15) (d64 wTC13)
  let h11 := ExecFloat.Binary.fma z h13 (d64 wTC11)
  let h9 := ExecFloat.Binary.fma z h11 (d64 wTC9)
  let h7 := ExecFloat.Binary.fma z h9 (d64 wTC7)
  let h5 := ExecFloat.Binary.fma z h7 (d64 wTC5)
  let h3 := ExecFloat.Binary.fma z h5 (d64 wTC3)
  x * (z * h3)

/-- `n` for `tanh` without FMA. -/
def thSmallNF (x : Binary64) : Binary64 :=
  let z := x * x
  x * (z * (z * (z * (z * (z * (z * (z * d64 wTC15 + d64 wTC13) + d64 wTC11) + d64 wTC9) + d64 wTC7) +
    d64 wTC5) + d64 wTC3))

/-- The polynomials: that of `sinh`, which needs no FMA, and that of `tanh` with and without. -/
inductive SmallP
  | sinh
  | tanh
  | tanhN

/-- `n` of one of them, then `k` on `[n, z, x]`. -/
def smallIR (p : SmallP) {τ : Ty} (k : Exp [.f64, .f64, .f64] τ) : Exp [.f64] τ :=
  -- z: [z, x]
  .note (.rem "|x| < 1/16: f(x) ~ x + n, n = x z q(z), z = x^2, q from the Taylor series") <|
  .let_ "z" (.mul64 (v# 0) (v# 0))
  -- n: [n, z, x]
  (.let_ "n" (match p with
    | .sinh => .mul64 (.mul64 (v# 1) (v# 0)) (.add64 (.f64 wS3d) (.mul64 (v# 0) (.add64 (.f64 wS5d)
        (.mul64 (v# 0) (.add64 (.f64 wS7d) (.mul64 (v# 0) (.f64 wS9d)))))))
    | .tanh => .mul64 (v# 1) (.mul64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wTC15) (.f64 wTC13)) (.f64 wTC11)) (.f64 wTC9))
          (.f64 wTC7)) (.f64 wTC5)) (.f64 wTC3)))
    | .tanhN => .mul64 (v# 1) (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64
        (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wTC15))
          (.f64 wTC13))) (.f64 wTC11))) (.f64 wTC9))) (.f64 wTC7))) (.f64 wTC5))) (.f64 wTC3))))
    k)

/-- `n`. -/
def smallN (p : SmallP) (x : Binary64) : Binary64 :=
  match p with
  | .sinh => shSmallF x
  | .tanh => thSmallF x
  | .tanhN => thSmallNF x

/-! ## The programs -/

/-- `x` below `2^-27`, `slow` elsewhere: what the programs below take for their `slow`. -/
def tinyFn (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wSmallLo))
    (.flag .underflow (v# 0) (v# 0)) (slow.far slowName (v# 0))⟩

/-- The same for an interval program: `x` and its neighbour away from 0, on the side of `sinh`. -/
def tinyInFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wSmallLo))
    (.note (.rem "|x| < 2^-27: the value lies just beyond x, away from 0") <|
      .let_ "c" (v# 0) (.let_ "e" (.bits64 (v# 0)) endsSIR)) (slow.far slowName (v# 0))⟩

/-- The test of `tinyFn`. -/
def tinyShellF {α : Type} (tiny slow : Binary64 → α) (x : Binary64) : α :=
  if (absW x).toNat < wSmallLo.toNat then tiny x else slow x

theorem tinyFn_run (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (tinyFn slow slowName name).run x = tinyShellF (fun x => x) slow.run x := by
  unfold tinyFn tinyShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem tinyInFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (tinyInFn slow slowName name).run x = tinyShellF (fun x =>
      endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))) slow.run x := by
  unfold tinyInFn tinyShellF Fn1DI.run
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> first | (rw [endsSIR_eval]) | rfl

/-- `quickShellIR` with `c` in place of `x` on the lanes `fast` does not answer. The value is the same
(`maskShellIR_eval`), but a vector no longer multiplies the subnormal numbers and squares of tiny ones
of its other lanes, which x86 hands to microcode. In scalar code the choice disappears. -/
def maskShellIR {τ : Ty} (lo hi : BitVec 64) (c : Nat) (fast slow : Exp [.f64] τ) : Exp [.f64] τ :=
  quickShellIR lo hi
    (.note (.rem "a harmless argument on the lanes another path answers") <|
    .let_ "xm" (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (.word (hi - lo))) (v# 0) (.f64 c)) (fast.rename (Ren.ext Var.succ))) slow

theorem maskShellIR_eval {τ : Ty} (lo hi : BitVec 64) (c : Nat) (fast slow : Exp [.f64] τ)
    (x : Binary64) :
    (maskShellIR lo hi c fast slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      quickShellF lo hi (fun x => fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))
        (fun x => slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) x := by
  unfold maskShellIR quickShellIR quickShellF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs with h
  · exact Exp.rename_evalP _ fast (Ren.ext Var.succ) (.cons x .nil) _ (by
      intro t v
      rcases v with _ | v
      · rfl
      · exact nomatch v)
  · rfl

/-- `1`, in the range of every `main`. -/
def wMaskM : Nat := 0x3ff0000000000000
/-- `2^-5`, in the range of the polynomials. -/
def wMaskS : Nat := 0x3fa0000000000000

/-- `main` on `lo ≤ |x| < hi`, the polynomial below, `slow` elsewhere. -/
def smallFn (p : SmallP) (lo hi : BitVec 64) (main slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, maskShellIR lo hi wMaskM main.body (maskShellIR wSmallLo wSmallHi wMaskS
    (smallIR p (.add64 (v# 2) (v# 0))) slow.body)⟩

/-- The same for an interval program. -/
def smallInFn (p : SmallP) (lo hi : BitVec 64) (main slow : Fn1DI) (slowName name : String) :
    Fn1DI :=
  ⟨name, maskShellIR lo hi wMaskM main.body (maskShellIR wSmallLo wSmallHi wMaskS
    (smallIR p (nbrABIR wNbrS (.succ (.succ .zero)) (.succ (.succ .zero)) .zero
      (slow.cold slowName (v# 5)))) slow.body)⟩

theorem smallFn_run (p : SmallP) (lo hi : BitVec 64) (main slow : Fn1D) (name : String)
    (x : Binary64) : (smallFn p lo hi main slow name).run x =
      quickShellF lo hi main.run
        (quickShellF wSmallLo wSmallHi (fun x => x + smallN p x) slow.run) x := by
  unfold smallFn Fn1D.run Exp.eval
  rw [maskShellIR_eval, funext (maskShellIR_eval wSmallLo wSmallHi wMaskS _ slow.body)]
  unfold smallIR smallN
  cases p <;> rfl

theorem smallInFn_run (p : SmallP) (lo hi : BitVec 64) (main slow : Fn1DI) (slowName name : String)
    (x : Binary64) : (smallInFn p lo hi main slow slowName name).run x =
      quickShellF lo hi main.run (quickShellF wSmallLo wSmallHi
        (fun x => nbrSelS (nbrAB wNbrS x x (smallN p x)) (slow.run x)) slow.run) x := by
  have e : (fun x : Binary64 => (smallIR p (nbrABIR wNbrS (.succ (.succ .zero)) (.succ (.succ .zero))
      .zero (slow.cold slowName (v# 5)))).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil)) = fun x => ((nbrSelS (nbrAB wNbrS x x (smallN p x)) (slow.run x)).1,
          (nbrSelS (nbrAB wNbrS x x (smallN p x)) (slow.run x)).2, ()) := by
    funext x
    unfold smallIR smallN
    cases p <;> simp only [Exp.evalP] <;>
      (rw [nbrABIR_eval (z := slow.run x) wNbrS _ _ _ _ (fun a b c => rfl)]; rfl)
  unfold smallInFn Fn1DI.run
  dsimp only
  unfold Exp.eval
  rw [maskShellIR_eval, funext (maskShellIR_eval wSmallLo wSmallHi wMaskS _ slow.body), e]
  unfold quickShellF
  split_ifs <;> rfl

end Mathri.Sinh
