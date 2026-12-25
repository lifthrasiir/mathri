/-
The correctly rounded binary64 `cosh` as a MathriIR program, and its Lean model: the shell of
`p0` (`Mathri.Sinh.coshG`) with one more branch for tiny inputs,

    ax < 0x3e50000000000000 (|x| < 2^-26)   → 1
    ax < 0x403a000000000000 (|x| < 26)      → the middle path on a = |x|
    ax < 0x408633ce8fb9f87e                 → the big path on a
    ax ≤ 0x7ff0000000000000                 → +∞
    otherwise                               → NaN

and the accurate path (`chAccCall`, the cold C function `cosh_accurate`), which the fast paths
(`Mathri.Sinh.F64.CR.FastFn`) call on the word of `a`.
-/
module

public import Mathri.Sinh.F64.Fn
public import Mathri.Sinh.F64.CR.LinCall

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `2^-26`: below it, `1`. -/
def wTinyCh64 : BitVec 64 := 0x3e50000000000000#64

/-- The whole function around the paths on `a = |x|`. -/
def coshCRG (mid big : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wTinyCh64.toNat
  then d64 wOne64 else coshG mid big x

/-- The program around the paths (on `a` on top of `[ax, ux, x]`), as `coshCRG`. -/
def coshCRIRG (mid big : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Correctly rounded cosh. ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "|x| < 2^-26: cosh x rounds to 1") <|
  .ite (.ult (.var .zero) (.word wTinyCh64)) (.f64 wOne64)
  (.note (.rem "|x| < 26: middle path; up to overflow: big path; else infinity or NaN") <|
  .ite (.ult (.var .zero) (.word wMidCh64)) (.let_ "a" (.ofBits64 (.var .zero)) mid)
    (.ite (.ult (.var .zero) (.word wHiCh64)) (.let_ "a" (.ofBits64 (.var .zero)) big)
      (.ite (.ult (.var .zero) (.word wInf1))
        -- overflow unless x is infinite: x·2^1000, or its square,
        -- overflows for a finite |x| > 709
        (.flag .overflow (.mul64 (.var (.succ (.succ .zero))) (.f64 0x7e70000000000000))
          (.ofBits64 (.word 0x7ff0000000000000#64)))
        (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem coshCRIRG_eval {mid big : Exp [.f64, .u64, .u64, .f64] .f64}
    {midF bigF : Binary64 → Binary64}
    (hm : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      mid.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = midF a)
    (hb : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      big.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = bigF a) (x : Binary64) :
    (coshCRIRG mid big).eval (.cons x .nil) = coshCRG midF bigF x := by
  unfold coshCRIRG coshCRG coshG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hm, hb]

/-! ## The accurate path as a path -/

/-- The accurate path, as a function of the word. -/
def chAccF (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (chAccCall I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem chAccCall_ir (I : ℕ) (D : A64Data) : AccIR (chAccCall I D) (chAccF I D) := by
  intro Γ ρ w
  simp only [chAccF, chAccCall, call_top]

/-- The accurate path on the word of `a`, as the fast paths call it. -/
def chAccPathF (I : ℕ) (D : A64Data) (a : Binary64) : Binary64 :=
  chAccF I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))

end Mathri.Sinh
