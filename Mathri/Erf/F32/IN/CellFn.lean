/-
`mathri_erff_in` on the kernel of `mathri_erff_cr` (`Mathri.Erf.erfSgnG`), in every rounding mode,
as a MathriIR program and its Lean model, for any Horner scheme `HM` (`Mathri.Exp10m1.hornerM`
without FMA, `hornerFM` with):

    ux = bits(x); ax = ux & 0x7fffffff
    ax = 0                  [x, x]
    ax < 0x1.f64p1          the ends of the signed kernel's binary64, or of the binary64 listed
                            for the word `ux` among the exceptions of the `_cr` program
                            (`Mathri.F32.cpTail2FM`)
    ax < +∞                 [1 - 2^-24, 1] for x > 0, [-1, -(1 - 2^-24)] for x < 0
    +∞, -∞                  [1, 1], [-1, -1]
    NaN                     [NaN, NaN]
-/
module

public import Mathri.Erf.F32.Fn
public import Mathri.Erf.F32.FmaFn
public import Mathri.F32.EndsSel
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR cpTail2FM cpTail2IR cpTail2IR_evalM)

/-- The model of `mathri_erff_in` in the mode `m`, for the Horner scheme `HM`. -/
def erfInG (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wBig).toNat then
      if ux &&& 0x7fffffff#32 = 0#32 then (x, x, ())
      else cpTail2FM m X ux (erfSgnG HM m W ux)
    else if ux.toNat < (0x80000000#32).toNat then endsW 0x3f7fffff#32 0x3f800000#32
    else endsW 0xbf800000#32 0xbf7fffff#32
  else
    if ux = 0x7f800000#32 then endsW 0x3f800000#32 0x3f800000#32
    else if ux = 0xff800000#32 then endsW 0xbf800000#32 0xbf800000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_erff_in` around the signed kernel `sgn` (in the context `[ux, x]`). -/
def erfInIR (X : List (Nat × Nat)) (H : ExHash) (sgn : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem
      "Enclosure [lo, hi] of erf(x). +-0 give [x, x]; below 0x1.f64p1 the ends come from \
          the\nkernel; above, erf x lies between 1 - 2^-24 and 1 in magnitude. NaN gives [NaN, \
          NaN].") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wBig)))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (.tcons (v# 1) (.tcons (v# 1) .tnil))
        (cpTail2IR H X sgn))
      (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x3f7fffff#32 0x3f800000#32)
        (endsWIR 0xbf800000#32 0xbf7fffff#32)))
    (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0xbf800000#32 0xbf800000#32)
        (endsWIR 0x7fc00000#32 0x7fc00000#32))))

/-- The program. -/
def erfInFn (X : List (Nat × Nat)) (H : ExHash) (sgn : Exp [.u32, .f32] .f64) (name : String) :
    Fn1I :=
  ⟨name, erfInIR X H sgn⟩

/-- **The program in the mode `m` is the model**, when `sgn` evaluates to the signed kernel. -/
theorem erfInFn_runM (m : Mode) (HM : Mode → Binary64 → List Nat → Binary64) (W : ErfWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true)
    {sgn : Exp [.u32, .f32] .f64}
    (hs : ∀ (ux : BitVec 32) (x : Binary32),
      sgn.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        erfSgnG HM m W ux)
    (name : String) (x : Binary32) :
    (erfInFn X H sgn name).runM m x = ((erfInG HM m W X x).1, (erfInG HM m W X x).2.1) := by
  unfold erfInFn Fn1I.runM erfInIR erfInG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTail2IR_evalM m hok, hs, endsWIR, endsW]

/-- `mathri_erff_in` without FMA. -/
def erfInNfFn (W : ErfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  erfInFn X H (erfSgnIR W) name

/-- `mathri_erff_in` with FMA. -/
def erfInFmaFn (W : ErfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  erfInFn X H (erfSgnFIR W) name

end Mathri.Erf
