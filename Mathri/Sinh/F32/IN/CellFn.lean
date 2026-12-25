/-
`sinhf_in`, `coshf_in` and `tanhf_in` on the kernels of the CellPoly `sinhf_cr`, `coshf_cr` and
`tanhf_cr` (`Mathri.Sinh.F32.CR.CellPoly.Fn`), in every rounding mode, as MathriIR programs and
their Lean models (`hcpInF`). With `ux` the word of `x` and `ax = ux & 0x7fffffff`:

    ax < 2^-12           sinh: [x, x⁺] for x > 0 (`tinyAboveF`), tanh: [x⁻, x] (`tinyBelowF`),
                         cosh: [1, 1] at ±0, [1, 1⁺] elsewhere
    ax below the limit   the ends of the signed kernel's binary64 `y`, or of the one listed for
                         `ux` (`Mathri.F32.cpTail2FM`)
    ax finite            sinh: [largest finite, +∞] (negated and swapped for x < 0),
                         cosh: [largest finite, +∞], tanh: [1⁻, 1] (negated and swapped)
    ±∞                   sinh: [x, x], cosh: [+∞, +∞], tanh: [±1, ±1];  NaN: [NaN, NaN]
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Fn
public import Mathri.F32.EndsSel
public import Mathri.F32.InShell
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tinyBelowF tinyBelowIR tinyAboveF tinyAboveIR)

/-! ## The Lean models -/

/-- The ends past the limit of an odd function, on `ux`: below `+∞` the ends `[lo, hi]` for
`x > 0`, negated and swapped for `x < 0`; `inf` with the sign of `x` at `±∞`; NaN for NaN. -/
def hcpInSgnBigF (lo hi inf : BitVec 32) (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux.toNat < (0x80000000#32).toNat then endsW lo hi
    else endsW (hi ^^^ 0x80000000#32) (lo ^^^ 0x80000000#32)
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then
    endsW (inf ^^^ (ux &&& 0x80000000#32)) (inf ^^^ (ux &&& 0x80000000#32))
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The ends past the limit of the even `cosh`. -/
def hcpInEvenBigF (ux : BitVec 32) : Ends32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then endsW 0x7f7fffff#32 0x7f800000#32
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The tiny ends. -/
def hcpInTinyF : HKind → BitVec 32 → Ends32
  | .sinh, ux => tinyAboveF ux
  | .cosh, ux =>
    if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then endsW 0x3f800000#32 0x3f800000#32
    else endsW 0x3f800000#32 0x3f800001#32
  | .tanh, ux => tinyBelowF ux

/-- The ends from the limit up. -/
def hcpInBigF : HKind → BitVec 32 → Ends32
  | .sinh => hcpInSgnBigF 0x7f7fffff#32 0x7f800000#32 0x7f800000#32
  | .cosh => hcpInEvenBigF
  | .tanh => hcpInSgnBigF 0x3f7fffff#32 0x3f800000#32 0x3f800000#32

/-- **The model of the interval program** in the mode `m`. -/
noncomputable def hcpInF (m : Mode) (W : HCPWords) (kind : HKind) (E : List (Nat × Nat))
    (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wHTiny).toNat then hcpInTinyF kind ux
  else if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 (hcpLim kind)).toNat then
    F32.cpTail2FM m E ux (hcpKerM m W kind ux)
  else hcpInBigF kind ux

/-! ## The MathriIR -/

/-- `hcpInSgnBigF`, in the context `[ux, x]`. -/
def hcpInSgnBigIR (lo hi inf : BitVec 32) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The ends (lo, hi) for finite x, mirrored for negative x; an infinity is exact, NaN \
      gives NaN.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR lo hi)
      (endsWIR (hi ^^^ 0x80000000#32) (lo ^^^ 0x80000000#32)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.let_ "inf" (.xor (.word inf) (.and (v# 0) (.word 0x80000000#32)))
        (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil)))
      (endsWIR 0x7fc00000#32 0x7fc00000#32))

/-- `hcpInEvenBigF`, in the context `[ux, x]`. -/
def hcpInEvenBigIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "cosh: (max float, inf) for finite x, +inf exactly for infinity, NaN for NaN.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (endsWIR 0x7f7fffff#32 0x7f800000#32)
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (endsWIR 0x7f800000#32 0x7f800000#32) (endsWIR 0x7fc00000#32 0x7fc00000#32))

/-- `hcpInTinyF`, in the context `[ax, ux, x]`. -/
def hcpInTinyIR : HKind → Exp [.u32, .u32, .f32] (.tup [.f32, .f32])
  | .sinh => tinyAboveIR
  | .cosh =>
    .ite (.ult (v# 0) (.word 1#32)) (endsWIR 0x3f800000#32 0x3f800000#32)
      (endsWIR 0x3f800000#32 0x3f800001#32)
  | .tanh => tinyBelowIR

/-- `hcpInBigF`, in the context `[ux, x]`. -/
def hcpInBigIR : HKind → Exp [.u32, .f32] (.tup [.f32, .f32])
  | .sinh => hcpInSgnBigIR 0x7f7fffff#32 0x7f800000#32 0x7f800000#32
  | .cosh => hcpInEvenBigIR
  | .tanh => hcpInSgnBigIR 0x3f7fffff#32 0x3f800000#32 0x3f800000#32

/-- The MathriIR of the interval program. -/
def hcpInIR (W : HCPWords) (kind : HKind) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Interval version: the two floats (lower, upper) around the exact value.") <|
    .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wHTiny)))
    (.note (.rem "|x| < 2^-12: the ends follow from x alone.")
      (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (hcpInTinyIR kind)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 (hcpLim kind))))
      (.note (.rem "\nKernel in binary64, then both ends from its value; listed inputs are \
          handled apart.")
      (F32.cpTail2IR H E (hcpKerIR W kind))) (.note (.rem "\nFrom the limit up, infinity and NaN.")
      (hcpInBigIR kind))))

/-- The interval program. -/
def hcpInFn (W : HCPWords) (kind : HKind) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  ⟨name, hcpInIR W kind E H⟩

/-! ## The program is the model -/

private theorem hcpKerIR_evalM' (m : Mode) (W : HCPWords) (kind : HKind) (ux : BitVec 32)
    (x : Binary32) :
    (hcpKerIR W kind).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      hcpKerM m W kind ux := by
  cases kind <;> cases hW : W.fma <;>
  · simp only [hcpKerIR, hcpCoreIR, hcpFinIR, hcpPolyIR, hcpKerM, hcpRedM, hcpCoreM, hcpFinM,
      hcpPolyM, hcpPolyFM, hcpPolyNM, hW, Bool.false_eq_true, ite_true, ite_false, Exp.evalM,
      Env.get]
    rfl

private theorem cpTailIR_evalM2 (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) (k : Exp [.u32, .f32] .f64) (ux : BitVec 32)
    (x : Binary32) :
    (F32.cpTail2IR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      F32.cpTail2FM m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact F32.cpTail2IR_evalM m hok k ux (.cons x .nil)

/-- **The interval program in the mode `m` is the model.** -/
theorem hcpInFn_runM (m : Mode) (W : HCPWords) (kind : HKind) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (hcpInFn W kind E H name).runM m x = ((hcpInF m W kind E x).1, (hcpInF m W kind E x).2.1) := by
  unfold hcpInFn Fn1I.runM hcpInIR hcpInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTailIR_evalM2 m hok, hcpKerIR_evalM']
  cases kind <;>
  · simp only [hcpInTinyIR, hcpInTinyF, hcpInBigIR, hcpInBigF, hcpInSgnBigIR, hcpInSgnBigF,
      hcpInEvenBigIR, hcpInEvenBigF, tinyAboveIR, tinyAboveF, tinyBelowIR, tinyBelowF, endsWIR,
      endsW, Exp.evalM, Env.get, decide_eq_true_eq]

end Mathri.Sinh
