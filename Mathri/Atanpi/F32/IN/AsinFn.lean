/-
`mathri_asinpif_in` (docs/asinpif.md): the strict enclosure of `asinpi x = arcsin(x)/π` in every
rounding mode, as a MathriIR program and its Lean model. It runs the kernel of `mathri_asinpif_cr`
(`Mathri.Atanpi.aspKerM`) with its exceptions, and takes the binary32 ends of the result
(`Mathri.F32.cpTail2IR`):

    ux = bits(x), ax = ux & 0x7fffffff
    4 ≤ ax < 0x3f800000                         the ends of the signed kernel (or listed binary64)
    1 ≤ ax ≤ 3                                  [+0, 2^-149] for x > 0, [-2^-149, -0] for x < 0
    ax = 0                                      [x, x]
    ax = 0x3f800000 (x = ±1)                    [±1/2, ±1/2]
    otherwise (|x| > 1, ±∞, NaN)                [NaN, NaN]

`asinpi x` is below `2^-149` for the words `1`, `2`, `3` and at least `2^-149` from word `4` on,
where the cell axiom of `mathri_asinpif_cr` applies.
-/
module

public import Mathri.Atanpi.F32.IN.Fn
public import Mathri.Atanpi.F32.CR.AsinFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR wordOf)

/-- `mathri_asinpif_in` in the mode `m`. -/
noncomputable def aspInF (m : Mode) (W : ACPWords) (E : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 4#32).toNat < (0x3f7ffffc#32).toNat then
    F32.cpTail2FM m E ux (aspKerM m W ux)
  else if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (3#32).toNat then atpTinyF ux
  else if (ux &&& 0x7fffffff#32) = 0#32 then (x, x, ())
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then atpPmF ux 0x3f000000#32 0xbf000000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR of `mathri_asinpif_in`. -/
def aspInIR (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "ux" (.note (.rem "Ends of asin(x)/pi.") (.bits (v# 0)))
  (.note (.rem "From word 4 on, up to 1: the ends of the signed kernel value.") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 4#32)) (.word 0x3f7ffffc#32))
    (F32.cpTail2IR H E (acpSgnIR (aspAbsIR W)))
    (.note (.rem "Words 1..3: below 2^-149. Zeros give themselves; +-1 give +-1/2; else NaN.") <|
      .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 3#32)) atpTinyIR
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (.tcons (v# 1) (.tcons (v# 1) .tnil))
        (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
          (atpPmIR 0x3f000000#32 0xbf000000#32)
          (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

/-- The program. -/
def aspInFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, aspInIR W E H⟩

theorem aspInFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (aspInFn W E H name).runM m x = ((aspInF m W E x).1, (aspInF m W E x).2.1) := by
  unfold aspInFn Fn1I.runM aspInIR aspInF aspKerM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.cpTail2IR_evalM m hok, aspAbsIR_evalM,
    acpSgnIR_evalM', atpPmIR, atpPmF, atpTinyIR, atpTinyF, endsWIR, endsW]

end Mathri.Atanpi
