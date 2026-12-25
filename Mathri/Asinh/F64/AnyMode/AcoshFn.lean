/-
The binary64 `acosh` program of every rounding mode (`Mathri.Asinh.acmFn`), with FMA, as a
MathriIR program and its Lean model, every operation rounding in the caller's mode `m`. It runs on
`|x| < 2^25`, which the C entry checks before it (`Mathri.AltMode64`). On the word `ux` of `x`:

    ux < 0x3ff0000000000000 (+0 ≤ x < 1)            → NaN
    ux = 0x3ff0000000000000 (x = 1)                  → +0
    ux < 0x4180000000000000 (1 < x < 2^25)          → lnAddM(th, tl/th)   th + tl ≈ x + √(x² - 1)
    otherwise (negative x, -0)                       → NaN

The steps are `acosh_p0`'s (`Mathri.Asinh.acosh64F`) on `p0`'s IR for the reduction
(`Mathri.Asinh.acoshTIR`) and the quotient `tl/th` (`Mathri.Asinh.lnDDIR`), with `log`'s last sum
replaced by the correction `Mathri.F64.fixDD` (`Mathri.Asinh.lnAddM`).
-/
module

public import Mathri.Asinh.F64.AnyMode.LnAdd
public import Mathri.Asinh.F64.AcoshRed
public import Mathri.Asinh.F64.Fn
public import Mathri.Asinh.F64.Kernel
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `p + v` as `(sh, sl)` in the mode `m`, by Fast2Sum with the larger term first. -/
noncomputable def acmTwo (m : Mode) (p v : Binary64) : Binary64 × Binary64 :=
  let bg := if p < v then v else p
  let sm := if p < v then p else v
  let sh := ExecFloat.Binary.add bg sm m
  (sh, ExecFloat.Binary.sub sm (ExecFloat.Binary.sub sh bg m) m)

/-- `√(x² - 1)` as `(r, rl)` in the mode `m`. -/
noncomputable def acmR (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let u := ExecFloat.Binary.sub x (d64 wOne64) m
  let a2h := ExecFloat.Binary.mul u u m
  let a2l := ExecFloat.Binary.fma u u (-a2h) m
  let s := acmTwo m a2h (ExecFloat.Binary.add u u m)
  let r := ExecFloat.Binary.sqrt s.1 m
  (r, ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m)

/-- `x + √(x² - 1)` as `(th, tl)` in the mode `m`. -/
noncomputable def acmT (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let th := ExecFloat.Binary.add x (acmR m x).1 m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub (acmR m x).1 (ExecFloat.Binary.sub th x m) m)
    (acmR m x).2 m)

/-- `acosh x` in the mode `m`, for a finite `1 < x < 2^25`. -/
noncomputable def acmK (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  lnAddM m W (acmT m x).1 (ExecFloat.Binary.div (acmT m x).2 (acmT m x).1 m)

/-- `acosh` in the mode `m`, on `|x| < 2^25`. -/
noncomputable def acmF (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < 0x3ff0000000000001 then
    if (F64.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000 else d64 0
  else if (F64.bits64 x).toNat < wBig.toNat then acmK m W x
  else d64 0x7ff8000000000000

/-! ## The program -/

/-- The program on `x`. -/
def acmIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "\nacosh in the caller's rounding mode, for |x| < 2^25: below 1 is NaN, 1 is +0,") <|
  .note (.rem "else log(th + tl), th + tl ~ x + sqrt(x^2 - 1)") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) (.f64 0))
    (.ite (.ult (v# 0) (.word wBig))
      -- [x, ux, x]
      (.let_ "x" (v# 1) (.unpack (names := ["tl", "th"]) (acoshTIR false) (lnDDIR (lnAddMIR W))))
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- The program, named `name`. -/
def acmFn (W : L64Words) (name : String) : Fn1D := ⟨name, acmIR W⟩

theorem acmFn_runM (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (acmFn W name).runM m x = acmF m W x := by
  unfold acmFn acmF acmK acmT acmR acmTwo Fn1D.runM acmIR acoshTIR lnDDIR fmsNIR resNIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, lnAddMIR_evalM, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte]
  rfl

end Mathri.Asinh
