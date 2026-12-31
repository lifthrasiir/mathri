/-
The binary64 `asinh` program of every rounding mode (`Mathri.Asinh.asmFn`), with FMA, as a
MathriIR program and its Lean model, every operation rounding in the caller's mode `m`. It runs on
`|x| < 2^25`, which the C entry checks before it (`Mathri.AltMode64`). With `a = |x|`:

    a < 2^-26          x                                       within 2^-53·|x| of asinh x
    otherwise          (th, tl) ≈ a + √(1 + a²): `asinh_p0`'s reduction (`Mathri.Asinh.asinhT`)
                       lnAddM(th, tl/th)                       (`Mathri.Asinh.lnAddM`)

then the sign of `x` (`Mathri.F64.a64Sgn`). The steps are `asinh_p0`'s (`Mathri.Asinh.asinh64F`)
on `p0`'s IR for the reduction (`Mathri.Asinh.asinhTIR`) and the quotient `tl/th`
(`Mathri.Asinh.lnDDIR`), with `log`'s last sum replaced by the correction `Mathri.F64.fixDD`.
-/
module

public import Mathri.Asinh.F64.AnyMode.LnAdd
public import Mathri.Asinh.F64.Red
public import Mathri.Asinh.F64.Kernel
public import Mathri.IR.Mode64
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `1 + p` as `(sh, sl)` in the mode `m`, by Fast2Sum with the larger term first. -/
noncomputable def asmOne (m : Mode) (p : Binary64) : Binary64 × Binary64 :=
  let bg := if p < d64 wOne64 then d64 wOne64 else p
  let sm := if p < d64 wOne64 then p else d64 wOne64
  let sh := ExecFloat.Binary.add bg sm m
  (sh, ExecFloat.Binary.sub sm (ExecFloat.Binary.sub sh bg m) m)

/-- `a + √(1 + a²)` as `(th, tl)` in the mode `m`. -/
noncomputable def asmT (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let a2h := ExecFloat.Binary.mul a a m
  let a2l := ExecFloat.Binary.fma a a (-a2h) m
  let s := asmOne m a2h
  let r := ExecFloat.Binary.sqrt s.1 m
  let rl := ExecFloat.Binary.div
    (ExecFloat.Binary.add (ExecFloat.Binary.fma (-r) r s.1 m) (ExecFloat.Binary.add s.2 a2l m) m)
    (ExecFloat.Binary.add r r m) m
  let th := ExecFloat.Binary.add r a m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.sub a (ExecFloat.Binary.sub th r m) m) rl m)

/-- `asinh a` in the mode `m`, for a finite `2^-26 ≤ a < 2^25`. -/
noncomputable def asmK (m : Mode) (W : L64Words) (a : Binary64) : Binary64 :=
  lnAddM m W (asmT m a).1 (ExecFloat.Binary.div (asmT m a).2 (asmT m a).1 m)

/-- With either choice of final rounding in the logarithm. -/
noncomputable def asmSum (quick : Bool) (m : Mode) (W : L64Words) (a : Binary64) : Binary64 :=
  lnSumM quick m W (asmT m a).1 (ExecFloat.Binary.div (asmT m a).2 (asmT m a).1 m)

/-- `asinh` in the mode `m`, on `|x| < 2^25`. -/
noncomputable def asmF (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x3e50000000000000 then x
  else Mathri.F64.a64Sgn (asmK m W (F64.d64 (Mathri.F64.absW x).toNat)) x

/-! ## The program -/

/-- The program on `x`. -/
def asmIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "asinh(x) for |x| < 2^25 (checked by the caller) in the current rounding \
      mode:\nasinh|x| = log(th + tl) with th + tl ~= |x| + sqrt(1 + x^2), then the sign of x.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "|x| < 2^-26: x is within 2^-53*|x| of asinh(x)") <|
  .ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
    (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0))
        (.unpack (names := ["tl", "th"]) (asinhTIR false) (lnDDIR (lnAddMIR W)))))
      (.and (v# 1) (.word 0x8000000000000000#64))))))

/-- The program, named `name`. -/
def asmFn (W : L64Words) (name : String) : Fn1D := ⟨name, asmIR W⟩

theorem asmFn_runM (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (asmFn W name).runM m x = asmF m W x := by
  unfold asmFn asmF asmK asmT asmOne Fn1D.runM asmIR asinhTIR lnDDIR fmsNIR resNIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, lnAddMIR_evalM, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte]
  rfl

end Mathri.Asinh
