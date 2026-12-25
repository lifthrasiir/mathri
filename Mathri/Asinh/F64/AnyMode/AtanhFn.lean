/-
The binary64 `atanh` program of every rounding mode (`Mathri.Asinh.atmFn`), with FMA, as a
MathriIR program and its Lean model, every operation rounding in the caller's mode `m`. It runs on
`|x| < 1`, which the C entry checks before it (`Mathri.AltMode64`). With `a = |x|`:

    a < 2^-26          x                                       within 2^-53·|x| of atanh x
    otherwise          (q, ql) ≈ (1 + a)/(1 - a): `atanh_p0`'s reduction (`Mathri.Asinh.atanhT`)
                       lnAddM(q, ql/q)·(1/2)                   (`Mathri.Asinh.lnAddM`)

then the sign of `x` (`Mathri.F64.a64Sgn`). The steps are `atanh_p0`'s (`Mathri.Asinh.atanh64F`)
on `p0`'s IR for the reduction (`Mathri.Asinh.atanhTIR`) and the quotient `ql/q`
(`Mathri.Asinh.lnDDIR`), with `log`'s last sum replaced by the correction `Mathri.F64.fixDD`.
-/
module

public import Mathri.Asinh.F64.AnyMode.LnAdd
public import Mathri.Asinh.F64.AtanhFn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- `(1 + a)/(1 - a)` as `(q, ql)` in the mode `m`. -/
noncomputable def atmT (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let nh := ExecFloat.Binary.add (d64 wOne64) a m
  let nl := ExecFloat.Binary.sub a (ExecFloat.Binary.sub nh (d64 wOne64) m) m
  let dh := ExecFloat.Binary.sub (d64 wOne64) a m
  let dl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wOne64) dh m) a m
  let q := ExecFloat.Binary.div nh dh m
  let r := ExecFloat.Binary.fma (-q) dh nh m
  (q, ExecFloat.Binary.div (ExecFloat.Binary.fma (-q) dl (ExecFloat.Binary.add r nl m) m) dh m)

/-- `atanh a` in the mode `m`, for a finite `2^-26 ≤ a < 1`. -/
noncomputable def atmK (m : Mode) (W : L64Words) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (lnAddM m W (atmT m a).1 (ExecFloat.Binary.div (atmT m a).2 (atmT m a).1 m))
    (d64 wHalfAt) m

/-- `atanh` in the mode `m`, on `|x| < 1`. -/
noncomputable def atmF (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x3e50000000000000 then x
  else Mathri.F64.a64Sgn (atmK m W (F64.d64 (Mathri.F64.absW x).toNat)) x

/-! ## The program -/

/-- The program on `x`. -/
def atmIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanh(x) for |x| < 1 (checked by the caller) in the current rounding \
      mode:\natanh|x| = log((1 + |x|)/(1 - |x|))/2, then the sign of x.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "|x| < 2^-26: x is within 2^-53*|x| of atanh(x)") <|
  .ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
    (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0))
        (.mul64 (.unpack (names := ["ql", "q"]) (atanhTIR false) (lnDDIR (lnAddMIR W)))
          (.f64 wHalfAt))))
      (.and (v# 1) (.word 0x8000000000000000#64))))))

/-- The program, named `name`. -/
def atmFn (W : L64Words) (name : String) : Fn1D := ⟨name, atmIR W⟩

theorem atmFn_runM (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (atmFn W name).runM m x = atmF m W x := by
  unfold atmFn atmF atmK atmT Fn1D.runM atmIR atanhTIR lnDDIR fnmaNIR resNIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, lnAddMIR_evalM, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte]
  rfl

end Mathri.Asinh
