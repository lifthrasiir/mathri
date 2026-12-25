/-
The binary64 `erfc_p5` as a MathriIR program and its Lean model, with FMA (`nf = false`) or
without: `Mathri.Erfc.c64F` with its small path replaced. On `|x| < 2^-30` as `erfc_p0`;
on `2^-30 ≤ |x| < 7/16` and `-95/16 < x < 0` the pair `(s, l)` of `erf_p4` (`Mathri.Erf.e64QKerM`),
`(1 - s) - l`; the big path `7/16 ≤ x < 27.25` is `erfc_p0`'s. The pair of the cells is `(y, ±0)`.
-/
module

public import Mathri.Erfc.F64.P0.Spec
public import Mathri.Erf.F64.P4.Fn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (E64Words e64QKerM e64QKerIR e64QKerIR_evalM e64FinIR e64Fin e64FinIR_evalM)
open Mathri.Erfc.F64.Data (words)

/-- `1 - erf x` from the kernel pair of `erf_p4`: `(1 - s) - l`. -/
noncomputable def c64QSmall (nf : Bool) (m : Mode) (Wq : E64Words) (x : Binary64) : Binary64 :=
  sub64M m (sub64M m (f64w wOne64) (e64QKerM nf m Wq x).1) (e64QKerM nf m Wq x).2

/-- `1 - erf x` below `|x| < 95/16`. -/
noncomputable def c64QSmallF (nf : Bool) (dir : Bool) (m : Mode) (Wq : E64Words) (x : Binary64)
    (ax : BitVec 64) : Binary64 :=
  if ax.toNat < Erf.wTiny64 then e64Fin dir m (c64Tiny m x).1 (c64Tiny m x).2
  else c64QSmall nf m Wq x

/-- The program. -/
noncomputable def c64QF (nf : Bool) (dir : Bool) (m : Mode) (Wq : E64Words) (W : C64Words)
    (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ux.toNat < 0x8000000000000000 then
      if ax.toNat < w716 then c64QSmallF nf dir m Wq x ax
      else if ax.toNat < wZero then c64BigF dir m W x ax
      else f64w 0
    else if ax.toNat < Erf.wBig64 then c64QSmallF nf dir m Wq x ax else f64w wTwo
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w wTwo)
  else f64w Erf.eNaN64

section
variable {Γ : List Ty}

/-- `1 - erf x`, in the context `[ax, ux, x, …]`. -/
def c64QSmallIR (nf : Bool) (dir : Bool) (Wq : E64Words) :
    Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 Erf.wTiny64)))
    -- p: [p, ax, ux, x, …], H: [H, p, …], L: [L, H, p, …]
    (.note (.rem "Tiny |x|: erf(x) is about p = C*x, and 1 - p = h + l exactly (l: rounding") <|
      .note (.rem "error of h).") <|
      .let_ "p" (.mul64 (.f64 wC1H) (v# 2)) <| .let_ "h" (.sub64 (.f64 wOne64) (v# 0)) <|
      .let_ "l" (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 1)) <| e64FinIR dir)
    -- [l, s, ax, ux, x, …], H: [H, l, s, …]
    (.note (.rem "erf(x) = s + l from the kernel; the result is (1 - s) - l.") <|
      .unpack (names := ["s", "l"]) (e64QKerIR nf Wq) <| .let_ "h" (.sub64 (.f64 wOne64) (v# 1)) <|
      .sub64 (v# 0) (v# 1))

end

/-- The program. -/
def c64QIR (nf : Bool) (dir : Bool) (Wq : E64Words) (W : C64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "erfc(x) = 1 - erf(x): through erf's kernel below |x| = 7/16 and for x < 0,") <|
  .note (.rem "by the erfc path from 7/16 up.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "\nFinite x: split by sign, then by magnitude (from 27.25 up the result is 0,") <|
  .note (.rem "and for x <= -95/16 it is 2).") <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w716))) (c64QSmallIR nf dir Wq)
        (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZero))) (c64BigIR dir W) (.f64 0)))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 Erf.wBig64))) (c64QSmallIR nf dir Wq)
        (.f64 wTwo)))
    (.note (.rem "Infinities: erfc(+inf) = 0, erfc(-inf) = 2. NaN gives NaN.") <|
      .ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.f64 wTwo))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

theorem c64QSmallIR_evalM (nf dir : Bool) (m : Mode) (pool : Nat → Binary32) (Wq : E64Words)
    (x : Binary64) :
    (c64QSmallIR (Γ := []) nf dir Wq).evalM m pool
        (.cons (bits64 x &&& 0x7fffffffffffffff#64) (.cons (bits64 x) (.cons x .nil))) =
      c64QSmallF nf dir m Wq x (bits64 x &&& 0x7fffffffffffffff#64) := by
  unfold c64QSmallIR c64QSmallF c64QSmall c64Tiny
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, e64QKerIR_evalM, e64FinIR_evalM,
    decide_eq_true_eq, show (BitVec.ofNat 64 Erf.wTiny64).toNat = Erf.wTiny64 from rfl]

/-- The program of `dir`, named `name`. -/
def c64QFn (nf dir : Bool) (Wq : E64Words) (W : C64Words) (name : String) : Fn1D :=
  ⟨name, c64QIR nf dir Wq W⟩

theorem c64QFn_runM (nf dir : Bool) (Wq : E64Words) (W : C64Words) (name : String) (m : Mode)
    (x : Binary64) : (c64QFn nf dir Wq W name).runM m x = c64QF nf dir m Wq W x := by
  unfold c64QFn Fn1D.runM c64QIR c64QF
  simp only [Exp.evalM, Env.get, c64QSmallIR_evalM, c64BigIR_evalM,
    decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 w716).toNat = w716 from rfl,
    show (BitVec.ofNat 64 wZero).toNat = wZero from rfl,
    show (BitVec.ofNat 64 Erf.wBig64).toNat = Erf.wBig64 from rfl, Erf.eNaN64]

end Mathri.Erfc
