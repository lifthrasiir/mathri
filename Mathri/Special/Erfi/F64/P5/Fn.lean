/-
`mathri_erfi_p5`: the binary64 `erfi x = 2/√π·∫₀ˣ e^(t²) dt`, without FMA. With `a = |x|`:

    a < 7/16:             x·Q(x²)                              the series, Horner's scheme
    7/16 ≤ a < 26.75:     a² = Xh + Xl                         (`Mathri.Erfc.c64Sq`)
                          E = e^(Xh/2),  F = e^Xl              `exp`'s kernel `Mathri.Exp.expE`
                          P = P_i(a - C[i]) ≈ e^(-a²)·erfi a   i = ⌊16a⌋ - 7, degree 8
                          K = ((P·F)·E)·E, with the sign of x
    beyond, ±∞, NaN:      ±∞, NaN

`e^(a²) = F·E²`: only the last product can overflow.
-/
module

public import Mathri.Erfc.F32.Fn
public import Mathri.Erfc.F64.Fn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Special.Erfi.F64

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erfc (ErfcWords c64Sq w716 wHalf)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)

/-- `26.75` as a word. -/
def wTop64 : Nat := 0x403ac00000000000

/-- The cell of the word `ax`: `⌊16a⌋ - 7`, from its upper 32 bits. -/
def idx64 (ax : BitVec 64) : BitVec 32 :=
  let w := (ax >>> 32).setWidth 32
  (((w &&& 0xfffff#32) + 0x100000#32) >>> ((1039#32 - (w >>> 20)).toNat % 32)) - 7#32

/-- `((P·F)·E)·E ≈ erfi a`, for `7/16 ≤ a < 26.75` and `ax` the word of `a`. -/
noncomputable def bigK (TE : List (BitVec 64)) (W : ErfcWords) (m : Mode) (ax : BitVec 64) :
    Binary64 :=
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  let XX := c64Sq m a
  let E := Exp.expE TE m (mul64M m XX.1 (f64w wHalf))
  let F := Exp.expE TE m XX.2
  let P := hornerM m (sub64M m a (f64w (erfTab W.C (idx64 ax)))) (W.T.map fun T => erfTab T (idx64 ax))
  mul64M m (mul64M m (mul64M m P F) E) E

/-- The model in the mode `m`. -/
noncomputable def erfiD (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) (m : Mode)
    (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < (BitVec.ofNat 64 w716).toNat then mul64M m x (hornerM m (mul64M m x x) Q)
  else if ax.toNat < (BitVec.ofNat 64 wTop64).toNat then
    if ux.toNat < (0x8000000000000000#64).toNat then bigK TE W m ax else -bigK TE W m ax
  else if (0x7ff0000000000000#64).toNat < ax.toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if ux.toNat < (0x8000000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat

section
variable {Γ : List Ty}

/-- `idx64`, on `[ax, …]`. -/
def idx64IR : Exp (.u64 :: Γ) .u32 :=
  .let_ "" (.trunc (.shr (v# 0) 32)) <|
  .isub (.shrv (.iadd (.and (v# 0) (.word 0xfffff#32)) (.word 0x100000#32))
    (.isub (.word 1039#32) (.shr (v# 0) 20))) (.word 7#32)

/-- `bigK`, on `[ax, …]`. -/
def bigKIR (TE : List (BitVec 64)) (W : ErfcWords) : Exp (.u64 :: Γ) .f64 :=
  -- a: [a, ax, …]
  .let_ "a" (.ofBits64 (v# 0)) <|
  -- xh: [xh, a, ax, …], xl: [xl, xh, a, ax, …]
  .let_ "xh" (NoFma.hiIR (v# 0) 27) <|
  .let_ "xl" (.sub64 (v# 1) (v# 0)) <|
  -- E: [E, xl, xh, a, ax, …]
  .let_ "E" (.let_ "" (.mul64 (.mul64 (v# 1) (v# 1)) (.f64 wHalf)) (Exp.expEIR TE)) <|
  -- F: [F, E, xl, xh, a, ax, …]
  .let_ "F" (.let_ "" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1)))
    (Exp.expEIR TE)) <|
  -- i: [i, F, E, xl, xh, a, ax, …]
  .let_ "i" (.let_ "" (v# 5) idx64IR) <|
  -- h: [h, i, F, E, xl, xh, a, ax, …]
  .let_ "h" (.sub64 (v# 5) (.ofBits64 (.table "" W.C (v# 0)))) <|
  .mul64 (.mul64 (.mul64 (hornerTIR (v# 0) (v# 1) W.T) (v# 2)) (v# 3)) (v# 3)

end

/-- The program. -/
def erfiIR (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) : Exp [.f64] .f64 :=
  -- ux: [ux, x], ax: [ax, ux, x]
  .let_ "" (.bits64 (v# 0)) <|
  .let_ "" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 w716)))
    (.let_ "" (.mul64 (v# 2) (v# 2)) (.mul64 (v# 3) (hornerIR (v# 0) Q))) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTop64)))
    (.let_ "" (bigKIR TE W) <| .let_ "" (.neg64 (v# 0)) <|
      .ite (.ult (v# 3) (.word 0x8000000000000000#64)) (v# 1) (v# 0)) <|
  .ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64)) <|
  .ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
    (.ofBits64 (.word 0xfff0000000000000#64))

/-- **The program in the mode `m` is its model.** -/
theorem erfiIR_runM (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) (name : String)
    (m : Mode) (x : Binary64) :
    (⟨name, erfiIR TE Q W⟩ : Fn1D).runM m x = erfiD TE Q W m x := by
  unfold Fn1D.runM erfiIR erfiD
  simp only [bigKIR, idx64IR, Exp.evalM, Env.get, decide_eq_true_eq, Exp.expEIR_evalM,
    hornerTIR_evalM, hornerIR_evalM, bigK, idx64, c64Sq]
  rfl

end Mathri.Special.Erfi.F64
