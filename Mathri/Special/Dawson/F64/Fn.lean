/-
The binary64 `dawson` as a MathriIR program and its Lean model, in round-to-nearest, on the tables of
`dawsonf` (docs/dawsonf.md). `F` is odd: the kernel (`kerM`) works on `a = |x|`,

    a < 2^-27:                y = x
    2^-27 ≤ a < 7/16:         y = a·Q(a·a)
    7/16 ≤ a < 10.0625:       y = P_i(a - C[i]),  i = ⌊16a⌋ - 7, from the binary32 word of `a` cut to
                              24 bits (`idxW`); a - C[i] exact
    10.0625 ≤ a < 2^30:       y = (1/2)/a·A(32/(a·a))
    2^30 ≤ a:                 y = (1/2)/a

and takes the sign of `x`. `±∞` give `±0`, NaN NaN. No FMA.
-/
module

public import Mathri.Special.Dawson.F32.Fn

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erf (erfIdx)
open Mathri.Erfc (ErfcWords erfcTabM)
open Mathri.Special.Erfcx (cellIR cellIR_evalM)

/-- `2^-27`, `7/16`, `161/16` and `2^30` as words. -/
def w27 : Nat := 0x3e40000000000000
def w716 : Nat := 0x3fdc000000000000
def wCells : Nat := 0x4024200000000000
def w230 : Nat := 0x41d0000000000000

/-- The word of a binary64 (normal in binary32) cut to 24 bits, as a binary32. -/
def idxW (ax : BitVec 64) : BitVec 32 := ((ax >>> 29) - 0x1c0000000#64).setWidth 32

/-! ## The model -/

/-- The kernel, on `a` of word `ax`. -/
def kerM (Q : List Nat) (W : ErfcWords) (a : Binary64) (ax : BitVec 64) : Binary64 :=
  if ax.toNat < w716 then mul64M .nearest a (hornerM .nearest (mul64M .nearest a a) Q)
  else if ax.toNat < wCells then erfcTabM .nearest W a (erfIdx (idxW ax))
  else if ax.toNat < w230 then farM .nearest a
  else div64M .nearest (f64w wHalf) a

/-- The model of `mathri_dawson_p4`. -/
def daF (Q : List Nat) (W : ErfcWords) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < w27 then x
    else if ux.toNat < 0x8000000000000000 then kerM Q W x ax else -(kerM Q W (-x) ax)
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w 0x8000000000000000)
  else f64w 0x7ff8000000000000

/-! ## The program -/

/-- `kerM`, on `[a, ax, …]`. -/
def kerIR (Q : List Nat) (W : ErfcWords) {Γ : List Ty} : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word (BitVec.ofNat 64 w716)))
    (.let_ "" (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (hornerIR (v# 0) Q)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 wCells)))
      (.let_ "" (.trunc (.isub (.shr (v# 1) 29) (.word 0x1c0000000#64))) (.let_ "" (v# 1) (cellIR W)))
      (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 w230))) farIR (.div64 (.f64 wHalf) (v# 0))))

theorem farIR_evalM {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (farIR (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      farM .nearest a := by
  simp only [farIR, farM, Exp.evalM, Env.get, hornerIR_evalM, f64w]

theorem kerIR_evalM (Q : List Nat) (W : ErfcWords) {Γ : List Ty} (a : Binary64) (ax : BitVec 64)
    (ρ : Env Γ) :
    (kerIR Q W).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ax ρ)) =
      kerM Q W a ax := by
  unfold kerIR kerM idxW
  simp only [Exp.evalM, Env.get, cellIR_evalM, farIR_evalM, hornerIR_evalM, decide_eq_true_eq,
    show (BitVec.ofNat 64 w716).toNat = w716 from rfl,
    show (BitVec.ofNat 64 wCells).toNat = wCells from rfl,
    show (BitVec.ofNat 64 w230).toNat = w230 from rfl]

/-- The program. -/
def daIR (Q : List Nat) (W : ErfcWords) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w27))) (v# 2)
      (.let_ "" (.let_ "" (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (v# 2) (.neg64 (v# 2)))
          (kerIR Q W))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (v# 0) (.neg64 (v# 0)))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0)
        (.ofBits64 (.word 0x8000000000000000#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

def daFn (Q : List Nat) (W : ErfcWords) (name : String) : Fn1D := ⟨name, daIR Q W⟩

/-- **The program is the model.** -/
theorem daFn_run (Q : List Nat) (W : ErfcWords) (name : String) (x : Binary64) :
    (daFn Q W name).run x = daF Q W x := by
  rw [← Fn1D.runM_nearest]
  unfold daFn Fn1D.runM daIR daF
  simp only [Exp.evalM, Env.get, kerIR_evalM, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, show (BitVec.ofNat 64 w27).toNat = w27 from rfl]
  split_ifs <;> rfl

end Mathri.Special.Dawson
