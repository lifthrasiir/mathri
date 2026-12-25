/-
The core of the binary32 `atanf`, `asinf` and `acosf`: `arctan q` for a binary64 `q` in `[0, 1]`,
in binary64 arithmetic without FMA, as a Lean model and a MathriIR expression.

    s = q·64 + SH                SH = 1.5·2^52: s = SH + i, i = round(64q), 0 ≤ i ≤ 64
    t = (s - SH)·2^-6            t = i/64, exact
    h = (q - t)/(1 + q·t)        q - t exact; |h| ≤ 1/128
    S = h·h
    y = h + (h·S)·(C1 + S·(C2 + S·C3))          ≈ arctan h
    K = T[i] + y                                 T[i] ≈ arctan(i/64), read from the low bits of s

so that `K ≈ arctan(i/64) + arctan h = arctan q` (`Mathri.Real.arctan_sub_eq`). The table has 128
entries (the IR's tables have a power-of-two length); those past 64 are never read.
-/
module

public import Mathri.F64.Cvt
public import Mathri.IR

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of an instance: the coefficients of `y` and the table `T[i] ≈ arctan(i/64)`. -/
structure AtWords where
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  T : List (BitVec 64)

/-- `1.5·2^52`: adding it to `0 ≤ z ≤ 64` rounds `z` to an integer, held in the low bits. -/
def wSH : Nat := 0x4338000000000000

/-- `64`. -/
def w64 : Nat := 0x4050000000000000

/-- `2^-6`. -/
def wI64 : Nat := 0x3f90000000000000

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-! ## The Lean model -/

/-- The table entry at the low bits of the word `sb`. -/
def atTab (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((sb.setWidth 32).toNat % T.length) 0).toNat

/-- `y ≈ arctan h`. -/
def atPolyF (W : AtWords) (h : Binary64) : Binary64 :=
  let S := h * h
  h + (h * S) * (f64w W.wC1 + S * (f64w W.wC2 + S * f64w W.wC3))

/-- The reduced argument `h = (q - t)/(1 + q·t)`. -/
def atRedF (q t : Binary64) : Binary64 := (q - t) / (f64w wOne + q * t)

/-- **The core** `K(q) ≈ arctan q`. -/
def atKF (W : AtWords) (q : Binary64) : Binary64 :=
  let s := q * f64w w64 + f64w wSH
  let t := (s - f64w wSH) * f64w wI64
  atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) + atPolyF W (atRedF q t)

/-! ## The program -/

/-- `y` on `h`, in a context `[h, …]`. -/
def atPolyIR (W : AtWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "arctan h = h + h^3 * (C1 + C2*h^2 + C3*h^4), S = h^2.") <|
  .let_ "S" (.mul64 (v# 0) (v# 0))
    (.add64 (v# 1)
      (.mul64 (.mul64 (v# 1) (v# 0))
        (.add64 (.f64 W.wC1) (.mul64 (v# 0)
          (.add64 (.f64 W.wC2) (.mul64 (v# 0) (.f64 W.wC3)))))))

private theorem atPolyIR_eval (W : AtWords) (pool : Nat → Binary32) {Γ : List Ty} (h : Binary64)
    (ρ : Env Γ) : (atPolyIR W).evalP pool (.cons h ρ) = atPolyF W h := by
  simp only [atPolyIR, Exp.evalP, Env.get]
  rfl

/-- `K(q)`, in a context `[q, …]`. -/
def atKIR (W : AtWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, q, …]
  .note (.rem "arctan q for 0 <= q <= 1: with t = i/64 next to q, arctan q = arctan t + arctan
      h, h = (q - t)/(1 + q*t), |h| <= 1/128.
      s = 64q + 1.5*2^52 holds i = round(64q) in its low bits.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 w64)) (.f64 wSH))
  -- t: [t, s, q, …]
  (.let_ "t" (.mul64 (.sub64 (v# 0) (.f64 wSH)) (.f64 wI64))
  -- h: [h, t, s, q, …]
  (.note (.rem "q - t is exact.") <|
   .let_ "h" (.div64 (.sub64 (v# 2) (v# 0))
      (.add64 (.f64 wOne) (.mul64 (v# 2) (v# 0))))
  (.note (.rem "arctan(i/64) from the table plus arctan h.") <|
   .add64 (.ofBits64 (.table "" W.T (.trunc (.bits64 (v# 2)))))
    (atPolyIR W))))

theorem atKIR_eval (W : AtWords) (pool : Nat → Binary32) {Γ : List Ty} (q : Binary64)
    (ρ : Env Γ) : (atKIR W).evalP pool (.cons q ρ) = atKF W q := by
  simp only [atKIR, Exp.evalP, Env.get, atPolyIR_eval]
  rfl

end Mathri.Atan
