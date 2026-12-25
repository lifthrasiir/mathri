/-
Stirling's series of `log2 Γ(y)` in binary64 for `17/2 ≤ y ≤ 184`, as a Lean model (`tgStir nf L y`,
`nf`: no FMA) and as a MathriIR program (`tgStirIR`), round-to-nearest:

    e, P = 3, 2^-3 … 7, 2^-7 by y < 16, 32, 64, 128;   m = y·P ∈ [1, 2)       (exact)
    (r1, r2) = log2 m (log2's kernel, `Mathri.Log2.l64KerN`),  hn = r1 + r2,  ln = (r1 - hn) + r2
    Lh = e + hn,  Ll = ((e - Lh) + hn) + ln                     Lh + Ll ≈ log2 y
    a = y - 1/2,  Ah = a·Lh,  Al = (a·Lh - Ah) + a·Ll           (TwoProduct: `Mathri.Pow.pdTP`)
    Bh = y·N1h,  Bl = (y·N1h - Bh) + y·N1l                      Bh + Bl ≈ -y/log 2
    q = 4/y,  s = q·q,  T = q·P(s)                              T ≈ stQ(4/y)/log 2
    D = C0h + T,  Dl = (C0h - D) + T                            C0h + C0l ≈ log(2π)/(2 log 2)
    S1 = Ah + Bh,  e1 = (Ah - S1) + Bh,  th = S1 + D,  e2 = (S1 - th) + D   (Fast2Sum)
    tl = (e1 + e2) + ((Al + Bl) + (Dl + C0l))

so that `th + tl ≈ log2 Γ(y)` (`Mathri.Tgamma.stir_log2`).
-/
module

public import Mathri.Pow.F64.Ops
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Exp10m1.Horner

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval w1024)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalP)

/-! ## Words -/

/-- `16, 32, 64, 128`; `3 … 7`; `2^-3 … 2^-7`; `1/2`, `4`. -/
def w16 : Nat := 0x4030000000000000
def w32' : Nat := 0x4040000000000000
def w64 : Nat := 0x4050000000000000
def w128 : Nat := 0x4060000000000000
def w3 : Nat := 0x4008000000000000
def w4 : Nat := 0x4010000000000000
def w5 : Nat := 0x4014000000000000
def w6 : Nat := 0x4018000000000000
def w7 : Nat := 0x401c000000000000
def wR3 : Nat := 0x3fc0000000000000
def wR4 : Nat := 0x3fb0000000000000
def wR5 : Nat := 0x3fa0000000000000
def wR6 : Nat := 0x3f90000000000000
def wR7 : Nat := 0x3f80000000000000
def wHalfS : Nat := 0x3fe0000000000000
def wFour : Nat := 0x4010000000000000

/-- `-1/log 2 = N1h + N1l` and `log(2π)/(2 log 2) = C0h + C0l`, each rounded to nearest. -/
def wN1h : Nat := 0xbff71547652b82fe
def wN1l : Nat := 0xbc7777d0ffda0d24
def wC0h : Nat := 0x3ff536439a4c6efc
def wC0l : Nat := 0xbc949e49a361efeb

/-- The coefficients of `P(s) ≈ Σ A_i s^i / log 2` (`Mathri.Tgamma.stA`), rounded to nearest. -/
def stWs : List Nat := [0x3f9ec709dc3a03fd, 0xbf106a2764633554, 0x3eb2c2762995f3ce,
  0xbe6c23b13e60edb5, 0x3e33e58514d557ea, 0xbe06a9933880c8fd, 0x3de2f0a39b3764eb,
  0xbdc5d3f00dae7763, 0x3db09646587a833f, 0xbda01222993e40f4, 0x3d9356142f37f7ef]

/-! ## The model -/

/-- The exponent `e` of `y ∈ [8, 256)`. -/
def stE (y : Binary64) : Binary64 :=
  if decide (y < f64w w16) then f64w w3 else if decide (y < f64w w32') then f64w w4
  else if decide (y < f64w w64) then f64w w5 else if decide (y < f64w w128) then f64w w6
  else f64w w7

/-- `2^-e`. -/
def stP (y : Binary64) : Binary64 :=
  if decide (y < f64w w16) then f64w wR3 else if decide (y < f64w w32') then f64w wR4
  else if decide (y < f64w w64) then f64w wR5 else if decide (y < f64w w128) then f64w wR6
  else f64w wR7

/-- `log2 y ≈ Lh + Ll`. -/
def stL (nf : Bool) (L : L64Words) (y : Binary64) : Binary64 × Binary64 :=
  let r := l64KerN nf L (y * stP y) (d64 w1024)
  let hn := r.1 + r.2
  let ln := (r.1 - hn) + r.2
  let Lh := stE y + hn
  (Lh, ((stE y - Lh) + hn) + ln)

/-- `(y - 1/2)·log2 y ≈ Ah + Al`. -/
def stA2 (nf : Bool) (L : L64Words) (y : Binary64) : Binary64 × Binary64 :=
  let a := y - f64w wHalfS
  let Ah := a * (stL nf L y).1
  (Ah, pdTP nf a (stL nf L y).1 Ah + a * (stL nf L y).2)

/-- `-y/log 2 ≈ Bh + Bl`. -/
def stB (nf : Bool) (y : Binary64) : Binary64 × Binary64 :=
  let Bh := y * f64w wN1h
  (Bh, pdTP nf y (f64w wN1h) Bh + y * f64w wN1l)

/-- The corrections, `T ≈ stQ(4/y)/log 2`. -/
def stT (y : Binary64) : Binary64 :=
  let q := f64w wFour / y
  q * hornerM .nearest (q * q) stWs

/-- **Stirling's series**: `th + tl ≈ log2 Γ(y)`. -/
def tgStir (nf : Bool) (L : L64Words) (y : Binary64) : Binary64 × Binary64 :=
  let A := stA2 nf L y
  let B := stB nf y
  let T := stT y
  let D := f64w wC0h + T
  let Dl := (f64w wC0h - D) + T
  let S1 := A.1 + B.1
  let e1 := (A.1 - S1) + B.1
  let th := S1 + D
  let e2 := (S1 - th) + D
  (th, (e1 + e2) + ((A.2 + B.2) + (Dl + f64w wC0l)))

/-! ## The program -/

/-- The kernel of the logarithm, `l64KerNIR` on `[x, a, …]`, as a C function: several paths use it. -/
def tgL2kIR (nf : Bool) (L : L64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["off", "y"]) (if nf then "gam64_l2k_nofma" else "gam64_l2k") .hot (l64KerNIR nf L)
    (.tcons (v# 1) (.tcons (v# 0) .tnil))

theorem tgL2kIR_eval (nf : Bool) (L : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (tgL2kIR nf L).evalP pool (.cons x (.cons a ρ)) =
      ((l64KerN nf L x a).1, (l64KerN nf L x a).2, ()) := by
  rw [← l64KerNIR_eval nf L pool x a .nil]
  simp only [tgL2kIR, Exp.evalP, Env.pushT]
  rfl

/-- `tgStir`, in the context `[y]`. -/
def tgStirB (nf : Bool) (L : L64Words) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- E: [E, y]
  .note (.rem "Stirling's series for log2 Gamma(y) = (y-1/2) log2 y - y/ln 2 + C0 + T.") <|
  .note (.rem "log2 y = E + log2(y * P), P a power of 2 chosen by the range of y.") <|
  .let_ "E" (.ite (.lt64 (v# 0) (.f64 w16)) (.f64 w3) (.ite (.lt64 (v# 0) (.f64 w32')) (.f64 w4)
    (.ite (.lt64 (v# 0) (.f64 w64)) (.f64 w5) (.ite (.lt64 (v# 0) (.f64 w128)) (.f64 w6) (.f64 w7)))))
  -- P: [P, E, y]
  (.let_ "P" (.ite (.lt64 (v# 1) (.f64 w16)) (.f64 wR3) (.ite (.lt64 (v# 1) (.f64 w32')) (.f64 wR4)
    (.ite (.lt64 (v# 1) (.f64 w64)) (.f64 wR5) (.ite (.lt64 (v# 1) (.f64 w128)) (.f64 wR6) (.f64 wR7)))))
  -- a: [a, P, E, y], m: [m, a, P, E, y]
  (.let_ "off" (.f64 w1024) (.let_ "yp" (.mul64 (v# 3) (v# 1))
  -- [r2, r1, m, a, P, E, y]
  (.unpack (names := ["r1", "r2"]) (tgL2kIR nf L)
  -- hn: [hn, r2, r1, m, a, P, E, y]
  (.let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [ln, hn, r2, r1, m, a, P, E, y]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- Lh: [Lh, ln, hn, r2, r1, m, a, P, E, y]
  (.let_ "Lh" (.add64 (v# 7) (v# 1))
  -- Ll: [Ll, Lh, ln, hn, r2, r1, m, a, P, E, y]
  (.let_ "Ll" (.add64 (.add64 (.sub64 (v# 8) (v# 0)) (v# 2)) (v# 1))
  -- a: [a, Ll, Lh, …, y] (y: 11)
  (.note (.rem "Ah + Al = (y - 1/2) log2 y, Bh + Bl = -y/ln 2.") <|
   .let_ "a" (.sub64 (v# 10) (.f64 wHalfS))
  -- Ah: [Ah, a, Ll, Lh, …] (y: 12)
  (.let_ "Ah" (.mul64 (v# 0) (v# 2))
  -- Al: [Al, Ah, a, Ll, Lh, …] (y: 13)
  (.let_ "Al" (.add64 (pdTPIR nf (v# 1) (v# 3) (v# 0)) (.mul64 (v# 1) (v# 2)))
  -- Bh: [Bh, Al, Ah, …] (y: 14)
  (.let_ "Bh" (.mul64 (v# 13) (.f64 wN1h))
  -- Bl: [Bl, Bh, Al, Ah, …] (y: 15)
  (.let_ "Bl" (.add64 (pdTPIR nf (v# 14) (.f64 wN1h) (v# 0)) (.mul64 (v# 14) (.f64 wN1l)))
  -- q: [q, Bl, Bh, Al, Ah, …] (y: 16)
  (.note (.rem "T = corrections, q * poly(q^2) with q = 4/y.") <|
   .let_ "q" (.div64 (.f64 wFour) (v# 15))
  -- s: [s, q, Bl, Bh, Al, Ah, …]
  (.let_ "s" (.mul64 (v# 0) (v# 0))
  -- T: [T, s, q, Bl, Bh, Al, Ah, …]
  (.let_ "T" (.mul64 (v# 1) (hornerIR (v# 0) stWs))
  -- D: [D, T, s, q, Bl, Bh, Al, Ah, …]
  (.let_ "D" (.add64 (.f64 wC0h) (v# 0))
  -- Dl: [Dl, D, T, s, q, Bl, Bh, Al, Ah, …]
  (.let_ "Dl" (.add64 (.sub64 (.f64 wC0h) (v# 0)) (v# 1))
  -- S1: [S1, Dl, D, T, s, q, Bl, Bh, Al, Ah, …]
  (.note (.rem "th + tl = A + B + C0 + T, summed with the error terms e1, e2.") <|
   .let_ "S1" (.add64 (v# 8) (v# 6))
  -- e1: [e1, S1, Dl, D, T, s, q, Bl, Bh, Al, Ah, …]
  (.let_ "e1" (.add64 (.sub64 (v# 9) (v# 0)) (v# 7))
  -- th: [th, e1, S1, Dl, D, T, s, q, Bl, Bh, Al, Ah, …]
  (.let_ "th" (.add64 (v# 1) (v# 3))
  -- e2: [e2, th, e1, S1, Dl, D, T, s, q, Bl, Bh, Al, Ah, …]
  (.let_ "e2" (.add64 (.sub64 (v# 2) (v# 0)) (v# 4))
  (.tcons (v# 1) (.tcons (.add64 (.add64 (v# 2) (v# 0))
    (.add64 (.add64 (v# 11) (v# 9)) (.add64 (v# 4) (.f64 wC0l)))) .tnil))))))))))))))))))))))))

/-- `tgStir` as a C function, in the context `[y, …]`. -/
def tgStirIR (nf : Bool) (L : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["y"]) (if nf then "gam64_stirling_nofma" else "gam64_stirling") .hot (tgStirB nf L)
    (.tcons (v# 0) .tnil)

set_option maxRecDepth 100000 in
private theorem tgStirB_eval (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (y : Binary64) :
    (tgStirB nf L).evalP pool (.cons y .nil) = ((tgStir nf L y).1, (tgStir nf L y).2, ()) := by
  simp only [tgStirB, Exp.evalP, Env.get, tgL2kIR_eval, hornerIR_evalP, pdTPIR_eval]
  unfold tgStir stA2 stB stT stL stE stP
  split_ifs <;> rfl

theorem tgStirIR_eval (nf : Bool) (L : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (y : Binary64) (ρ : Env Γ) :
    (tgStirIR nf L).evalP pool (.cons y ρ) = ((tgStir nf L y).1, (tgStir nf L y).2, ()) := by
  rw [← tgStirB_eval nf L pool y]
  simp only [tgStirIR, Exp.evalP, Env.pushT]
  rfl

end Mathri.Tgamma
