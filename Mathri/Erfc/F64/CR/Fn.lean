/-
The binary64 `erfc_cr` as a MathriIR program (`ecfcIR`), and what it computes in the rounding mode
`m` (`ecfcFn_runM`). No FMA: the same program serves both ladders. On `x`, `ux` its word, `ax` the
word of `|x|`:

    |x| < 2^-55:           1 - x rounded in `m` (`erfc x` and `1 - x` lie in the same cell of the grid)
    2^-55 ≤ |x| < 2^-30:   `c64Tiny` (`1 - c1h·x` as a pair), Ziv's test with `e = |x|·2^-40`
    2^-30 ≤ |x|, x < 7/16 or -95/16 < x < 0:
                           `c64Small` (`1 - erf x` from erf_p0's kernel), Ziv's test with `e` from
                           `zEc` on the cells or `|x|·Kc` below `1/16` (`Mathri.Erfc.csE`)
    7/16 ≤ x < 26.5:       `cfBigM` (`erfc x = 2^-K·(H + Lo)`), Ziv's test with `e = H·zE[i]`, the
                           result scaled by `2^-K`
    26.5 ≤ x < 27.25:      the accurate path (subnormal results)
    27.25 ≤ x:             `2^-1074·0.25` rounded in `m` (`0 < erfc x < 2^-1075`), underflow
    x ≤ -95/16:            `2 - 2^-60` rounded in `m` (`2 - 2^-54 < erfc x < 2`)
    +∞ → +0, -∞ → 2, NaN → NaN

Every failed test calls the cold `erfc_accurate` (`Mathri.Erfc.eacBody`). The constants of the
last two lines go through `opq64`, so that the C compiler cannot fold them in round-to-nearest.
-/
module

public import Mathri.Erfc.F64.CR.AccFn
public import Mathri.Erfc.F64.CR.FastOut
public import Mathri.Erfc.F64.CR.SmallZiv
public import Mathri.Erfc.F64.P0.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (e64KerM e64KerIR e64KerIR_evalM e64Idx e64IdxIR erfTab zivLb zivUb ecrE wTiny64 wSmall64 wBig64)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erfc.F64.CR.SmallData (zEc Kc)

/-! ## Constants -/

/-- `2^-55`, `-95/16`, and `0x8000000000000000 + 7/16` as words; `2^-60` and `0.25`. -/
def crW55 : Nat := 0x3c80000000000000
def crWNeg : Nat := 0xc017c00000000000
def crWSm : Nat := 0xbfdc000000000000
def crWT : Nat := 0x3c30000000000000
def crWQ : Nat := 0x3fd0000000000000

/-! ## The paths -/

section
variable {Γ : List Ty}

/-- `2^-55 ≤ |x| < 2^-30`, in the context `[ax, ux, x]`. -/
def ctIR (B : Exp [.f64] .f64) : Exp [.u64, .u64, .f64] .f64 :=
  -- p: [p, ax, ux, x], H: [H, p, …], L: [L, H, p, …]
  .note (.rem "2^-55 <= |x| < 2^-30: erfc(x) ~ 1 - c1h*x as the pair H + L, p = c1h*x.\nZiv's test with the error bound e = |x|*2^-40; if it fails, the accurate path.") <|
  .let_ "p" (.mul64 (.f64 wC1H) (v# 2)) <| .let_ "H" (.sub64 (.f64 wOne64) (v# 0)) <|
  .let_ "L" (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 1)) <|
  -- e: [e, L, H, p, ax, ux, x]
  .let_ "e" (.mul64 (.ofBits64 (v# 3)) (.f64 wKt)) <|
  -- lb: [lb, e, L, H, …]; ub: [ub, lb, e, L, H, p, ax, ux, x]
  .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
  .let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1))) (v# 1) (eacCallG B (v# 8))

/-- The context of the small path after its prefix `csPre`: `[e, ec, ek, L, H, l, s, ax, ux, x]`. -/
abbrev csCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64]

/-- The small path's prefix, on the kernel `K` of erf (`l, s`), in the context `[ax, ux, x]`: `H`,
`L` (`c64SmallP`) and the bound `e` of Ziv's test (`csE`), then the tail `T`. `erfc_cr` and
`erfc_in` (`Mathri.Erfc.csInIR`), with or without FMA, share it. -/
def csPre {τ : Ty} (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (T : Exp csCtx τ) :
    Exp [.u64, .u64, .f64] τ :=
  -- [l, s, ax, ux, x]; H: [H, l, s, …]; L: [L, H, l, s, …]
  .note (.rem "erfc(x) = 1 - erf(x), with erf(x) = s + l from the kernel of erf_p0.\nH + L = 1 - s - l.") <|
  .unpack (names := ["s", "l"]) K <|
  .let_ "H" (.sub64 (.f64 wOne64) (v# 1)) <|
  .let_ "L" (.sub64 (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 2)) (v# 1)) <|
  -- ek: [ek, L, H, l, s, ax, …]; ec: [ec, ek, …]; e: [e, ec, ek, L, H, l, s, ax, ux, x]
  .note (.rem "e = error bound: |x|*Kc below 1/16, else from the table of erf's cells.") <|
  .let_ "ek" (.mul64 (.ofBits64 (v# 4)) (.f64 Kc)) <|
  .let_ "ec" (.let_ "ax" (v# 5) (.ofBits64 (.table "" zEc e64IdxIR))) <|
  .let_ "e" (.ite (.ult (v# 6) (.word (BitVec.ofNat 64 wSmall64))) (v# 1) (v# 0)) <|
  T

/-- Ziv's test of `erfc_cr` on the small path, after `csPre`. -/
def csZiv (B : Exp [.f64] .f64) : Exp csCtx .f64 :=
  -- lb: [lb, e, …]; ub: [ub, lb, e, ec, ek, L, H, l, s, ax, ux, x]
  .note (.rem "Ziv's test: if H + (L - e) and H + (L + e) round to the same number, return it.") <|
  .let_ "lb" (.add64 (v# 4) (.sub64 (v# 3) (v# 0))) <|
  .let_ "ub" (.add64 (v# 5) (.add64 (v# 4) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1))) (v# 1) (eacCallG B (v# 11))

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`, in the context `[ax, ux, x]`. -/
def csIR (B : Exp [.f64] .f64) : Exp [.u64, .u64, .f64] .f64 :=
  csPre (e64KerIR Erf.F64.Data.words) (csZiv B)

/-- The context of the big path after its prefix `cfPre`: `[Lo, f, d, c, e, H, p, t1h, S1, L, S, B,
A, P1, Q2, Q1, Pl, Ph, tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh, xl, xh, ax, ux, x]`. -/
abbrev cfCtx : List Ty := List.replicate 20 .f64 ++ [.u32] ++ List.replicate 4 .f64 ++ [.u64] ++
  List.replicate 6 .f64 ++ [.u64, .u64, .f64]

/-- The big path's prefix on the cells `W`, in the context `[ax, ux, x]`: the reduction, the cell
and the product, `(n, H, Lo)` of `cfBigM` and the intermediate values in the context `cfCtx`,
then the tail `T`. `erfc_cr` and `erfc_in` (`Mathri.Erfc.cfInIR`) share it. -/
def cfPre {τ : Ty} (W : C64Words) (T : Exp cfCtx τ) : Exp [.u64, .u64, .f64] τ :=
  -- xh: [xh, ax, ux, x]; xl: [xl, xh, …]; Xh: [Xh, xl, xh, …]; Xl: [Xl, Xh, xl, xh, …]
  .note (.rem "erfc(x) = exp(-x^2)*erfcx(x) for 7/16 <= x < 26.5.\nx^2 = Xh + Xl, xh being x with 26 bits, so that Xh = xh*xh is exact.") <|
  .let_ "xh" (NoFma.hiIR (v# 2) 27) <|
  .let_ "xl" (.sub64 (v# 3) (v# 0)) <|
  .let_ "Xh" (.mul64 (v# 1) (v# 1)) <|
  .let_ "Xl" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  -- sh: [sh, Xl, Xh, …]; kf: [kf, sh, …]; n: [n, kf, sh, Xl, Xh, …]
  .note (.rem "\nReduction: n ~ 256*x^2/ln 2 is in the low bits of sh, kf = n/512,\nt1 + a = n*ln 2/256 - x^2 with ln 2 in two parts, and wl with zh = t1 + a:\nexp(zh) - 1 = t1 + wl.") <|
  .let_ "sh" (.add64 (.mul64 (v# 1) (.f64 wInv)) (.f64 wSH)) <|
  .let_ "kf" (.sub64 (v# 0) (.f64 wSH)) <|
  .let_ "n" (.and (.bits64 (v# 1)) (.word 0x7ffffffffffff#64)) <|
  -- t1: [t1, n, kf, sh, Xl, Xh, …]; a: [a, t1, n, kf, sh, Xl, …]
  .let_ "t1" (.sub64 (.mul64 (v# 1) (.f64 wL1)) (v# 4)) <|
  .let_ "a" (.sub64 (.mul64 (v# 2) (.f64 wL2)) (v# 4)) <|
  -- zh: [zh, a, t1, …]; wl: [wl, zh, a, t1, n, …]
  .let_ "zh" (.add64 (v# 1) (v# 0)) <|
  .let_ "wl" (.add64 (v# 1) (.mul64 (.mul64 (v# 0) (v# 0)) (hornerIR (v# 0) expCs6))) <|
  -- j: [j, wl, zh, a, t1, n, …]; th: [th, j, …]; tl: [tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh,
  -- xl, xh, ax, ux, x]
  .note (.rem "\nTable: th + tl = 2^(-j/256), j = n mod 256.") <|
  .let_ "j" (.trunc (.and (v# 4) (.word 255#64))) <|
  .let_ "th" (.ofBits64 (.table "" W.H (v# 0))) <|
  .let_ "tl" (.ofBits64 (.table "" W.L (v# 1))) <|
  -- [Pl, Ph, tl, th, …]
  .unpack (names := ["Ph", "Pl"]) (.let_ "ax" (v# 14) (c64CellIR W)) <|
  -- Q1: [Q1, Pl, Ph, …]; Q2: [Q2, Q1, Pl, Ph, tl, th, …]
  .note (.rem "\nQ1 + Q2 = Ph + Pl (renormalized), then (th + tl)*(Q1 + Q2) as S + L; P1 is the upper\nhalf of Q1, so that A = th*P1 and B are exact parts of the product.") <|
  .let_ "Q1" (.add64 (v# 1) (v# 0)) <|
  .let_ "Q2" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- P1: [P1, Q2, Q1, Pl, Ph, tl, th, …]; A: [A, P1, …]; B: [B, A, P1, …]; S: [S, B, A, P1, …]
  .let_ "P1" (NoFma.hiIR (v# 1) 26) <|
  .let_ "A" (.mul64 (v# 6) (v# 0)) <|
  .let_ "B" (.mul64 (v# 7) (.sub64 (v# 3) (v# 1))) <|
  .let_ "S" (.add64 (v# 1) (v# 0)) <|
  -- L: [L, S, B, A, P1, Q2, Q1, Pl, Ph, tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh, xl, xh, ax,
  -- ux, x]
  .let_ "L" (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.add64 (.mul64 (v# 9) (v# 4)) (.mul64 (v# 8) (.add64 (v# 5) (v# 4))))) <|
  -- S1: [S1, L, S, …]; t1h: [t1h, S1, L, S, …]; p: [p, t1h, S1, L, S, …]; H: [H, p, …]
  .note (.rem "\nMultiply by 1 + t1 + wl: p = S1*t1h from upper halves is exact, H = S + p, and Lo\ncollects the errors and small terms: exp(-x^2)*erfcx(x) = 2^-K*(H + Lo), K = n >> 8.") <|
  .let_ "S1" (NoFma.hiIR (v# 1) 26) <|
  .let_ "t1h" (NoFma.hiIR (v# 16) 27) <|
  .let_ "p" (.mul64 (v# 1) (v# 0)) <|
  .let_ "H" (.add64 (v# 4) (v# 0)) <|
  -- e: [e, H, p, t1h, S1, L, S, …]; c: [c, e, …]; d: [d, c, e, …]; f: [f, d, c, e, H, …]
  .let_ "e" (.add64 (.sub64 (v# 5) (v# 0)) (v# 1)) <|
  .let_ "c" (.add64 (.mul64 (v# 4) (.sub64 (v# 20) (v# 3))) (.mul64 (.sub64 (v# 6) (v# 4))
    (v# 20))) <|
  .let_ "d" (.mul64 (v# 7) (v# 18)) <|
  .let_ "f" (.mul64 (v# 7) (.add64 (v# 22) (v# 19))) <|
  -- Lo: [Lo, f, d, c, e, H, …]
  .let_ "Lo" (.add64 (v# 1) (.add64 (.add64 (v# 3) (v# 8)) (.add64 (v# 2) (v# 0)))) <|
  T

/-- Ziv's test of `erfc_cr` on the big path, after `cfPre`, with the bounds `zE`. -/
def cfZiv (B : Exp [.f64] .f64) (zE : List (BitVec 64)) : Exp cfCtx .f64 :=
  -- eb: [eb, Lo, …, H (6), …, n (26), …, ax (33)]
  .note (.rem "\nZiv's test: eb = H * (bound of the cell). If H + (Lo - eb) and H + (Lo + eb) round\nto the same number, scale it by 2^-K (as 2^(600-K), then 2^-600); else accurate path.") <|
  .let_ "eb" (.mul64 (v# 5) (.ofBits64 (.table "" zE (.trunc (.isub (.shr (v# 32) 48) (.word 0x3fdc#64)))))) <|
  -- lb: [lb, eb, Lo, …]; ub: [ub, lb, eb, Lo, f, d, c, e, H, …, n (28), …, x (37)]
  .let_ "lb" (.add64 (v# 6) (.sub64 (v# 1) (v# 0))) <|
  .let_ "ub" (.add64 (v# 7) (.add64 (v# 2) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1)))
    (.mul64 (.mul64 (v# 1) (.ofBits64 (.shl (.isub (.word 1623#64) (.shr (v# 28) 8)) 52))) (.f64 wM600))
    (eacCallG B (v# 37))

/-- `7/16 ≤ x < 26.5`, in the context `[ax, ux, x]`. -/
def cfIR (B : Exp [.f64] .f64) (W : C64Words) (zE : List (BitVec 64)) :
    Exp [.u64, .u64, .f64] .f64 :=
  cfPre W (cfZiv B zE)

end

/-- The program, on the accurate path `B`, the tiny path `CT`, the small path `CS` and the fast path
`CF`. -/
def ecfcGG (B : Exp [.f64] .f64) (CT CS CF : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "erfc(x), correctly rounded in the caller's rounding mode.\nux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 crW55))) (.note (.rem "|x| < 2^-55: 1 - x rounds like erfc(x)") (.sub64 (.f64 wOne64) (v# 2)))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64))) CT
        (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 crWNeg)))
          (.ite (.ult (.iadd (v# 1) (.word 0x8000000000000000#64)) (.word (BitVec.ofNat 64 crWSm)))
            CS
            (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wFast))) CF
              (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZero))) (eacCallG B (v# 2))
                (.note (.rem "x >= 27.25: erfc(x) < 2^-1075, so 2^-1074 * 0.25 rounded")
                  (.mul64 (.opq64 (.f64 1)) (.f64 crWQ))))))
          (.note (.rem "x <= -95/16: 2 - 2^-60 rounded (opq: not folded by the compiler)")
            (.sub64 (.opq64 (.f64 wTwo)) (.f64 crWT))))))
    (.note (.rem "+inf gives +0, -inf gives 2, NaN gives NaN")
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.f64 wTwo))
      (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The program, on the accurate path `B`. -/
def ecfcG (B : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  ecfcGG B (ctIR B) (csIR B) (cfIR B F64.CR.FastData.words F64.CR.FastData.zE)

/-- The program. -/
def ecfcIR : Exp [.f64] .f64 := ecfcG eacBody

/-- `mathri_erfc_cr`. -/
def ecfcFn : Fn1D := ⟨"mathri_erfc_cr", ecfcIR⟩

/-! ## The models -/

/-- The word of `|x|`. -/
def axw (x : Binary64) : BitVec 64 := bits64 x &&& 0x7fffffffffffffff#64

/-- `2^-55 ≤ |x| < 2^-30`. -/
noncomputable def ctZ (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  let T := c64Tiny m x
  let e := mul64M m (ExecFloat.Binary.ofNatBits (axw x).toNat) (f64w wKt)
  if bits64 (zivUb m T.1 T.2 e) = bits64 (zivLb m T.1 T.2 e) then zivLb m T.1 T.2 e else acc x

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`. -/
noncomputable def csZ (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  let T := c64Small m Erf.F64.Data.words x
  if bits64 (zivUb m T.1 T.2 (csE m x)) = bits64 (zivLb m T.1 T.2 (csE m x)) then
    zivLb m T.1 T.2 (csE m x)
  else acc x

/-- `7/16 ≤ x < 26.5`. -/
noncomputable def cfZ (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  let B := cfBigM m F64.CR.FastData.words x (axw x)
  let e := cfEb m B.2.1 (axw x)
  if bits64 (zivUb m B.2.1 B.2.2 e) = bits64 (zivLb m B.2.1 B.2.2 e) then
    c64Scale m (B.1 >>> 8) (zivLb m B.2.1 B.2.2 e)
  else acc x

/-- A path of the program: its accurate path `acc`, the mode and `x` give the result. -/
abbrev CfPath := (Binary64 → Binary64) → Mode → Binary64 → Binary64

/-- The program in the mode `m`, on the accurate path `acc`, the small path `cs` and the fast path
`cf`. -/
noncomputable def ecfcMGG (cs cf : CfPath) (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) :
    Binary64 :=
  if (axw x).toNat < 0x7ff0000000000000 then
    if (axw x).toNat < crW55 then sub64M m (f64w wOne64) x
    else if (axw x).toNat < wTiny64 then ctZ acc m x
    else if (bits64 x).toNat < crWNeg then
      if (bits64 x + 0x8000000000000000#64).toNat < crWSm then cs acc m x
      else if (axw x).toNat < wFast then cf acc m x
      else if (axw x).toNat < wZero then acc x
      else mul64M m (f64w 1) (f64w crWQ)
    else sub64M m (f64w wTwo) (f64w crWT)
  else if (axw x).toNat = 0x7ff0000000000000 then
    (if (bits64 x).toNat < 0x8000000000000000 then f64w 0 else f64w wTwo)
  else f64w Erf.eNaN64

/-- The program in the mode `m`, on the accurate path `acc`. -/
noncomputable def ecfcMG (acc : Binary64 → Binary64) (m : Mode) (x : Binary64) : Binary64 :=
  ecfcMGG csZ cfZ acc m x

/-- The program in the mode `m`. -/
noncomputable def ecfcM (m : Mode) : Binary64 → Binary64 := ecfcMG (eacAccR m) m

/-! ## The program computes the model -/

section
variable (m : Mode) (pool : Nat → Binary32)

theorem hiIR_evalM {Γ : List Ty} (a : Exp Γ .f64) (k : ℕ) (ρ : Env Γ) :
    (NoFma.hiIR a k).evalM m pool ρ = NoFma.hi (a.evalM m pool ρ) k := rfl

theorem ctIR_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (ctIR B).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      ctZ (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold ctIR ctZ c64Tiny eacCallG zivLb zivUb
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]

/-- The environment of the small path's tail after `csPre`, on the kernel pair `q`. -/
noncomputable def csEnv (m : Mode) (q : Binary64 × Binary64) (x : Binary64) : Env csCtx :=
  .cons (if (axw x).toNat < wSmall64 then mul64M m (ExecFloat.Binary.ofNatBits (axw x).toNat)
      (f64w Kc)
    else ExecFloat.Binary.ofNatBits (zEc.getD ((e64Idx (axw x)).toNat % zEc.length) 0).toNat) <|
  .cons (ExecFloat.Binary.ofNatBits (zEc.getD ((e64Idx (axw x)).toNat % zEc.length) 0).toNat) <|
  .cons (mul64M m (ExecFloat.Binary.ofNatBits (axw x).toNat) (f64w Kc)) <|
  .cons (c64SmallP m q).2 <| .cons (c64SmallP m q).1 <| .cons q.2 <| .cons q.1 <|
  .cons (axw x) <| .cons (bits64 x) <| .cons x .nil

/-- The prefix of the small path on a kernel `K` that computes the pair `q`. -/
theorem csPre_evalM {τ : Ty} (K : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (T : Exp csCtx τ)
    (q : Binary64 × Binary64) (x : Binary64)
    (hK : K.evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = (q.1, q.2, ())) :
    (csPre K T).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      T.evalM m pool (csEnv m q x) := by
  unfold csPre csEnv c64SmallP e64IdxIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, hK,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl, decide_eq_true_eq]
  rfl

theorem csIR_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (csIR B).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      csZ (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold csIR
  rw [csPre_evalM m pool _ _ _ x (e64KerIR_evalM m pool _ x)]
  unfold csZiv csZ c64Small csE ecrE csEnv c64SmallP eacCallG zivLb zivUb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The environment of the big path's tail after `cfPre`, on the cells `W`. -/
noncomputable def cfEnv (m : Mode) (W : C64Words) (x : Binary64) : Env cfCtx :=
  let xh := NoFma.hi x 27
  let xl := sub64M m x xh
  let Xh := mul64M m xh xh
  let Xl := add64M m (mul64M m (add64M m xh xh) xl) (mul64M m xl xl)
  let sh := add64M m (mul64M m Xh (f64w wInv)) (f64w wSH)
  let kf := sub64M m sh (f64w wSH)
  let n := bits64 sh &&& 0x7ffffffffffff#64
  let t1 := sub64M m (mul64M m kf (f64w wL1)) Xh
  let a := sub64M m (mul64M m kf (f64w wL2)) Xl
  let zh := add64M m t1 a
  let wl := add64M m a (mul64M m (mul64M m zh zh) (hornerM m zh expCs6))
  let j := (n &&& 255#64).setWidth 32
  let th := f64w (erfTab W.H j)
  let tl := f64w (erfTab W.L j)
  let P := c64CellM m W (axw x)
  let Q1 := add64M m P.1 P.2
  let Q2 := add64M m (sub64M m P.1 Q1) P.2
  let P1 := NoFma.hi Q1 26
  let A := mul64M m th P1
  let B := mul64M m th (sub64M m Q1 P1)
  let S := add64M m A B
  let L := add64M m (add64M m (sub64M m A S) B)
    (add64M m (mul64M m th Q2) (mul64M m tl (add64M m Q1 Q2)))
  let S1 := NoFma.hi S 26
  let t1h := NoFma.hi t1 27
  let p := mul64M m S1 t1h
  let H := add64M m S p
  let e := add64M m (sub64M m S H) p
  let c := add64M m (mul64M m S1 (sub64M m t1 t1h)) (mul64M m (sub64M m S S1) t1)
  let d := mul64M m S wl
  let f := mul64M m L (add64M m t1 wl)
  let Lo := add64M m d (add64M m (add64M m e L) (add64M m c f))
  .cons Lo <| .cons f <| .cons d <| .cons c <| .cons e <| .cons H <| .cons p <| .cons t1h <|
  .cons S1 <| .cons L <| .cons S <| .cons B <| .cons A <| .cons P1 <| .cons Q2 <| .cons Q1 <|
  .cons P.2 <| .cons P.1 <| .cons tl <| .cons th <| .cons j <| .cons wl <| .cons zh <| .cons a <|
  .cons t1 <| .cons n <| .cons kf <| .cons sh <| .cons Xl <| .cons Xh <| .cons xl <| .cons xh <|
  .cons (axw x) <| .cons (bits64 x) <| .cons x .nil

/-- The prefix of the big path. -/
theorem cfPre_evalM {τ : Ty} (W : C64Words) (T : Exp cfCtx τ) (x : Binary64) :
    (cfPre W T).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      T.evalM m pool (cfEnv m W x) := by
  unfold cfPre cfEnv
  simp only [hiIR_evalM, Exp.evalM, Env.get, Env.pushT, List.reverseAux, c64CellIR_evalM,
    hornerIR_evalM]
  rfl

private theorem cfIR_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (cfIR B F64.CR.FastData.words F64.CR.FastData.zE).evalM m pool
        (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      cfZ (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold cfIR
  rw [cfPre_evalM]
  unfold cfZiv cfZ cfBigM cfMul cfNorm c64Comb cfWl cfA cfT1 cfKf c64Sh c64Sq c64J cfEb c64Scale
    c64Idx cfEnv eacCallG zivLb zivUb
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem ecfcGG_shape (B : Exp [.f64] .f64) (CT CS CF : Exp [.u64, .u64, .f64] .f64) (x : Binary64) :
    (ecfcGG B CT CS CF).evalM m pool (.cons x .nil) =
    (let ux := bits64 x
     let ax := axw x
     let ρ : Env [.u64, .u64, .f64] := .cons ax (.cons ux (.cons x .nil))
     if ax.toNat < 0x7ff0000000000000 then
       if ax.toNat < crW55 then sub64M m (f64w wOne64) x
       else if ax.toNat < wTiny64 then CT.evalM m pool ρ
       else if ux.toNat < crWNeg then
         if (ux + 0x8000000000000000#64).toNat < crWSm then CS.evalM m pool ρ
         else if ax.toNat < wFast then CF.evalM m pool ρ
         else if ax.toNat < wZero then B.evalM m pool (.cons x .nil)
         else mul64M m (f64w 1) (f64w crWQ)
       else sub64M m (f64w wTwo) (f64w crWT)
     else if ax.toNat = 0x7ff0000000000000 then
       (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w wTwo)
     else f64w Erf.eNaN64) := by
  unfold ecfcGG eacCallG axw
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, show (BitVec.ofNat 64 crW55).toNat = crW55 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl,
    show (BitVec.ofNat 64 crWNeg).toNat = crWNeg from rfl,
    show (BitVec.ofNat 64 crWSm).toNat = crWSm from rfl,
    show (BitVec.ofNat 64 wFast).toNat = wFast from rfl,
    show (BitVec.ofNat 64 wZero).toNat = wZero from rfl, Erf.eNaN64]
  rfl

/-- The program on the small path `CS` and the fast path `CF` computes `ecfcMGG` on `cs`, `cf`. -/
theorem ecfcGG_evalM {CS CF : Exp [.u64, .u64, .f64] .f64} {cs cf : CfPath} (B : Exp [.f64] .f64)
    (hCS : ∀ x, CS.evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      cs (fun y => B.evalM m pool (.cons y .nil)) m x)
    (hCF : ∀ x, CF.evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      cf (fun y => B.evalM m pool (.cons y .nil)) m x) (x : Binary64) :
    (ecfcGG B (ctIR B) CS CF).evalM m pool (.cons x .nil) =
      ecfcMGG cs cf (fun y => B.evalM m pool (.cons y .nil)) m x := by
  rw [ecfcGG_shape]
  dsimp only
  rw [ctIR_evalM, hCS, hCF]
  rfl

theorem ecfcG_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (ecfcG B).evalM m pool (.cons x .nil) = ecfcMG (fun y => B.evalM m pool (.cons y .nil)) m x :=
  ecfcGG_evalM m pool B (csIR_evalM m pool B) (cfIR_evalM m pool B) x

theorem ecfcFn_runM (x : Binary64) : ecfcFn.runM m x = ecfcM m x := by
  unfold Fn1D.runM ecfcFn ecfcIR
  rw [ecfcG_evalM]
  rfl

/-! ## Where a run can fail -/

theorem ker_nf : (e64KerIR (Γ := []) Erf.F64.Data.words).hasFail = false := by rfl

theorem idx_nf {Γ : List Ty} : (e64IdxIR (Γ := Γ)).hasFail = false := rfl

theorem cell_nf {Γ : List Ty} : (c64CellIR (Γ := Γ) F64.CR.FastData.words).hasFail = false := by
  rfl

theorem horner_nf {Γ : List Ty} :
    (hornerIR (v# 0 : Exp (.f64 :: Γ) .f64) expCs6).hasFail = false := by
  simp only [hornerIR, expCs6, Exp.hasFail, Bool.or_false]

theorem ctIR_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (ctIR B).failsP pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true) :
    B.failsP pool (.cons x .nil) = true := by
  unfold ctIR eacCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Bool.or_false] at h
  split_ifs at h
  exact h

theorem csIR_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (csIR B).failsP pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true) :
    B.failsP pool (.cons x .nil) = true := by
  unfold csIR csPre csZiv eacCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Exp.failsP_of_hasFail pool _ ker_nf, Exp.failsP_of_hasFail pool _ idx_nf] at h
  split_ifs at h <;> first | exact h | simp at h

private theorem cfIR_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (cfIR B F64.CR.FastData.words F64.CR.FastData.zE).failsP pool
      (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true) :
    B.failsP pool (.cons x .nil) = true := by
  unfold cfIR cfPre cfZiv eacCallG NoFma.hiIR at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Bool.or_false, Exp.failsP_of_hasFail pool _ cell_nf,
    Exp.failsP_of_hasFail pool _ horner_nf] at h
  split_ifs at h
  exact h

/-- Where the program can fail: on the domain of the accurate path, when the accurate path fails. -/
theorem ecfcGG_fails {CS CF : Exp [.u64, .u64, .f64] .f64} (B : Exp [.f64] .f64) (x : Binary64)
    (hcs : CS.failsP pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true →
      B.failsP pool (.cons x .nil) = true)
    (hcf : CF.failsP pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true →
      B.failsP pool (.cons x .nil) = true)
    (h : (ecfcGG B (ctIR B) CS CF).failsP pool (.cons x .nil) = true) :
    (axw x).toNat < 0x7ff0000000000000 ∧ ¬ (axw x).toNat < crW55 ∧
      EacDom (ExecFloat.Binary.toNatBits x) ∧ B.failsP pool (.cons x .nil) = true := by
  have hA : (axw x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hw := toNatBits_lt64 x
  have hS : (bits64 x + 0x8000000000000000#64).toNat = (ExecFloat.Binary.toNatBits x + 2 ^ 63) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hW]; rfl
  have hct := ctIR_fails pool B x
  have hW' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := hW
  have hA' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := hA
  have hS' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + 0x8000000000000000#64).toNat =
      (ExecFloat.Binary.toNatBits x + 2 ^ 63) % 2 ^ 64 := hS
  unfold ecfcGG eacCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Bool.or_false, decide_eq_true_eq, hA', hW', hS', ite_self,
    show (BitVec.ofNat 64 crW55).toNat = crW55 from rfl,
    show (BitVec.ofNat 64 wTiny64).toNat = wTiny64 from rfl,
    show (BitVec.ofNat 64 crWNeg).toNat = crWNeg from rfl,
    show (BitVec.ofNat 64 crWSm).toNat = crWSm from rfl,
    show (BitVec.ofNat 64 wFast).toNat = wFast from rfl,
    show (BitVec.ofNat 64 wZero).toNat = wZero from rfl,
    show (0x7ff0000000000000#64 : BitVec 64).toNat = 0x7ff0000000000000 from rfl] at h
  rw [hA]
  unfold EacDom
  unfold crW55 crWNeg crWSm wFast wZero wTiny64 wBig64 at *
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  · exact ⟨h1, h2, by omega, hct h⟩
  · exact ⟨h1, h2, by omega, hcs h⟩
  · exact ⟨h1, h2, by omega, hcf h⟩
  · exact ⟨h1, h2, by omega, h⟩

theorem ecfcG_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (ecfcG B).failsP pool (.cons x .nil) = true) :
    (axw x).toNat < 0x7ff0000000000000 ∧ ¬ (axw x).toNat < crW55 ∧
      EacDom (ExecFloat.Binary.toNatBits x) ∧ B.failsP pool (.cons x .nil) = true :=
  ecfcGG_fails pool B x (csIR_fails pool B x) (cfIR_fails pool B x) h

end

end Mathri.Erfc
