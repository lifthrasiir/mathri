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
open Mathri.Erf (e64KerM e64KerIR e64KerIR_evalM e64IdxIR erfTab zivLb zivUb ecrE wTiny64 wSmall64 wBig64)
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
  .let_ (.mul64 (.f64 wC1H) (v# 2)) <| .let_ (.sub64 (.f64 wOne64) (v# 0)) <|
  .let_ (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 1)) <|
  -- e: [e, L, H, p, ax, ux, x]
  .let_ (.mul64 (.ofBits64 (v# 3)) (.f64 wKt)) <|
  -- lb: [lb, e, L, H, …]; ub: [ub, lb, e, L, H, p, ax, ux, x]
  .let_ (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
  .let_ (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1))) (v# 1) (eacCallG B (v# 8))

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`, in the context `[ax, ux, x]`. -/
def csIR (B : Exp [.f64] .f64) : Exp [.u64, .u64, .f64] .f64 :=
  -- [l, s, ax, ux, x]; H: [H, l, s, …]; L: [L, H, l, s, …]
  .unpack (e64KerIR Erf.F64.Data.words) <|
  .let_ (.sub64 (.f64 wOne64) (v# 1)) <|
  .let_ (.sub64 (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 2)) (v# 1)) <|
  -- ek: [ek, L, H, l, s, ax, …]; ec: [ec, ek, …]; e: [e, ec, ek, L, H, l, s, ax, ux, x]
  .let_ (.mul64 (.ofBits64 (v# 4)) (.f64 Kc)) <|
  .let_ (.let_ (v# 5) (.ofBits64 (.table zEc e64IdxIR))) <|
  .let_ (.ite (.ult (v# 6) (.word (BitVec.ofNat 64 wSmall64))) (v# 1) (v# 0)) <|
  -- lb: [lb, e, …]; ub: [ub, lb, e, ec, ek, L, H, l, s, ax, ux, x]
  .let_ (.add64 (v# 4) (.sub64 (v# 3) (v# 0))) <|
  .let_ (.add64 (v# 5) (.add64 (v# 4) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1))) (v# 1) (eacCallG B (v# 11))

/-- `7/16 ≤ x < 26.5`, in the context `[ax, ux, x]`. -/
def cfIR (B : Exp [.f64] .f64) (W : C64Words) (zE : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  -- xh: [xh, ax, ux, x]; xl: [xl, xh, …]; Xh: [Xh, xl, xh, …]; Xl: [Xl, Xh, xl, xh, …]
  .let_ (NoFma.hiIR (v# 2) 27) <|
  .let_ (.sub64 (v# 3) (v# 0)) <|
  .let_ (.mul64 (v# 1) (v# 1)) <|
  .let_ (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  -- sh: [sh, Xl, Xh, …]; kf: [kf, sh, …]; n: [n, kf, sh, Xl, Xh, …]
  .let_ (.add64 (.mul64 (v# 1) (.f64 wInv)) (.f64 wSH)) <|
  .let_ (.sub64 (v# 0) (.f64 wSH)) <|
  .let_ (.and (.bits64 (v# 1)) (.word 0x7ffffffffffff#64)) <|
  -- t1: [t1, n, kf, sh, Xl, Xh, …]; a: [a, t1, n, kf, sh, Xl, …]
  .let_ (.sub64 (.mul64 (v# 1) (.f64 wL1)) (v# 4)) <|
  .let_ (.sub64 (.mul64 (v# 2) (.f64 wL2)) (v# 4)) <|
  -- zh: [zh, a, t1, …]; wl: [wl, zh, a, t1, n, …]
  .let_ (.add64 (v# 1) (v# 0)) <|
  .let_ (.add64 (v# 1) (.mul64 (.mul64 (v# 0) (v# 0)) (hornerIR (v# 0) expCs6))) <|
  -- j: [j, wl, zh, a, t1, n, …]; th: [th, j, …]; tl: [tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh,
  -- xl, xh, ax, ux, x]
  .let_ (.trunc (.and (v# 4) (.word 255#64))) <|
  .let_ (.ofBits64 (.table W.H (v# 0))) <|
  .let_ (.ofBits64 (.table W.L (v# 1))) <|
  -- [Pl, Ph, tl, th, …]
  .unpack (.let_ (v# 14) (c64CellIR W)) <|
  -- Q1: [Q1, Pl, Ph, …]; Q2: [Q2, Q1, Pl, Ph, tl, th, …]
  .let_ (.add64 (v# 1) (v# 0)) <|
  .let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- P1: [P1, Q2, Q1, Pl, Ph, tl, th, …]; A: [A, P1, …]; B: [B, A, P1, …]; S: [S, B, A, P1, …]
  .let_ (NoFma.hiIR (v# 1) 26) <|
  .let_ (.mul64 (v# 6) (v# 0)) <|
  .let_ (.mul64 (v# 7) (.sub64 (v# 3) (v# 1))) <|
  .let_ (.add64 (v# 1) (v# 0)) <|
  -- L: [L, S, B, A, P1, Q2, Q1, Pl, Ph, tl, th, j, wl, zh, a, t1, n, kf, sh, Xl, Xh, xl, xh, ax, ux, x]
  .let_ (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.add64 (.mul64 (v# 9) (v# 4)) (.mul64 (v# 8) (.add64 (v# 5) (v# 4))))) <|
  -- S1: [S1, L, S, …]; t1h: [t1h, S1, L, S, …]; p: [p, t1h, S1, L, S, …]; H: [H, p, …]
  .let_ (NoFma.hiIR (v# 1) 26) <|
  .let_ (NoFma.hiIR (v# 16) 27) <|
  .let_ (.mul64 (v# 1) (v# 0)) <|
  .let_ (.add64 (v# 4) (v# 0)) <|
  -- e: [e, H, p, t1h, S1, L, S, …]; c: [c, e, …]; d: [d, c, e, …]; f: [f, d, c, e, H, …]
  .let_ (.add64 (.sub64 (v# 5) (v# 0)) (v# 1)) <|
  .let_ (.add64 (.mul64 (v# 4) (.sub64 (v# 20) (v# 3))) (.mul64 (.sub64 (v# 6) (v# 4)) (v# 20))) <|
  .let_ (.mul64 (v# 7) (v# 18)) <|
  .let_ (.mul64 (v# 7) (.add64 (v# 22) (v# 19))) <|
  -- Lo: [Lo, f, d, c, e, H, …]
  .let_ (.add64 (v# 1) (.add64 (.add64 (v# 3) (v# 8)) (.add64 (v# 2) (v# 0)))) <|
  -- eb: [eb, Lo, …, H (6), …, n (26), …, ax (33)]
  .let_ (.mul64 (v# 5) (.ofBits64 (.table zE (.trunc (.isub (.shr (v# 32) 48) (.word 0x3fdc#64)))))) <|
  -- lb: [lb, eb, Lo, …]; ub: [ub, lb, eb, Lo, f, d, c, e, H, …, n (28), …, x (37)]
  .let_ (.add64 (v# 6) (.sub64 (v# 1) (v# 0))) <|
  .let_ (.add64 (v# 7) (.add64 (v# 2) (v# 1))) <|
  .ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1)))
    (.mul64 (.mul64 (v# 1) (.ofBits64 (.shl (.isub (.word 1623#64) (.shr (v# 28) 8)) 52))) (.f64 wM600))
    (eacCallG B (v# 37))

end

/-- The program, on the accurate path `B`, the tiny path `CT`, the small path `CS` and the fast path
`CF`. -/
def ecfcGG (B : Exp [.f64] .f64) (CT CS CF : Exp [.u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits64 (v# 0)) <|
  .let_ (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 crW55))) (.sub64 (.f64 wOne64) (v# 2))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64))) CT
        (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 crWNeg)))
          (.ite (.ult (.iadd (v# 1) (.word 0x8000000000000000#64)) (.word (BitVec.ofNat 64 crWSm)))
            CS
            (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wFast))) CF
              (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZero))) (eacCallG B (v# 2))
                (.mul64 (.opq64 (.f64 1)) (.f64 crWQ)))))
          (.sub64 (.opq64 (.f64 wTwo)) (.f64 crWT)))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.f64 wTwo))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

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

theorem csIR_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (csIR B).evalM m pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      csZ (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold csIR csZ c64Small csE ecrE eacCallG zivLb zivUb e64IdxIR axw
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e64KerIR_evalM,
    show (BitVec.ofNat 64 wSmall64).toNat = wSmall64 from rfl]
  rfl

private theorem cfIR_evalM (B : Exp [.f64] .f64) (x : Binary64) :
    (cfIR B F64.CR.FastData.words F64.CR.FastData.zE).evalM m pool
        (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      cfZ (fun y => B.evalM m pool (.cons y .nil)) m x := by
  unfold cfIR cfZ cfBigM cfMul cfNorm c64Comb cfWl cfA cfT1 cfKf c64Sh c64Sq c64J cfEb c64Scale c64Idx
    eacCallG zivLb zivUb
  simp only [hiIR_evalM, Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, c64CellIR_evalM,
    hornerIR_evalM]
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
  unfold csIR eacCallG at h
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Bool.false_or,
    Exp.failsP_of_hasFail pool _ ker_nf, Exp.failsP_of_hasFail pool _ idx_nf] at h
  split_ifs at h <;> first | exact h | simp at h

private theorem cfIR_fails (B : Exp [.f64] .f64) (x : Binary64)
    (h : (cfIR B F64.CR.FastData.words F64.CR.FastData.zE).failsP pool
      (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = true) :
    B.failsP pool (.cons x .nil) = true := by
  unfold cfIR eacCallG NoFma.hiIR at h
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
