/-
The pieces of the binary64 `lgamma` as MathriIR programs (`Mathri.Lgamma.F64.Fn`): `lgCellIR`,
`lnKIR`, `f2sSIR`, `lnSIR`: the cell `L1`, `log` in double-double, Fast2Sum with the larger term first,
and the logarithm with its larger term first.
-/
module

public import Mathri.Lgamma.F64.MidFn
public import Mathri.Lgamma.F64.Wrap
public import Mathri.Lgamma.F64.BigNeg
public import Mathri.Tgamma.F64.Fn
public import Mathri.Tgamma.F64.StirFn
public import Mathri.Erf.F32.Fn
public import Mathri.F64.HornerDD
public import Mathri.Lgamma.F64.BigFn
public import Mathri.Lgamma.F64.Tiny


@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64Pre w1024 w1076 w2p52 wMinN)
open Mathri.Pow.F64.Ln (wLN2H wLN2L)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

set_option linter.unusedTactic false in
theorem evalM_nearest64 (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

section
variable {Γ : List Ty}

/-- `|a|`, from its word. -/
def absIR (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-- The cell `L1` at `u` (`lgGc`), context `[u, …]`. -/
def lgL1B : Exp [.f64] (.tup [.f64, .f64]) :=
  -- y: [y, u, …]
  .note (.rem "log Gamma(1 + u), |u| <= 1/2, as hi + lo: y = 32*u, k = round(y), z = y - k") <|
  .let_ "y" (.mul64 (v# 0) (.f64 w32)) <|
  -- s: [s, y, u, …]
  .let_ "s" (.add64 (v# 0) (.f64 wMagic)) <|
  -- z: [z, s, y, u, …]
  .let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  -- i: [i, z, s, y, u, …]
  .let_ "i" (.iadd (.trunc (.bits64 (v# 1))) (.word 16#32)) <|
  -- c0h, c0l, c1h: [c1h, c0l, c0h, i, z, …]
  .note (.rem "table row i = k + 16: cell value c0h + c0l, slope c1h, higher coefficients") <|
  .let_ "c0h" (.ofBits64 (.table "" (lgT.getD 0 []) (v# 0))) <|
  .let_ "c0l" (.ofBits64 (.table "" (lgT.getD 1 []) (v# 1))) <|
  .let_ "c1h" (.ofBits64 (.table "" (lgT.getD 2 []) (v# 2))) <|
  -- z: [z, c1h, c0l, c0h, i, z, …]
  .let_ "z" (v# 4) <|
  -- r: [r, z, c1h, c0l, c0h, i, …]
  .note (.rem "r = c2 + z*(c3 + ...); hddIR adds c0h + c0l + c1h*z + z*r in double-double") <|
  .let_ "r" (.add64 (.ofBits64 (.table "" (lgT.getD 3 []) (v# 4)))
    (.mul64 (v# 0) (hornerTIR (v# 0) (v# 4) (lgT.drop 4))))
  hddIR

/-- `lgGc` as a C function, context `[u, …]`. -/
def lgCellIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["u"]) "gam64_l1" .hot lgL1B (.tcons (v# 0) .tnil)

private theorem lgL1B_evalP (pool : Nat → Binary32) (u : Binary64) :
    lgL1B.evalP pool (.cons u .nil) = ((lgGc u).1, (lgGc u).2, ()) := by
  rw [← evalM_nearest64]
  simp only [lgL1B, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  rfl

theorem lgCellIR_evalP (pool : Nat → Binary32) (u : Binary64) (ρ : Env Γ) :
    (lgCellIR (Γ := Γ)).evalP pool (.cons u ρ) = ((lgGc u).1, (lgGc u).2, ()) := by
  rw [← lgL1B_evalP pool u]
  simp only [lgCellIR, Exp.evalP, Env.pushT]
  rfl

/-- `lnK`, context `[q]`. -/
def lnKB (nf : Bool) (L : L64Words) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- c: [c, q]; a: [a, c, q]; x': [x', a, c, q]
  .note (.rem "log q as hi + lo: scale a subnormal q by 2^52 (bias a adjusted to match)") <|
  .let_ "c" (.ult (.bits64 (v# 0)) (.word wMinN)) <|
  .let_ "a" (.ite (v# 0) (.f64 w1076) (.f64 w1024)) <|
  .let_ "x" (.ite (v# 1) (.mul64 (v# 2) (.f64 w2p52)) (v# 2)) <|
  -- [r2, r1, x', a, c, q]; H: [H, r2, r1, …]
  .unpack (names := ["r1", "r2"]) (tgL2kIR nf L) <|
  .note (.rem "natural log = log2 (h + l) times ln 2, in double-double") <|
  .let_ "H" (.mul64 (v# 1) (.f64 wLN2H)) <|
  .tcons (v# 0) (.tcons (.add64 (pdTPIR nf (v# 2) (.f64 wLN2H) (v# 0))
    (.add64 (.mul64 (v# 2) (.f64 wLN2L)) (.mul64 (v# 1) (.f64 wLN2H)))) .tnil)

/-- `lnK` as a C function, context `[q, …]`. -/
def lnKIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["q"]) (if nf then "gam64_lnk_nofma" else "gam64_lnk") .hot (lnKB nf L)
    (.tcons (v# 0) .tnil)

private theorem lnKB_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (q : Binary64) :
    (lnKB nf L).evalP pool (.cons q .nil) = ((lnK nf L q).1, (lnK nf L q).2, ()) := by
  simp only [lnKB, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgL2kIR_eval, pdTPIR_eval]
  unfold lnK mulLn2 l64Pre
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q)).toNat < wMinN.toNat
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]

theorem lnKIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (q : Binary64)
    (ρ : Env Γ) :
    (lnKIR (Γ := Γ) nf L).evalP pool (.cons q ρ) = ((lnK nf L q).1, (lnK nf L q).2, ()) := by
  rw [← lnKB_evalP nf L pool q]
  simp only [lnKIR, Exp.evalP, Env.pushT]
  rfl

/-- `ln 2 × (h + l)`, then the sum, context `[l, h, …]`. -/
def ln2AddIR (nf : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "(h + l) * ln 2, rounded to one double") <|
  .let_ "H" (.mul64 (v# 1) (.f64 wLN2H)) <|
  .add64 (v# 0) (.add64 (pdTPIR nf (v# 2) (.f64 wLN2H) (v# 0))
    (.add64 (.mul64 (v# 2) (.f64 wLN2L)) (.mul64 (v# 1) (.f64 wLN2H))))

theorem ln2AddIR_evalP (nf : Bool) (pool : Nat → Binary32) (h l : Binary64) (ρ : Env Γ) :
    (ln2AddIR (Γ := Γ) nf).evalP pool (.cons l (.cons h ρ)) = (mulLn2 nf h l).1 + (mulLn2 nf h l).2 := by
  simp only [ln2AddIR, Exp.evalP, Env.get, pdTPIR_eval]
  rfl

/-- `lgGz`, context `[t, …]`. -/
def lgGzIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [g2, g1, t]; z: [z, g2, g1, t]
  .unpack (names := ["g1", "g2"]) lgCellIR <|
  .note (.rem "|t| < 2^-60 (x a positive integer): log Gamma(1 + t) is taken as exactly 0") <|
  .let_ "tiny" (.lt64 (absIR (v# 2)) (.f64 wT60)) <|
  .tcons (.ite (v# 0) (.f64 0) (v# 2)) (.tcons (.ite (v# 0) (.f64 0) (v# 1)) .tnil)

theorem lgGzIR_evalP (pool : Nat → Binary32) (t : Binary64) (ρ : Env Γ) :
    (lgGzIR (Γ := Γ)).evalP pool (.cons t ρ) = ((lgGz t).1, (lgGz t).2, ()) := by
  simp only [lgGzIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgCellIR_evalP]
  unfold lgGz absX word64 ofW64
  simp only [f64w]
  split_ifs <;> rfl

/-- `f2sS a b`, context `[b, a, …]`. -/
def f2sSIR : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- sw: [sw, b, a]; big: [big, sw, b, a]; sm: [sm, big, sw, b, a]; s: [s, sm, big, …]
  .note (.rem "Fast2Sum with the larger magnitude first: s = a + b rounded, plus its error") <|
  .let_ "sw" (.lt64 (absIR (v# 1)) (absIR (v# 0))) <|
  .let_ "big" (.ite (v# 0) (v# 1) (v# 2)) <|
  .let_ "sm" (.ite (v# 1) (v# 3) (v# 2)) <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .tcons (v# 0) (.tcons (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) .tnil)

theorem f2sSIR_evalP (pool : Nat → Binary32) (a b : Binary64) (ρ : Env Γ) :
    (f2sSIR (Γ := Γ)).evalP pool (.cons b (.cons a ρ)) = ((f2sS a b).1, (f2sS a b).2, ()) := by
  simp only [f2sSIR, absIR, Exp.evalP, Env.get]
  unfold f2sS absX word64 ofW64
  rfl

/-- `lnS`, context `[a, …]`. -/
def lnSIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [l2, l1, a]
  .unpack (names := ["l1", "l2"]) (lnKIR nf L) <|
  .note (.rem "log a in double-double, with exactly (0, 0) at a = 1") <|
  .tcons (.ite (.lt64 (v# 2) (.f64 Tgamma.wOne64)) (v# 1)
      (.ite (.lt64 (.f64 Tgamma.wOne64) (v# 2)) (v# 1) (.f64 0)))
    (.tcons (.ite (.lt64 (v# 2) (.f64 Tgamma.wOne64)) (v# 0)
      (.ite (.lt64 (.f64 Tgamma.wOne64) (v# 2)) (v# 0) (.f64 0))) .tnil)

theorem lnSIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    (lnSIR (Γ := Γ) nf L).evalP pool (.cons a ρ) = ((lnS nf L a).1, (lnS nf L a).2, ()) := by
  simp only [lnSIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnKIR_evalP]
  unfold lnS
  simp only [f64w]
  split_ifs <;> rfl

end

end Mathri.Lgamma
