/-
The binary64 `tgamma` as MathriIR programs, round-to-nearest, and the proofs that they compute
their Lean models:

* `tgCellIR`: the cell at `u` (`tgGc`), inline;
* `tgMidIR`: the middle path `2^-56 ≤ |x| < 8.5` (`tgMid`), a C function of its own;
* `tgPosIR`: Stirling's series and the power of two from `8.5` to `172` (`tgPosW`);
* `tgNegIR`: the reflection from `-184` to `-8.5` (`tgNegW`), `±0` below;
* `tgIR`: the shell, ISO C Annex F (F.10.5.4) on the special inputs, `RN(1/x)` below `2^-56`.
-/
module

public import Mathri.Tgamma.F64.NegFn
public import Mathri.Tgamma.F64.ExpFn
public import Mathri.Erf.F32.Fn
public import Mathri.F64.HornerDD

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval w1024)
open Mathri.Exp2 (E64Words)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

set_option linter.unusedTactic false in
private theorem evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-! ## The cell -/

section
variable {Γ : List Ty}

/-- The cell at `u`, context `[u, …]`. -/
def tgCellIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- y: [y, u, …]
  .note (.rem "Gamma(1 + u), |u| <= 1/2, as a double-double: y = 32*u, k = round(y), z = y - k,") <|
  .note (.rem "cell index k + 16; the two leading coefficients are double-doubles.") <|
  .let_ "y" (.mul64 (v# 0) (.f64 w32)) <|
  -- s: [s, y, u, …]
  .let_ "s" (.add64 (v# 0) (.f64 wMagic)) <|
  -- z: [z, s, y, u, …]
  .let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  -- i: [i, z, s, y, u, …]
  .let_ "i" (.iadd (.trunc (.bits64 (v# 1))) (.word 16#32)) <|
  -- c0h: [c0h, i, z, …]; c0l: [c0l, c0h, i, z, …]; c1h: [c1h, c0l, c0h, i, z, …]
  .let_ "c0h" (.ofBits64 (.table "" (tgT.getD 0 []) (v# 0))) <|
  .let_ "c0l" (.ofBits64 (.table "" (tgT.getD 1 []) (v# 1))) <|
  .let_ "c1h" (.ofBits64 (.table "" (tgT.getD 2 []) (v# 2))) <|
  -- z: [z, c1h, c0l, c0h, i, z, …]
  .let_ "z" (v# 4) <|
  -- r: [r, z, c1h, c0l, c0h, i, …]
  .let_ "r" (.add64 (.ofBits64 (.table "" (tgT.getD 3 []) (v# 4)))
    (.mul64 (v# 0) (hornerTIR (v# 0) (v# 4) (tgT.drop 4))))
  hddIR

theorem tgCellIR_evalP (pool : Nat → Binary32) (u : Binary64) (ρ : Env Γ) :
    (tgCellIR (Γ := Γ)).evalP pool (.cons u ρ) = ((tgGc u).1, (tgGc u).2, ()) := by
  rw [← evalM_nearest]
  simp only [tgCellIR, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  rfl

end

/-! ## The middle path -/

/-- The factor `k` of the chain, context `[l, h, pos, r, x, …]`. -/
def tgFacIR {Γ : List Ty} (k : ℕ) : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64 :=
  .ite (v# 2)
    (.ite (.lt64 (.f64 (facPA.getD k 0)) (v# 3)) (.sub64 (v# 4) (.f64 (facPC.getD k 0)))
      (.f64 wOne64))
    (.ite (.lt64 (v# 3) (.f64 (facNA.getD k 0))) (.sub64 (v# 4) (.f64 (facNC.getD k 0)))
      (.f64 wOne64))

/-- The chain of products, context `[l, h, pos, r, x, …]`. -/
def tgChainIR (nf : Bool) : List ℕ → {Γ : List Ty} →
    Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])
  | [], _ => .tcons (v# 1) (.tcons (v# 0) .tnil)
  | k :: ks, _ =>
    -- f: [f, l, h, pos, r, x, …]
    .note (.rem "Multiply the double-double (h, l) by the next factor f.") <|
    .let_ "f" (tgFacIR k) <|
    -- h': [h', f, l, h, pos, r, x, …]
    .let_ "hp" (.mul64 (v# 2) (v# 0)) <|
    -- l': [l', h', f, l, h, pos, r, x, …]
    .let_ "lp" (pdMAIR nf (v# 2) (v# 1) (pdTPIR nf (v# 3) (v# 1) (v# 0))) <|
    -- [l', h', pos, r, x, l', h', f, l, h, pos, r, x, …]
    .let_ "" (v# 7) <| .let_ "" (v# 7) <| .let_ "" (v# 7) <| .let_ "" (v# 4) <| .let_ "" (v# 4) <|
    tgChainIR nf ks

theorem tgChainIR_evalP (nf : Bool) (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (l h : Binary64) (pos : Bool) (r x : Binary64) (ρ : Env Γ),
      (tgChainIR nf ks).evalP pool (.cons l (.cons h (.cons pos (.cons r (.cons x ρ))))) =
        ((ddChain nf (h, l) (ks.map fun k => tgFac pos x r k)).1,
          (ddChain nf (h, l) (ks.map fun k => tgFac pos x r k)).2, ())
  | [], _, _, _, _, _, _, _ => rfl
  | k :: ks, _, l, h, pos, r, x, ρ => by
    simp only [tgChainIR, Exp.evalP, Env.get, pdMAIR_eval, pdTPIR_eval, tgChainIR_evalP nf pool ks,
      List.map_cons, ddChain]
    have hf : (tgFacIR k).evalP pool (.cons l (.cons h (.cons pos (.cons r (.cons x ρ))))) =
        tgFac pos x r k := by
      cases pos <;> simp only [tgFacIR, tgFac, Exp.evalP, Env.get]
    rw [hf]
    rfl

/-- The middle path, context `[x]`. -/
def tgMidIR (nf : Bool) : Exp [.f64] .f64 :=
  -- r: [r, x]; t: [t, r, x]
  .note (.rem "Middle path: r = round(x), t = x - r, then the cell of Gamma(1 + t).") <|
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .let_ "t" (.sub64 (v# 1) (v# 0)) <|
  -- [g2, g1, t, r, x]
  .unpack (names := ["g1", "g2"]) tgCellIR <|
  -- gh: [gh, g2, g1, t, r, x]; gl: [gl, gh, g2, g1, t, r, x]
  .let_ "gh" (.add64 (v# 1) (v# 0)) <|
  .let_ "gl" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- pos: [pos, gl, gh, g2, g1, t, r, x]
  .let_ "pos" (.expect (.lt64 (.f64 wHalf64) (v# 5)) true) <|
  -- h0: [h0, pos, gl, gh, g2, g1, t, r, x]; l0: [l0, h0, pos, gl, gh, g2, g1, t, r, x]
  .note (.rem "x >= 1/2 rounds to r >= 1: multiply the cell by factors; else divide it by them.") <|
  .let_ "h0" (.ite (v# 0) (v# 2) (v# 5)) <|
  .let_ "l0" (.ite (v# 1) (v# 2) (.f64 0)) <|
  -- [l0, h0, pos, r, x, l0, h0, pos, gl, gh, …]
  .let_ "" (v# 9) <| .let_ "" (v# 9) <| .let_ "" (v# 4) <| .let_ "" (v# 4) <| .let_ "" (v# 4) <|
  -- [pl, ph, l0, h0, pos, r, x, l0, h0, pos, gl, gh, g2, g1, t, r, x]
  .note (.rem "Up to eight factors x - k (r >= 1) or x + k (r <= -1); unused ones are 1.") <|
  .unpack (names := ["ph", "pl"]) (tgChainIR nf (List.range 8)) <|
  .ite (v# 4) (.add64 (v# 1) (v# 0)) <|
    -- (gh + gl)/(ph + pl): q1: [q1, pl, ph, l0, h0, pos, r, x, l0, h0, pos, gl, gh, …]
    .note (.rem "(gh + gl)/(ph + pl): q1 = gh/ph plus the residual divided by ph.") <|
    .let_ "q1" (.div64 (v# 11) (v# 1)) <|
    -- p: [p, q1, pl, ph, …]; e: [e, p, q1, pl, ph, …]
    .let_ "p" (.mul64 (v# 0) (v# 2)) <|
    .let_ "e" (pdTPIR nf (v# 1) (v# 3) (v# 0)) <|
    -- r': [r', e, p, q1, pl, ph, l0, h0, pos, r, x, l0, h0, pos, gl, gh, …]
    .let_ "rp" (.sub64 (.sub64 (v# 14) (v# 1)) (v# 0)) <|
    -- s: [s, r', e, p, q1, pl, ph, …]
    .let_ "s" (.sub64 (.add64 (v# 0) (v# 14)) (.mul64 (v# 3) (v# 4))) <|
    .add64 (v# 4) (.div64 (v# 0) (v# 6))

set_option maxRecDepth 100000 in
theorem tgMidIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) :
    (tgMidIR nf).evalP pool (.cons x .nil) = tgMid nf x := by
  simp only [tgMidIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgCellIR_evalP,
    tgChainIR_evalP, pdTPIR_eval]
  unfold tgMid tgG tgTt tgR ddDiv
  generalize tgGc (x - ((x + f64w wMagic) - f64w wMagic)) = g
  generalize hr : (x + f64w wMagic) - f64w wMagic = r
  by_cases hp : decide (f64w wHalf64 < r) = true <;>
    simp only [hp]
  all_goals rfl

/-! ## Stirling's series and the reflection -/

/-- `2^-56`, `8.5`, `172`, `184`, as words. -/
def wTiny64 : Nat := 0x3c70000000000000
def w85 : Nat := 0x4021000000000000
def w172 : Nat := 0x4065800000000000
def w184 : Nat := 0x4067000000000000

/-- The positive path: `2^(log2 Γ(x))`, as a magnitude word. -/
def tgPosW (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) : BitVec 64 :=
  tgExpW nf E (tgStir nf L x).1 (tgStir nf L x).2

/-- The positive path, context `[x]`, the power of two as the C function `ename`. -/
def tgPosIR (nf : Bool) (L : L64Words) (E : E64Words) (ename : String) : Exp [.f64] .u64 :=
  .note (.rem "x >= 8.5: log2 Gamma(x) = th + tl by Stirling's series, then 2 to that power.") <|
  .unpack (names := ["th", "tl"]) (tgStirIR nf L) (tgExpCall nf ename E (v# 1) (v# 0))

theorem tgPosIR_evalP (nf : Bool) (L : L64Words) (E : E64Words) (ename : String) (x : Binary64) :
    (tgPosIR nf L E ename).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      tgPosW nf L E x := by
  simp only [tgPosIR, Exp.evalP, tgStirIR_eval, tgExpCall_eval]
  rfl

/-- The sign of `Γ(x)`, `x = n + t` non-integer below `-8.5`, from the parity of `n` (the last bit of
`x + 1.5·2^52`) and the sign of `t`. -/
noncomputable def tgSign (x : Binary64) : BitVec 64 :=
  if decide (word64 (x + f64w wMagic) &&& 1#64 = 1#64) then
    (if decide (tgTt x < f64w wZero64) then 0#64 else 0x8000000000000000#64)
  else (if decide (tgTt x < f64w wZero64) then 0x8000000000000000#64 else 0#64)

/-- The negative path: `±2^(log2 |Γ(x)|)` from `-184` on (the magnitude, then the sign), `+0`
below. -/
noncomputable def tgNegW (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) : BitVec 64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 w184).toNat) then
    (tgExpW nf E (tgX nf L x).1 (tgX nf L x).2 &&& 0x7fffffffffffffff#64) ||| tgSign x
  else 0#64

section
variable {Γ : List Ty}

/-- `ddDiv`, context `[dl, dh, nl, nh, …]`. -/
def ddDivIR (nf : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- q1: [q1, dl, dh, nl, nh]; p: [p, q1, dl, dh, nl, nh]; e: [e, p, q1, dl, dh, nl, nh]
  .note (.rem "(nh + nl)/(dh + dl) as a double-double: q1 = nh/dh, then its residual by dh.") <|
  .let_ "q1" (.div64 (v# 3) (v# 1)) <|
  .let_ "p" (.mul64 (v# 0) (v# 2)) <|
  .let_ "e" (pdTPIR nf (v# 1) (v# 3) (v# 0)) <|
  -- r: [r, e, p, q1, dl, dh, nl, nh]
  .let_ "r" (.sub64 (.sub64 (v# 6) (v# 1)) (v# 0)) <|
  -- s: [s, r, e, p, q1, dl, dh, nl, nh]
  .let_ "s" (.sub64 (.add64 (v# 0) (v# 6)) (.mul64 (v# 3) (v# 4))) <|
  .tcons (v# 4) (.tcons (.div64 (v# 0) (v# 6)) .tnil)

theorem ddDivIR_evalP (nf : Bool) (pool : Nat → Binary32) (nh nl dh dl : Binary64) (ρ : Env Γ) :
    (ddDivIR nf).evalP pool (.cons dl (.cons dh (.cons nl (.cons nh ρ)))) =
      ((ddDiv nf nh nl dh dl).1, (ddDiv nf nh nl dh dl).2, ()) := by
  simp only [ddDivIR, Exp.evalP, Env.get, pdTPIR_eval]
  rfl

/-- `tgP`, context `[t, …]`. -/
def tgPIR (nf : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [g2, g1, t]; gh: [gh, g2, g1, t]; gl: [gl, gh, g2, g1, t]
  .note (.rem "Gamma(1 + t) * Gamma(1 - t) as a double-double, from the two cells.") <|
  .unpack (names := ["g1", "g2"]) tgCellIR <|
  .let_ "gh" (.add64 (v# 1) (v# 0)) <|
  .let_ "gl" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- [-t, gl, gh, g2, g1, t]; [g2', g1', -t, gl, gh, …]
  .let_ "mt" (.neg64 (v# 4)) <|
  .unpack (names := ["g1p", "g2p"]) tgCellIR <|
  -- gh': [gh', g2', g1', -t, gl, gh]; gl': [gl', gh', g2', g1', -t, gl, gh]
  .let_ "ghp" (.add64 (v# 1) (v# 0)) <|
  .let_ "glp" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- ph: [ph, gl', gh', g2', g1', -t, gl, gh]
  .let_ "ph" (.mul64 (v# 6) (v# 1)) <|
  .tcons (v# 0) (.tcons (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0))
    (.add64 (.mul64 (v# 7) (v# 1)) (.mul64 (v# 6) (v# 2)))) .tnil)

theorem tgPIR_evalP (nf : Bool) (pool : Nat → Binary32) (t : Binary64) (ρ : Env Γ) :
    (tgPIR nf).evalP pool (.cons t ρ) = ((tgP nf t).1, (tgP nf t).2, ()) := by
  simp only [tgPIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgCellIR_evalP, pdTPIR_eval]
  rfl

/-- `tgQ`, context `[x, …]`. -/
def tgQIR (nf : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- t: [t, x]; [p2, p1, t, x]
  .note (.rem "Reflection: Q = Gamma(1+t) Gamma(1-t) / (|t| * -x), t = x - round(x).") <|
  .let_ "t" (.sub64 (v# 0) (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic))) <|
  .unpack (names := ["p1", "p2"]) (tgPIR nf) <|
  -- at: [at, p2, p1, t, x]; dh: [dh, at, p2, p1, t, x]; dl: [dl, dh, at, p2, p1, t, x]
  .let_ "at" (.ite (.lt64 (v# 2) (.f64 wZero64)) (.neg64 (v# 2)) (v# 2)) <|
  .let_ "dh" (.mul64 (v# 0) (.neg64 (v# 4))) <|
  .let_ "dl" (pdTPIR nf (v# 1) (.neg64 (v# 5)) (v# 0)) <|
  -- [dl, dh, p2, p1, …]
  .let_ "" (v# 4) <| .let_ "" (v# 4) <| .let_ "" (v# 3) <| .let_ "" (v# 3) <|
  ddDivIR nf

theorem tgQIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (tgQIR nf).evalP pool (.cons x ρ) = ((tgQ nf x).1, (tgQ nf x).2, ()) := by
  simp only [tgQIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgPIR_evalP, pdTPIR_eval,
    ddDivIR_evalP]
  unfold tgQ tgAbs tgTt tgR
  generalize tgP nf (x - ((x + f64w wMagic) - f64w wMagic)) = p
  rfl

/-- `tgX`, context `[x, …]`. -/
def tgXIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [q2, q1, x]; the kernel at q1: [q1, 1024, q2, q1, x], [r2, r1, q1, 1024, q2, q1, x]
  .note (.rem "log2|Gamma(x)| = log2(Q) - log2 Gamma(-x), x <= -8.5; log2(Q) from q1 and q2/q1.") <|
  .unpack (names := ["q1", "q2"]) (tgQIR nf) <|
  .let_ "off" (.f64 w1024) <| .let_ "" (v# 2) <|
  .unpack (names := ["r1", "r2"]) (l64KerNIR nf L) <|
  -- hn: [hn, r2, r1, q1, 1024, q2, q1, x]; ln: [ln, hn, r2, r1, q1, 1024, q2, q1, x]
  .let_ "hn" (.add64 (v# 1) (v# 0)) <|
  .let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- c: [c, ln, hn, r2, r1, q1, 1024, q2, q1, x]
  .let_ "c" (.mul64 (.div64 (v# 6) (v# 7)) (.f64 wN1h)) <|
  -- [-x, c, ln, hn, …]; [sl, sh, -x, c, ln, hn, …]
  .let_ "mx" (.neg64 (v# 9)) <|
  .unpack (names := ["sh", "sl"]) (tgStirIR nf L) <|
  -- cb: [cb, sl, sh, -x, c, ln, hn]; big: [big, cb, sl, sh, -x, c, ln, hn]
  .note (.rem "Exact sum of the two exponents: add the larger first (two-sum).") <|
  .let_ "cb" (.lt64 (v# 5) (v# 1)) <|
  .let_ "big" (.ite (v# 0) (.neg64 (v# 2)) (v# 6)) <|
  -- sm: [sm, big, cb, sl, sh, -x, c, ln, hn]; Xh: [Xh, sm, big, cb, sl, sh, -x, c, ln, hn]
  .let_ "sm" (.ite (v# 1) (v# 7) (.neg64 (v# 3))) <|
  .let_ "Xh" (.add64 (v# 1) (v# 0)) <|
  .tcons (v# 0) (.tcons (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.sub64 (.sub64 (v# 8) (v# 7)) (v# 4))) .tnil)

set_option maxRecDepth 100000 in
theorem tgXIR_evalP (nf : Bool) (L : L64Words) (x : Binary64) (ρ : Env Γ) :
    (tgXIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((tgX nf L x).1, (tgX nf L x).2, ()) := by
  simp only [tgXIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgQIR_evalP, l64KerNIR_eval,
    tgStirIR_eval]
  unfold tgX tgLq
  generalize tgQ nf x = q
  generalize tgStir nf L (-x) = st
  rfl

end

/-- The negative path, context `[x]`, the power of two as the C function `ename`. -/
def tgNegIR (nf : Bool) (L : L64Words) (E : E64Words) (ename : String) : Exp [.f64] .u64 :=
  .note (.rem "x > -184: the magnitude 2^(Xh + Xl), then the sign of Gamma(x). Below, +0.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 w184)))
    (-- [Xl, Xh, x]
    .unpack (names := ["Xh", "Xl"]) (tgXIR nf L) <|
    .or (.and (tgExpCall nf ename E (v# 1) (v# 0)) (.word 0x7fffffffffffffff#64))
      (.note (.rem "Sign from the parity of round(x) and the sign of t = x - round(x).") <|
       .let_ "t" (.sub64 (v# 2) (.sub64 (.add64 (v# 2) (.f64 wMagic)) (.f64 wMagic))) <|
      -- [t, Xl, Xh, x]
      .ite (.eq (.and (.bits64 (.add64 (v# 3) (.f64 wMagic))) (.word 1#64)) (.word 1#64))
        (.ite (.lt64 (v# 0) (.f64 wZero64)) (.word 0#64) (.word 0x8000000000000000#64))
        (.ite (.lt64 (v# 0) (.f64 wZero64)) (.word 0x8000000000000000#64) (.word 0#64))))
    (.flag .underflow (.f64 1) (.word 0#64))

set_option maxRecDepth 100000 in
theorem tgNegIR_evalP (nf : Bool) (L : L64Words) (E : E64Words) (ename : String) (x : Binary64) :
    (tgNegIR nf L E ename).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      tgNegW nf L E x := by
  simp only [tgNegIR, Exp.evalP, Env.get, tgXIR_evalP, tgExpCall_eval]
  unfold tgNegW tgSign tgTt tgR
  rfl

/-! ## The shell -/

/-- `±∞` with the sign of the word `b`. -/
noncomputable def tgInf (b : BitVec 64) : Binary64 :=
  ofW64 (0x7ff0000000000000#64 ||| (b &&& 0x8000000000000000#64))

/-- The quiet NaN. -/
noncomputable def tgNaN : Binary64 := ofW64 0x7ff8000000000000#64

/-- **The binary64 `tgamma`** on the middle path `mid` (`2^-56 ≤ |x| < 8.5`), as its program
(`tgIRm`) computes it. -/
noncomputable def tgWm (mid : Binary64 → Binary64) (nf : Bool) (L : L64Words) (E : E64Words)
    (x : Binary64) : Binary64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c70000000000000#64).toNat) then
    (if decide (word64 x &&& 0x7fffffffffffffff#64 = 0#64) then tgInf (word64 x)
    else if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x0004000000000001#64).toNat)
      then tgInf (word64 x)
    else f64w wOne64 / x)
  else if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then
    (if decide (ofW64 (word64 x &&& 0x7fffffffffffffff#64) < f64w w85) then
      (if decide ((word64 x).toNat < (0x8000000000000000#64).toNat) then mid x
      else if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then mid x
      else tgNaN)
    else if decide ((word64 x).toNat < (0x8000000000000000#64).toNat) then
      (if decide (x < f64w w172) then ofW64 (tgPosW nf L E x)
      else ofW64 0x7ff0000000000000#64)
    else if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then ofW64 (tgNegW nf L E x)
    else tgNaN)
  else if decide (word64 x = 0xfff0000000000000#64) then tgNaN
  else x + x

/-- **The binary64 `tgamma_p0`**, as its program (`tgIR`) computes it. -/
noncomputable def tgW (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) : Binary64 :=
  tgWm (tgMid nf) nf L E x

/-- The program, context `[x]`: the C functions `mname` (the middle path, the program `midIR`),
`ename` (the power of two), `pname` and `qname` (Stirling's series, the reflection). -/
def tgIRm (midIR : Exp [.f64] .f64) (nf : Bool) (L : L64Words) (E : E64Words)
    (mname ename pname qname : String) : Exp [.f64] .f64 :=
  -- [b, x]; [a, b, x]
  .note (.rem "b = bits of x, a = bits of |x|. |x| < 2^-56: Gamma(x) = 1/x. Then the middle") <|
  .note (.rem "path") <|
  .note (.rem "below 8.5, Stirling above, the reflection for x <= -8.5.") <|
  .let_ "b" (.bits64 (v# 0)) <|
  .let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x3c70000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.or (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.ite (.ult (v# 0) (.word 0x0004000000000001#64))
        (.flag .overflow (.f64 0x7fe0000000000000)
          (.ofBits64 (.or (.word 0x7ff0000000000000#64)
            (.and (v# 1) (.word 0x8000000000000000#64)))))
        (.div64 (.f64 wOne64) (v# 2))))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.lt64 (.ofBits64 (v# 0)) (.f64 w85))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.call (ps := [.f64]) (params := ["x"]) mname .dontCare midIR (.tcons (v# 2) .tnil))
        (.ite (yNotIntDIR (v# 0))
          (.call (ps := [.f64]) (params := ["x"]) mname .dontCare midIR (.tcons (v# 2) .tnil))
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (.ite (.lt64 (v# 2) (.f64 w172))
        (.ofBits64 (.call (ps := [.f64]) (params := ["x"]) pname .dontCare (tgPosIR nf L E ename)
          (.tcons (v# 2) .tnil)))
        (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64))))
      (.ite (yNotIntDIR (v# 0))
        (.ofBits64 (.call (ps := [.f64]) (params := ["x"]) qname .dontCare (tgNegIR nf L E ename)
          (.tcons (v# 2) .tnil)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))
    (.ite (.eq (v# 1) (.word 0xfff0000000000000#64))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.add64 (v# 2) (v# 2))))

/-- The program on the middle path `tgMidIR` (`tgamma_p0`). -/
def tgIR (nf : Bool) (L : L64Words) (E : E64Words) (mname ename pname qname : String) :
    Exp [.f64] .f64 :=
  tgIRm (tgMidIR nf) nf L E mname ename pname qname

set_option maxRecDepth 100000 in
theorem tgIRm_evalP (midIR : Exp [.f64] .f64) (mid : Binary64 → Binary64)
    (hm : ∀ (y : Binary64) (ρ : Env []), midIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y ρ) = mid y)
    (nf : Bool) (L : L64Words) (E : E64Words) (mname ename pname qname : String) (x : Binary64) :
    (tgIRm midIR nf L E mname ename pname qname).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = tgWm mid nf L E x := by
  have hm' : ∀ ρ : Env [.f64], midIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      mid (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact hm y .nil
  have hp : ∀ ρ : Env [.f64], (tgPosIR nf L E ename).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tgPosW nf L E (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact tgPosIR_evalP nf L E ename y
  have hq : ∀ ρ : Env [.f64], (tgNegIR nf L E ename).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      tgNegW nf L E (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact tgNegIR_evalP nf L E ename y
  simp only [tgIRm, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hm', hp, hq, yNotIntDIR_eval]
  rfl

set_option maxRecDepth 100000 in
theorem tgIR_evalP (nf : Bool) (L : L64Words) (E : E64Words) (mname ename pname qname : String)
    (x : Binary64) :
    (tgIR nf L E mname ename pname qname).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = tgW nf L E x :=
  tgIRm_evalP _ _ (fun y ρ => by cases ρ; exact tgMidIR_evalP nf _ y) nf L E mname ename pname qname x

end Mathri.Tgamma
