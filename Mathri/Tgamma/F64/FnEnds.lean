/-
The binary64 `tgamma` from `8.5` up and from `-8.5` down as MathriIR programs (`Mathri.Tgamma.F64.Fn`):

* `tgPosIR`: Stirling's series and the power of two from `8.5` to `172` (`tgPosW`);
* `tgNegIR`: the reflection from `-184` to `-8.5` (`tgNegW`), `±0` below.
-/
module

public import Mathri.Tgamma.F64.FnMid

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval w1024)
open Mathri.Exp2 (E64Words)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

/-! ## Stirling's series and the reflection -/

/-- `2^-56`, `8.5`, `172`, `184`, as words. -/
def wTiny64 : Nat := 0x3c70000000000000
def w85 : Nat := 0x4021000000000000
def w172 : Nat := 0x4065800000000000
def w184 : Nat := 0x4067000000000000

/-- The positive path: `2^(log2 Γ(x))`, as a magnitude word. -/
def tgPosW (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) : BitVec 64 :=
  tgExpW nf E (tgStir nf L x).1 (tgStir nf L x).2

/-- A program of one binary64, on `v# 0`: in place, or as the C function `name`, which keeps the stack
frame of its caller small on wide vectors. -/
def outIR {t : Ty} (name : Option String) (p : ∀ {Δ : List Ty}, Exp (.f64 :: Δ) t)
    {Γ : List Ty} : Exp (.f64 :: Γ) t :=
  match name with
  | none => p
  | some s => .call (ps := [.f64]) (params := ["x"]) s .dontCare (p (Δ := [])) (.tcons (v# 0) .tnil)

theorem outIR_evalP {t : Ty} (name : Option String) (p : ∀ {Δ : List Ty}, Exp (.f64 :: Δ) t)
    (pool : Nat → Binary32) (y : Binary64)
    (h : ∀ {Δ : List Ty} (ρ : Env Δ), (p (Δ := Δ)).evalP pool (.cons y ρ) =
      (p (Δ := [])).evalP pool (.cons y .nil)) {Γ : List Ty} (ρ : Env Γ) :
    (outIR name p).evalP pool (.cons y ρ) = (p (Δ := Γ)).evalP pool (.cons y ρ) := by
  cases name with
  | none => rfl
  | some s => exact (h ρ).symm

/-- The positive path, context `[x]`, the power of two as the C function `ename`, Stirling's series as
that of `out "tgamma_stir"`, if given. -/
def tgPosIR (nf : Bool) (L : L64Words) (E : E64Words) (ename : String)
    (out : String → Option String := fun _ => none) : Exp [.f64] .u64 :=
  .note (.rem "x >= 8.5: log2 Gamma(x) = th + tl by Stirling's series, then 2 to that power.") <|
  .unpack (names := ["th", "tl"]) (outIR (out "tgamma_stir") (tgStirIR nf L)) (tgExpCall nf ename E (v# 1) (v# 0))

theorem tgPosIR_evalP (nf : Bool) (L : L64Words) (E : E64Words) (ename : String)
    (out : String → Option String) (x : Binary64) :
    (tgPosIR nf L E ename out).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      tgPosW nf L E x := by
  have h := outIR_evalP (Γ := []) (out "tgamma_stir") (tgStirIR nf L)
    (fun w => ExecFloat.Binary.ofNatBits w) x fun ρ => by rw [tgStirIR_eval, tgStirIR_eval]
  simp only [tgPosIR, Exp.evalP, h, tgStirIR_eval, tgExpCall_eval]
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
  .let_ "p1" (v# 4) <| .let_ "p2" (v# 4) <| .let_ "dh" (v# 3) <| .let_ "dl" (v# 3) <|
  ddDivIR nf

theorem tgQIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (tgQIR nf).evalP pool (.cons x ρ) = ((tgQ nf x).1, (tgQ nf x).2, ()) := by
  simp only [tgQIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgPIR_evalP, pdTPIR_eval,
    ddDivIR_evalP]
  unfold tgQ tgAbs tgTt tgR
  generalize tgP nf (x - ((x + f64w wMagic) - f64w wMagic)) = p
  rfl

/-- `tgX`, context `[x, …]`; `out`: the C functions for its parts `tgamma_quot` (`tgQ`) and
`tgamma_stir` (`tgStir`), if they get one each. -/
def tgXIR (nf : Bool) (L : L64Words) (out : String → Option String := fun _ => none) :
    Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [q2, q1, x]; the kernel at q1: [q1, 1024, q2, q1, x], [r2, r1, q1, 1024, q2, q1, x]
  .note (.rem "log2|Gamma(x)| = log2(Q) - log2 Gamma(-x), x <= -8.5; log2(Q) from q1 and q2/q1.") <|
  .unpack (names := ["q1", "q2"]) (outIR (out "tgamma_quot") (tgQIR nf)) <|
  .let_ "off" (.f64 w1024) <| .let_ "q1" (v# 2) <|
  .unpack (names := ["r1", "r2"]) (tgL2kIR nf L) <|
  -- hn: [hn, r2, r1, q1, 1024, q2, q1, x]; ln: [ln, hn, r2, r1, q1, 1024, q2, q1, x]
  .let_ "hn" (.add64 (v# 1) (v# 0)) <|
  .let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- c: [c, ln, hn, r2, r1, q1, 1024, q2, q1, x]
  .let_ "c" (.mul64 (.div64 (v# 6) (v# 7)) (.f64 wN1h)) <|
  -- [-x, c, ln, hn, …]; [sl, sh, -x, c, ln, hn, …]
  .let_ "mx" (.neg64 (v# 9)) <|
  .unpack (names := ["sh", "sl"]) (outIR (out "tgamma_stir") (tgStirIR nf L)) <|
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
theorem tgXIR_evalP (nf : Bool) (L : L64Words) (out : String → Option String) (x : Binary64)
    (ρ : Env Γ) :
    (tgXIR nf L out).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((tgX nf L x).1, (tgX nf L x).2, ()) := by
  have hq : ∀ {Δ : List Ty} (ρ : Env Δ), (outIR (out "tgamma_quot") (tgQIR nf)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = ((tgQ nf x).1, (tgQ nf x).2, ()) := fun ρ => by
    rw [outIR_evalP _ _ _ _ fun ρ => by rw [tgQIR_evalP, tgQIR_evalP]]; exact tgQIR_evalP ..
  have hs : ∀ {Δ : List Ty} (y : Binary64) (ρ : Env Δ), (outIR (out "tgamma_stir") (tgStirIR nf L)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons y ρ) =
        ((tgStir nf L y).1, (tgStir nf L y).2, ()) := fun y ρ => by
    rw [outIR_evalP _ _ _ _ fun ρ => by rw [tgStirIR_eval, tgStirIR_eval]]; exact tgStirIR_eval ..
  simp only [tgXIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgL2kIR_eval, hq, hs]
  unfold tgX tgLq
  generalize tgQ nf x = q
  generalize tgStir nf L (-x) = st
  rfl

end

/-- The negative path, context `[x]`, the power of two as the C function `ename`, and the parts of
`tgXIR` and itself (`tgamma_refl`) as those of `out`, if given. -/
def tgNegIR (nf : Bool) (L : L64Words) (E : E64Words) (ename : String)
    (out : String → Option String := fun _ => none) : Exp [.f64] .u64 :=
  .note (.rem "x > -184: the magnitude 2^(Xh + Xl), then the sign of Gamma(x). Below, +0.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word (BitVec.ofNat 64 w184)))
    (-- [Xl, Xh, x]
    .unpack (names := ["Xh", "Xl"]) (outIR (out "tgamma_refl") (tgXIR nf L out)) <|
    .or (.and (tgExpCall nf ename E (v# 1) (v# 0)) (.word 0x7fffffffffffffff#64))
      (.note (.rem "Sign from the parity of round(x) and the sign of t = x - round(x).") <|
       .let_ "t" (.sub64 (v# 2) (.sub64 (.add64 (v# 2) (.f64 wMagic)) (.f64 wMagic))) <|
      -- [t, Xl, Xh, x]
      .ite (.eq (.and (.bits64 (.add64 (v# 3) (.f64 wMagic))) (.word 1#64)) (.word 1#64))
        (.ite (.lt64 (v# 0) (.f64 wZero64)) (.word 0#64) (.word 0x8000000000000000#64))
        (.ite (.lt64 (v# 0) (.f64 wZero64)) (.word 0x8000000000000000#64) (.word 0#64))))
    (.flag .underflow (.f64 1) (.word 0#64))

set_option maxRecDepth 100000 in
theorem tgNegIR_evalP (nf : Bool) (L : L64Words) (E : E64Words) (ename : String)
    (out : String → Option String) (x : Binary64) :
    (tgNegIR nf L E ename out).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      tgNegW nf L E x := by
  have hX := outIR_evalP (Γ := []) (out "tgamma_refl") (tgXIR nf L out) _ x fun ρ => by
    rw [tgXIR_evalP, tgXIR_evalP]
  simp only [tgNegIR, Exp.evalP, Env.get, hX, tgXIR_evalP, tgExpCall_eval]
  unfold tgNegW tgSign tgTt tgR
  rfl

end Mathri.Tgamma
