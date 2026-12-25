/-
The core of the correctly rounded binary64 `compoundn` as a MathriIR program (`cncMagWIR`), on `x`
(`-1 < x < ∞`, `x ≠ 0`) and the word of `n ≠ 0`; the shell is `compoundn_p0`'s
(`Mathri.Compoundn.compoundnIR`):

    |x| < 2^-126   → 1                         (|n·log2(1 + x)| < 2^-62)
    n = 1          → RN(1 + x)
    otherwise      → hn, ln, th, tl as `compoundn_p0`'s (`Mathri.Compoundn.cnHLIR`, `gTh`, `gTl`),
                     then `pow_cr`'s steps from th, tl on (`Mathri.Pow.pcBodyW`), with the accurate
                     path `compoundn_accurate(x, n)`

`compoundn_accurate` (cold): `X`, `T` (`Mathri.Log1p.log1pTIR`), `q0 = 2/m` (`m` the significand
of `X`), then `compoundn_accurate_word` (`Mathri.Compoundn.cnAccIR`) on `x`, `X`, `T`, `q0`, `n`.
Its word is the result, or (top bit set) the upper neighbour `u` of a midpoint `G` within
`2^-248`; then, with `pow_eq` (`Mathri.Rootn.powEqIR`):

    T = 0 and X^n = G     → the even one of u - 1, u       ((1 + x)^n = G)
    x > 0 and x^n = G     → u for n > 0, u - 1 for n < 0   ((1 + x)^n on that side, `cn_side`)
    otherwise             → a failure reporting x and RN(n)
-/
module

public import Mathri.Compoundn.F64.Fn
public import Mathri.Compoundn.F64.Core
public import Mathri.Rootn.F64.IN.Fn
import Mathri.Pow.F64.CR.FnEval
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow Mathri.Rootn
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words wMinN)
open Mathri.Exp2 (E64Words)

/-! ## The program -/

/-- `2^-126`: below, `(1 + x)^n` rounds to `1` and lies on the side of `sign(n·x)`. -/
def wTiny126 : Nat := 0x3810000000000000

/-- `X`, `T`, `q0` from `x`, on `[n, x]`: pushes `[q0, T, X, ax, x]`, then `k`. -/
def cnXTQIR {t : Ty} (k : Exp [.f64, .f64, .f64, .u64, .f64, .u64, .f64] t) : Exp [.u64, .f64] t :=
  -- [x, n, x]; ax: [ax, x, n, x]
  .note (.rem "X + T = 1 + x exactly, with X = 1 + x rounded; q0 = 2/m for m the significand") <|
  .note (.rem "of X in [1, 2).") <|
  .let_ "x" (v# 1)
  (.let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [T, X, ax, x, n, x]
  (.unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
  -- q0: [q0, T, X, ax, x, n, x]
  (.let_ "q0" (.div64 (.f64 0x4000000000000000)
      (.ofBits64 (.or (.and (.bits64 (v# 1)) (.word 0xfffffffffffff#64))
          (.word 0x3ff0000000000000#64))))
  k)))

/-- The midpoint's `gM` between the words `u - 1` and `u`. -/
def midMIR {Γ : List Ty} (u : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (peMIR (.isub u (.word 1#64)))
    (.shlv (peMIR u)
      (.isub (.ite (.ult (.shr u 52) (.word 1#64)) (.word 1#64) (.shr u 52))
        (.ite (.ult (.shr (.isub u (.word 1#64)) 52) (.word 1#64)) (.word 1#64)
          (.shr (.isub u (.word 1#64)) 52))))

/-- The midpoint's `gE + 4096 = max(e(u - 1), 1) - 1076 + 4096`. -/
def midEIR {Γ : List Ty} (u : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.ite (.ult (.shr (.isub u (.word 1#64)) 52) (.word 1#64)) (.word 1#64)
    (.shr (.isub u (.word 1#64)) 52)) (.word 3020#64)

/-- The accurate path's function, on `[n, x]`. -/
def cncAccBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) : Exp [.u64, .f64] .u64 :=
  cnXTQIR
  -- aw: [q0, T, X, ax, x, n, x]
  (.note (.rem "\naw is the result, or, with its top bit set, the upper neighbor u of a") <|
   .note (.rem "midpoint G that (1 + x)^n is too close to (within 2^-248).") <|
   .let_ "aw" (.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := ["n", "q0", "T", "X", "x"])
      (if nf then "compoundn_accurate_word_nofma" else "compoundn_accurate_word") .dontCare acc
    (.tcons (v# 5) (.tcons (.bits64 (v# 0)) (.tcons (.bits64 (v# 1)) (.tcons (.bits64 (v# 2))
      (.tcons (.bits64 (v# 4)) .tnil))))))
  -- u: [aw, q0, T, X, ax, x, n, x]
  (.let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- r: [u, aw, q0, T, X, ax, x, n, x]
  (.note (.rem "\nDecide at the midpoint exactly. If (1 + x)^n = G (T = 0, X^n = G), round to") <|
   .note (.rem "even. If x > 0 and x^n = G, (1 + x)^n is above G for n > 0, below for n < 0.") <|
   .note (.rem "Otherwise fail.") <|
   .let_ "r" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
    (.ite (.eq (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)) (.word 0#64))
      (.ite (.eq (powEqCallIR eq (.bits64 (v# 4)) (v# 7) (midMIR (v# 0)) (midEIR (v# 0)))
          (.word 1#64))
        (.ite (.eq (.and (v# 0) (.word 1#64)) (.word 0#64)) (v# 0) (.isub (v# 0) (.word 1#64)))
        (.ite (.ult (.bits64 (v# 6)) (.word 0x8000000000000000#64))
          (.ite (.eq (powEqCallIR eq (.bits64 (v# 6)) (v# 7) (midMIR (v# 0)) (midEIR (v# 0)))
              (.word 1#64))
            (.ite (.ult (v# 7) (.word 0x8000000000000000#64)) (v# 0) (.isub (v# 0) (.word 1#64)))
            (.fail (.tcons (v# 6) (.tcons (.cvt64 (v# 7)) .tnil))))
          (.fail (.tcons (v# 6) (.tcons (.cvt64 (v# 7)) .tnil)))))
      (.ite (.ult (.bits64 (v# 6)) (.word 0x8000000000000000#64))
        (.ite (.eq (powEqCallIR eq (.bits64 (v# 6)) (v# 7) (midMIR (v# 0)) (midEIR (v# 0)))
            (.word 1#64))
          (.ite (.ult (v# 7) (.word 0x8000000000000000#64)) (v# 0) (.isub (v# 0) (.word 1#64)))
          (.fail (.tcons (v# 6) (.tcons (.cvt64 (v# 7)) .tnil))))
        (.fail (.tcons (v# 6) (.tcons (.cvt64 (v# 7)) .tnil)))))
    (v# 1))
  -- [r, u, aw, …]
  (.note (.rem "Raise the overflow or underflow exception.") <|
   .ite (.ult (.word 0x7fefffffffffffff#64) (v# 0))
    (.flag .overflow (.f64 0x7fe0000000000000) (v# 0))
    (.ite (.ult (v# 0) (.word 0x0010000000000001#64)) (.flag .underflow (.f64 1) (v# 0)) (v# 0))))))

/-- The call of the accurate path on `x`, `n`. -/
def cncAccIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64) (eq : Exp [.u64, .u64,
    .u64, .u64]
    .u64)
    {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .u64]) (params := ["x", "n"])
      (if nf then "compoundn_accurate_nofma" else "compoundn_accurate") .cold
      (cncAccBodyIR nf acc eq) (.tcons x (.tcons n
      .tnil))

/-- The steps from `th`, `tl` on, as `pow_cr`'s, on
`[tl, th, c, th0, nl, be, u, nh, ln, hn, ax, x, ax, n, x]`. -/
def cncBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .u64, .f64, .u64, .u64, .f64]
      .u64 :=
  .note (.rem "2^(th + tl): +inf from th = 1025, 0 up to th = -1076. The fast path serves") <|
  .note (.rem "-1021 < th < 1023; the rest takes the accurate path.") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023))
          (.note (.rem "\n(thp, fl, sb) is the reduced 2^th; flp adds the effect of tl; e") <|
           .note (.rem "bounds the error.") <|
           .let_ "" (v# 1)
          (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
          (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
          (.let_ "e" (.mul64 (v# 3)
              (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64)))
                  (.f64 wZ63)
                (.f64 wZ62)))
          (.note (.rem "lb and ub are the ends of the result's significand. If they round") <|
           .note (.rem "equally, add the exponent; else take the accurate path.") <|
           .let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
          -- ub: [lb, e, fl', sb, fl, th', th, tl, th, c, th0, nl, be, u, nh, ln, hn, ax, x, ax, n,
          -- x]
          (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
          (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
            (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52))
            (cncAccIR nf acc eq (v# 22) (v# 21)))))))))
          (cncAccIR nf acc eq (v# 14) (v# 13)))
        (cncAccIR nf acc eq (v# 14) (v# 13)))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))

/-- `hn`, `ln`, `th`, `tl` as `compoundn_p0`'s (`cnMagIR`), context `[n, x]`, then `k` on
`[tl, th, c, th0, nl, be, u, nh, ln, hn, ax, x, ax, n, x]`. -/
def cnThTlIR (nf : Bool) (L : L64Words) {t : Ty}
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .u64, .f64, .u64, .u64,
        .f64] t) :
    Exp [.u64, .f64] t :=
  .note (.rem "hn + ln = log2(1 + x) as a double-double.") <|
  .let_ "ax" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "" (v# 2) (.let_ "" (v# 1)
  (.unpack (names := ["hn", "ln"]) (cnHLIR nf L)
  (.note (.rem "\nn = nh + nl: nh = (double)n, nl the rest, nonzero only for |n| >= 2^53.") <|
   .let_ "nh" (.cvt64 (v# 5))
  (.let_ "u" (.bits64 (v# 0))
  (.let_ "be" (.and (.shr (v# 0) 52) (.word 0x7ff#64))
  (.let_ "nl" (.ite (.ult (.word 1075#64) (v# 0))
      (.cvt64 (.isub (v# 8)
        (.ite (.eq (.shr (v# 1) 63) (.word 1#64))
          (.isub (.word 0#64) (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64))
            (.word 0x10000000000000#64)) (.isub (v# 0) (.word 1075#64))))
          (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
            (.isub (v# 0) (.word 1075#64))))))
      (.ofBits64 (.word 0#64)))
  (.note (.rem "th + tl = (nh + nl)*(hn + ln), that is n*log2(1 + x).") <|
   .let_ "th0" (.mul64 (v# 3) (v# 5))
  (.let_ "c" (.mul64 (v# 1) (v# 6))
  (.let_ "th" (.add64 (v# 1) (v# 0))
  (.let_ "tl" (.add64 (.add64 (pdTPIR nf (v# 6) (v# 8) (v# 2)) (.mul64 (v# 6) (v# 7)))
    (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)))
  k)))))))))))

/-- **The core of `compoundn_cr`**, context `[n, x]`. -/
def cncMagWIR (nf : Bool) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) : Exp [.u64, .f64]
        .u64 :=
  .note (.rem "(1 + x)^n. For |x| < 2^-126 it rounds to 1.") <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word
      (BitVec.ofNat 64 wTiny126)))
    (.word 0x3ff0000000000000#64)
    (.note (.rem "n = 1: 1 + x, rounded.") <|
     .ite (.eq (v# 0) (.word 1#64)) (.bits64 (.add64 (.f64 0x3ff0000000000000) (v# 1)))
      (.and (cnThTlIR nf L (cncBodyIR nf acc eq E)) (.word 0x7fffffffffffffff#64)))

/-- The call of the core on `(x, n)`, as the C function `name`. -/
def cncCallIR (nf : Bool) (name : String) (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) {Γ : List Ty}
    (x : Exp Γ .f64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot (cncMagWIR nf acc eq L E)
    (.tcons x (.tcons n .tnil))

/-! ## The models -/

/-- `q0 = 2/m` for `X`. -/
def cnQ0 (X : Binary64) : Binary64 :=
  d64 0x4000000000000000 / ofW64 ((word64 X &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64)

section
variable (pool : Nat → Binary32)

/-- The accurate word program on `x`, `n`. -/
noncomputable def cncAccF (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64) (x : Binary64)
    (n : BitVec 64) :
    BitVec 64 :=
  acc.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
    (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil)))))

/-- The biased exponent at least `1` of the word `u`. -/
def beW (u : BitVec 64) : BitVec 64 := if decide ((u >>> 52).toNat < 1) then 1#64 else u >>> 52

/-- The midpoint's `gM` below `u`: `peM(u - 1) + peM(u)·2^(e(u) - e(u - 1))`. -/
def midMW (u : BitVec 64) : BitVec 64 :=
  peMW (u - 1#64) + (peMW u <<< ((beW u - beW (u - 1#64)).toNat % 64))

/-- The midpoint's `gE + 4096`. -/
def midEW (u : BitVec 64) : BitVec 64 := beW (u - 1#64) + 3020#64

/-- `B^n = G` on the words, by the exact check `eq`, `G` the midpoint below `u`. -/
def cnEqMid (eq : Exp [.u64, .u64, .u64, .u64] .u64) (bw n u : BitVec 64) : Bool :=
  decide (eq.evalP pool (.cons bw (.cons n (.cons (midMW u) (.cons (midEW u) .nil)))) = 1#64)

/-- **The accurate path's word**, after the exact path (`0` where it fails). -/
noncomputable def cncAcW (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  let aw := cncAccF pool acc x n
  let u := aw &&& 0x7fffffffffffffff#64
  let T := (Mathri.Log1p.log1pT x).2
  if decide ((0x7fffffffffffffff#64).toNat < aw.toNat) then
    (if decide ((word64 T &&& 0x7fffffffffffffff#64) = 0#64) ∧
        cnEqMid pool eq (word64 (Mathri.Log1p.log1pT x).1) n u then
      (if decide ((u &&& 1#64) = 0#64) then u else u - 1#64)
    else if decide ((word64 x).toNat < (0x8000000000000000#64).toNat) ∧ cnEqMid pool eq
        (word64 x) n u
    then (if decide (n.toNat < (0x8000000000000000#64).toNat) then u else u - 1#64)
    else 0#64)
  else aw

/-- **Where the accurate path fails.** -/
noncomputable def cncAcFails (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (x : Binary64) (n : BitVec 64) : Bool :=
  let aw := cncAccF pool acc x n
  let u := aw &&& 0x7fffffffffffffff#64
  let T := (Mathri.Log1p.log1pT x).2
  decide ((0x7fffffffffffffff#64).toNat < aw.toNat) &&
    !(decide ((word64 T &&& 0x7fffffffffffffff#64) = 0#64) &&
        cnEqMid pool eq (word64 (Mathri.Log1p.log1pT x).1) n u) &&
    !(decide ((word64 x).toNat < (0x8000000000000000#64).toNat) && cnEqMid pool eq (word64 x) n u)

end

/-- **The core's word**. -/
noncomputable def cncMagW (nf : Bool) (L : L64Words) (E : E64Words)
    (acW : Binary64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : BitVec 64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) then 0x3ff0000000000000#64
  else if decide (n = 1#64) then word64 (d64 0x3ff0000000000000 + x)
  else pcBodyW nf E (acW x n) (cnTh nf L x (cvt64F n) (pnNl n)) (cnTl nf L x (cvt64F n)
      (pnNl n)) &&&
    0x7fffffffffffffff#64

/-- **Where the core fails**. -/
noncomputable def cncMagFails (nf : Bool) (L : L64Words) (E : E64Words)
    (acF : Binary64 → BitVec 64 → Bool) (x : Binary64) (n : BitVec 64) : Bool :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126) then false
  else if decide (n = 1#64) then false
  else pcBodyFails nf E (acF x n) (cnTh nf L x (cvt64F n) (pnNl n)) (cnTl nf L x (cvt64F n)
      (pnNl n))

/-! ## The program computes the models -/

section
variable (pool : Nat → Binary32)

theorem peMIR_evalP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (peMIR a).evalP pool ρ = peMW (a.evalP pool ρ) := by
  unfold peMIR peMW
  simp only [Exp.evalP]
  rfl

private theorem midMIR_evalP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (midMIR a).evalP pool ρ = midMW (a.evalP pool ρ) := by
  unfold midMIR midMW beW
  simp only [Exp.evalP, peMIR_evalP]
  rfl

private theorem midEIR_evalP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (midEIR a).evalP pool ρ = midEW (a.evalP pool ρ) := by
  unfold midEIR midEW beW
  simp only [Exp.evalP]
  rfl

theorem peMIR_failsP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (peMIR a).failsP pool ρ = a.failsP pool ρ := by
  simp [peMIR, Exp.failsP]

private theorem midMIR_failsP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (midMIR a).failsP pool ρ = a.failsP pool ρ := by
  cases h : a.failsP pool ρ <;> simp [midMIR, Exp.failsP, Exp.evalP, peMIR_failsP, h]

private theorem midEIR_failsP {Γ : List Ty} (a : Exp Γ .u64) (ρ : Env Γ) :
    (midEIR a).failsP pool ρ = a.failsP pool ρ := by
  simp [midEIR, Exp.failsP]

set_option maxRecDepth 100000 in
private theorem cncAccIR_evalP (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64)
    (ρ : Env Γ) :
    (cncAccIR nf acc eq x n).evalP pool ρ =
      cncAcW pool acc eq (x.evalP pool ρ) (n.evalP pool ρ) := by
  show (cncAccBodyIR nf acc eq).evalP pool
    (.cons (n.evalP pool ρ) (.cons (x.evalP pool ρ) .nil)) = _
  generalize x.evalP pool ρ = x, n.evalP pool ρ = n
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : Mathri.Log1p.log1pTIR.evalP pool (.cons (word64 x &&& 0x7fffffffffffffff#64)
      (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := hL
  simp only [cncAccBodyIR, cnXTQIR, Exp.evalP, Env.get, hL', Env.pushT, List.reverseAux,
    powEqCallIR, midMIR_evalP, midEIR_evalP]
  have hw : ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = word64 y :=
    fun _ => rfl
  have ho : ∀ w : BitVec 64, (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = ofW64 w :=
    fun _ => rfl
  have h2 : (ExecFloat.Binary.ofNatBits 4611686018427387904 : Binary64) =
      d64 0x4000000000000000 := rfl
  simp only [hw, ho, h2]
  have hq : ∀ X : Binary64, d64 0x4000000000000000 /
      ofW64 (word64 X &&& 4503599627370495#64 ||| 4607182418800017408#64) = cnQ0 X :=
    fun _ => rfl
  simp only [hq]
  have hc : acc.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil))))) = cncAccF pool acc x n := rfl
  simp only [hc, ite_self]
  unfold cncAcW cnEqMid
  generalize cncAccF pool acc x n = aw
  dsimp only [ofW64]
  generalize Exp.evalP pool eq (.cons (word64 (Mathri.Log1p.log1pT x).1) (.cons n
    (.cons (midMW (aw &&& 9223372036854775807#64))
      (.cons (midEW (aw &&& 9223372036854775807#64)) .nil)))) = eT
  generalize Exp.evalP pool eq (.cons (word64 x) (.cons n
    (.cons (midMW (aw &&& 9223372036854775807#64))
      (.cons (midEW (aw &&& 9223372036854775807#64)) .nil)))) = ex
  by_cases h1 : (0x7fffffffffffffff#64).toNat < aw.toNat <;>
  by_cases h2 : word64 (Mathri.Log1p.log1pT x).2 &&& 9223372036854775807#64 = 0#64 <;>
  by_cases h3 : eT = 1#64 <;>
  by_cases h4 : (word64 x).toNat < (9223372036854775808#64).toNat <;>
  by_cases h5 : ex = 1#64 <;>
  simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    and_true, and_false, decide_eq_true_eq] <;> rfl

set_option maxRecDepth 100000 in
private theorem cncAccIR_failsP {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64)
    (ρ : Env Γ) :
    (cncAccIR nf acc eq x n).failsP pool ρ =
      (x.failsP pool ρ || n.failsP pool ρ ||
        cncAcFails pool acc eq (x.evalP pool ρ) (n.evalP pool ρ)) := by
  show (x.failsP pool ρ || (n.failsP pool ρ || false) || (cncAccBodyIR nf acc eq).failsP pool
    (.cons (n.evalP pool ρ) (.cons (x.evalP pool ρ) .nil))) = _
  rw [Bool.or_false]
  congr 1
  generalize x.evalP pool ρ = x, n.evalP pool ρ = n
  have hL := Mathri.Log1p.log1pTIR_eval (Γ := [.u64, .f64]) pool x (.cons n (.cons x .nil))
  have hL' : Mathri.Log1p.log1pTIR.evalP pool (.cons (word64 x &&& 0x7fffffffffffffff#64)
      (.cons x (.cons n (.cons x .nil)))) =
      ((Mathri.Log1p.log1pT x).1, (Mathri.Log1p.log1pT x).2, ()) := hL
  have hF : (Mathri.Log1p.log1pTIR (Γ := [.u64, .f64])).failsP pool
      (.cons (word64 x &&& 0x7fffffffffffffff#64) (.cons x (.cons n (.cons x .nil)))) = false :=
    Exp.failsP_of_hasFail pool _ rfl _
  have hw : ∀ y : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) = word64 y :=
    fun _ => rfl
  have ho : ∀ w : BitVec 64, (ExecFloat.Binary.ofNatBits w.toNat : Binary64) = ofW64 w :=
    fun _ => rfl
  have h2 : (ExecFloat.Binary.ofNatBits 4611686018427387904 : Binary64) =
      d64 0x4000000000000000 := rfl
  have hq : ∀ X : Binary64, d64 0x4000000000000000 /
      ofW64 (word64 X &&& 4503599627370495#64 ||| 4607182418800017408#64) = cnQ0 X :=
    fun _ => rfl
  have hc : acc.evalP pool (.cons (word64 x) (.cons (word64 (Mathri.Log1p.log1pT x).1)
      (.cons (word64 (Mathri.Log1p.log1pT x).2) (.cons (word64 (cnQ0 (Mathri.Log1p.log1pT x).1))
      (.cons n .nil))))) = cncAccF pool acc x n := rfl
  simp only [cncAccBodyIR, cnXTQIR, Exp.failsP, Exp.evalP, Env.get, hL', hF, hacc, heq,
    Env.pushT, List.reverseAux, powEqCallIR, midMIR_evalP, midEIR_evalP, midMIR_failsP,
    midEIR_failsP, Bool.false_or, Bool.or_false, ite_self, hw, ho, h2, hq, hc]
  unfold cncAcFails cnEqMid
  generalize cncAccF pool acc x n = aw
  dsimp only [ofW64]
  generalize Exp.evalP pool eq (.cons (word64 (Mathri.Log1p.log1pT x).1) (.cons n
    (.cons (midMW (aw &&& 9223372036854775807#64))
      (.cons (midEW (aw &&& 9223372036854775807#64)) .nil)))) = eT
  generalize Exp.evalP pool eq (.cons (word64 x) (.cons n
    (.cons (midMW (aw &&& 9223372036854775807#64))
      (.cons (midEW (aw &&& 9223372036854775807#64)) .nil)))) = ex
  by_cases h1 : (0x7fffffffffffffff#64).toNat < aw.toNat <;>
  by_cases h2 : word64 (Mathri.Log1p.log1pT x).2 &&& 9223372036854775807#64 = 0#64 <;>
  by_cases h3 : eT = 1#64 <;>
  by_cases h4 : (word64 x).toNat < (9223372036854775808#64).toNat <;>
  by_cases h5 : ex = 1#64 <;>
  simp only [h1, h2, h3, h4, h5, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false]

set_option maxRecDepth 100000 in
/-- `cnHLIR_eval` in any constant pool. -/
theorem cnHLIR_evalP (L : L64Words) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (cnHLIR nf L (Γ := Γ)).evalP pool (.cons (absW x) (.cons x ρ)) =
      ((cnHLWord nf L x).1, (cnHLWord nf L x).2, ()) := by
  unfold cnHLIR cnHLWord
  by_cases hs : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true hs, ite_true,
      fmsNIR_eval]
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_false hs,
      Bool.false_eq_true, ite_false, Mathri.Log1p.log1pTIR_eval, Mathri.Log2.l64KerNIR_eval]

set_option maxRecDepth 100000 in
/-- `cnHLWord` is `cnHL` (as in `Mathri.Compoundn.F64.P0.Spec`). -/
theorem cnHLWord_cnHL (L : L64Words) (x : Binary64) : cnHLWord nf L x = cnHL nf L x := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 (word64 (Mathri.Log1p.log1pT x).1)))
      = word64 (Mathri.Log1p.log1pT x).1 := word64_ofW64 _
  unfold cnHLWord cnHL cnHL0 cnSm cnMn cnC pdLn pdHn pdLog Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hs : (absW x).toNat < wSmall
  · have hs' : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat := hs
    simp only [hs, hs', decide_true, ite_true]
  · have hs' : ¬ (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat := hs
    have h7 : (0x7fd0000000000000#64).toNat = 0x7fd0000000000000 := rfl
    simp only [hs, hs', h7, decide_false, ite_false, Bool.false_eq_true, decide_eq_true_eq]
    split_ifs <;> dsimp only

set_option maxRecDepth 100000 in
private theorem cncBodyIR_eval (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (E : E64Words)
    (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn : Binary64) (ax : BitVec 64)
    (x : Binary64) (ax' n : BitVec 64) (y : Binary64) :
    (cncBodyIR nf acc eq E).evalP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons ax (.cons x (.cons ax'
      (.cons n (.cons y .nil))))))))))))))) =
      pcBodyW nf E (cncAcW pool acc eq y n) th tl := by
  unfold pcBodyW pcW pcLo pcHi pcWid pdFl
  simp only [cncBodyIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, 
    ofBits_abs, pdMAIR_eval, cncAccIR_evalP]

set_option maxRecDepth 100000 in
private theorem cncBodyIR_fails {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) (E : E64Words)
    (tl th c th0 nl : Binary64) (be u : BitVec 64) (nh ln hn : Binary64) (ax : BitVec 64)
    (x : Binary64) (ax' n : BitVec 64) (y : Binary64) :
    (cncBodyIR nf acc eq E).failsP pool (.cons tl (.cons th (.cons c (.cons th0 (.cons nl
      (.cons be (.cons u (.cons nh (.cons ln (.cons hn (.cons ax (.cons x (.cons ax'
      (.cons n (.cons y .nil))))))))))))))) =
      pcBodyFails nf E (cncAcFails pool acc eq y n) th tl := by
  unfold pcBodyFails pcLo pcHi pcWid pdFl
  simp only [cncBodyIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    pdEKIR_eval, pdEKIR_nf, ofBits_abs, Bool.false_or, Bool.or_false, pdMAIR_eval,
    pdMAIR_fails, cncAccIR_failsP pool hacc heq]

set_option maxRecDepth 100000 in
theorem cncMagWIR_eval (acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (eq : Exp [.u64, .u64, .u64, .u64] .u64) (L : L64Words) (E : E64Words) (x : Binary64)
    (n : BitVec 64) :
    (cncMagWIR nf acc eq L E).evalP pool (.cons n (.cons x .nil)) =
      cncMagW nf L E (cncAcW pool acc eq) x n := by
  have hc := cnHLIR_evalP (nf := nf) pool L (Γ := [.u64, .u64, .f64]) x
    (.cons (absW x) (.cons n (.cons x .nil)))
  have ha : word64 x &&& 0x7fffffffffffffff#64 = absW x := rfl
  unfold cncMagWIR cncMagW
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · have htb : (word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.evalP, Env.get, decide_eq_true htb, decide_eq_true ht, ite_true]
  · have htb : ¬(word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.evalP, Env.get, decide_eq_false htb, decide_eq_false ht, Bool.false_eq_true,
      ite_false]
    by_cases h1 : n = 1#64
    · simp only [decide_eq_true h1, ite_true]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, cnThTlIR, Exp.evalP,
        Env.get, Env.pushT, List.reverseAux, ha, hc, pdTPIR_eval]
      rw [cncBodyIR_eval]
      unfold cnTl cnTh
      rw [← cnHLWord_cnHL]
      rfl

theorem cncMagWIR_fails {acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    {eq : Exp [.u64, .u64, .u64, .u64] .u64} (hacc : ∀ ρ, acc.failsP pool ρ = false)
    (heq : ∀ ρ, eq.failsP pool ρ = false) (L : L64Words) (E : E64Words) (x : Binary64)
    (n : BitVec 64) :
    (cncMagWIR nf acc eq L E).failsP pool (.cons n (.cons x .nil)) =
      cncMagFails nf L E (cncAcFails pool acc eq) x n := by
  have hF : ∀ (Γ : List Ty) (ρ : Env (.u64 :: .f64 :: Γ)),
      (cnHLIR nf L (Γ := Γ)).failsP pool ρ = false :=
    fun _ ρ => Exp.failsP_of_hasFail pool _ (by cases nf <;> rfl) ρ
  have hc := cnHLIR_evalP (nf := nf) pool L (Γ := [.u64, .u64, .f64]) x
    (.cons (absW x) (.cons n (.cons x .nil)))
  have ha : word64 x &&& 0x7fffffffffffffff#64 = absW x := rfl
  unfold cncMagWIR cncMagFails
  by_cases ht : (word64 x &&& 0x7fffffffffffffff#64).toNat < wTiny126
  · have htb : (word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_true htb, decide_eq_true ht, ite_true,
      Bool.false_or]
  · have htb : ¬(word64 x &&& 0x7fffffffffffffff#64).toNat <
        (BitVec.ofNat 64 wTiny126).toNat := ht
    simp only [Exp.failsP, Exp.evalP, Env.get, decide_eq_false htb, decide_eq_false ht,
      Bool.false_eq_true, ite_false]
    by_cases h1 : n = 1#64
    · simp only [decide_eq_true h1, ite_true, Bool.false_or]
    · simp only [decide_eq_false h1, Bool.false_eq_true, ite_false, cnThTlIR, Exp.failsP,
        Exp.evalP, Env.get, Env.pushT, List.reverseAux, ha, hc, hF, pdTPIR_eval, pdTPIR_fails,
        ite_self, Bool.false_or, Bool.or_false]
      rw [cncBodyIR_fails pool hacc heq]
      unfold cnTl cnTh
      rw [← cnHLWord_cnHL]
      rfl

end

end Mathri.Compoundn
