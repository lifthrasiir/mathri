/-
**The double-double mid path of `pow`** (`paMidIR`), and the accurate word with it in front
(`paMidAccIR`): on `[W, Y, E]`, the arguments of the integer path (`x'`'s word, `y`'s significand,
its sign and exponent field), so that it drops into the cores' `acc` parameter.

    pow_mid(W, Y, E):  2^-60 ≤ |y| < 2^13 and x ≠ 1, else wUnd
        (Lh, Ll) = ddLog2(x', 0, a)                  log2 x = log2 x' + 1024 - a
        (Xh, Xl) = y·(Lh, Ll):  ph = y·Lh, pl = fma(y, Lh, -ph), pl2 = fma(y, Ll, pl), Fast2Sum
        w  = (|Xh|·2^-98 + 2^-94·|y|)·ln2⁺ + 2^-93
        ddRoundW(Xh, Xl, w)  (cr),  ddRoundInW(Xh, Xl, w)  (_in)
    paMidAccIR mid acc:  m = mid(W, Y, E); m if m ≠ wUnd, else acc(W, Y, E)

As `compoundn`'s (`Mathri.Compoundn.AccMid`): the bound `2^-94·|y|` of the error must stay below
`ddRound_spec`'s `2^-80`, hence `|y| < 2^13`; `2^-60 ≤ |y|` keeps the width's term above
`mid_core`'s floor. It never decides an exact `x^y`: those stay with the integer path. `pown`'s
`|n| > 2^53` calls the integer path directly (its `E` fails the guard).

Without FMA (`paMidNIR`) the same steps with `Mathri.Log2.ddLog2N`, `ddRoundWN` and Dekker's
product.
-/
module

public import Mathri.Compoundn.F64.CR.AccMidNF
public import Mathri.Pow.F64.CR.Fn

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Rootn (absIR w2m98 w2m94 w2m93 wLn2u)
open Mathri.Log2 (L64Words w1076 w1024 DdWords ddLog2 ddLog2IR ddLog2IR_eval ddLog2N ddLog2NIR
  ddLog2NIR_eval)
open Mathri.Exp2 (E64Words absF ddRoundIR ddRoundIR_eval ddRoundInIR ddRoundInIR_eval ddRoundInNIR
  ddRoundInNIR_eval ddRoundInW ddRoundInWN ddRoundNIR ddRoundNIR_eval ddRoundW ddRoundWN)

/-! ## The Lean models -/

/-- The mid path runs: `2^-60 ≤ |y| < 2^13`, and `x ≠ 1`. -/
def paMidOK (W E : BitVec 64) : Bool :=
  decide (((E &&& 0x7ff#64) - 963#64).toNat < (73#64).toNat) &&
    !decide (W = 0x3ff0000000000000#64)

/-- `x'` from `W`: its sign bit, set for a subnormal `x`, cleared. -/
def paMidH (W : BitVec 64) : Binary64 := ofW64 (W &&& 0x7fffffffffffffff#64)

/-- `a`: `1076` for a subnormal `x`. -/
def paMidA (W : BitVec 64) : Binary64 :=
  if decide (W.toNat < (0x8000000000000000#64).toNat) then d64 w1024 else d64 w1076

/-- `y` from its significand and its sign and exponent field. -/
def paMidY (Y E : BitVec 64) : Binary64 := ofW64 ((E <<< 52) ||| (Y &&& 0xfffffffffffff#64))

/-- `X = y·log2 x` as `(Xh, Xl)` and the width `w`. -/
noncomputable def paMidX (L : L64Words) (Q : DdWords) (W Y E : BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  let Lg := ddLog2 L Q (paMidH W) (d64 0) (paMidA W)
  let y := paMidY Y E
  let ph := y * Lg.1
  let pl := ExecFloat.Binary.fma y Lg.1 (-ph)
  let pl2 := ExecFloat.Binary.fma y Lg.2 pl
  let Xh := ph + pl2
  let Xl := pl2 - (Xh - ph)
  (Xh, Xl, ExecFloat.Binary.fma (absF Xh) (d64 w2m98) (d64 w2m94 * absF y) * d64 wLn2u + d64 w2m93)

/-- `paMidX` without FMA. -/
noncomputable def paMidXN (L : L64Words) (Q : DdWords) (W Y E : BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  let Lg := ddLog2N L Q (paMidH W) (d64 0) (paMidA W)
  let y := paMidY Y E
  let ph := y * Lg.1
  let pl := dkP y Lg.1 ph
  let pl2 := y * Lg.2 + pl
  let Xh := ph + pl2
  let Xl := pl2 - (Xh - ph)
  (Xh, Xl, (absF Xh * d64 w2m98 + d64 w2m94 * absF y) * d64 wLn2u + d64 w2m93)

/-- **`pow_mid`'s word** (`cr`): `RN(x^y)`, or `wUnd`. -/
noncomputable def paMidW (L : L64Words) (E64 : E64Words) (Q : DdWords) (W Y E : BitVec 64) :
    BitVec 64 :=
  if paMidOK W E then
    let X := paMidX L Q W Y E
    ddRoundW E64 Q X.1 X.2.1 X.2.2
  else wUnd

/-- **`pow_mid_in`'s word** (`_in`): the lower end of `[L, L⁺] ∋ x^y`, or `wUnd`. -/
noncomputable def paMidInW (L : L64Words) (E64 : E64Words) (Q : DdWords) (W Y E : BitVec 64) :
    BitVec 64 :=
  if paMidOK W E then
    let X := paMidX L Q W Y E
    ddRoundInW E64 Q X.1 X.2.1 X.2.2
  else wUnd

/-- `paMidW` without FMA. -/
noncomputable def paMidWN (L : L64Words) (E64 : E64Words) (Q : DdWords) (W Y E : BitVec 64) :
    BitVec 64 :=
  if paMidOK W E then
    let X := paMidXN L Q W Y E
    ddRoundWN E64 Q X.1 X.2.1 X.2.2
  else wUnd

/-- `paMidInW` without FMA. -/
noncomputable def paMidInWN (L : L64Words) (E64 : E64Words) (Q : DdWords) (W Y E : BitVec 64) :
    BitVec 64 :=
  if paMidOK W E then
    let X := paMidXN L Q W Y E
    ddRoundInWN E64 Q X.1 X.2.1 X.2.2
  else wUnd

/-! ## The programs -/

/-- `paMidX` on `[W, Y, E]` where `paMidOK`, then `k` on `[Xh, Xl, w, …]`; else `wUnd`. -/
def paMidXIR (L : L64Words) (Q : DdWords)
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64] .u64 :=
  .note (.rem "Mid path: 2^(y*log2 x) in double-double, for 2^-60 <= |y| < 2^13 and x != 1.") <|
  .ite (.ult (.isub (.and (v# 2) (.word 0x7ff#64)) (.word 963#64)) (.word 73#64))
    (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.word wUnd)
    -- ah: [W, Y, E]
    (.note (.rem "log2 x = log2 x' + 1024 - a: x' = x, or x scaled by 2^52 read as a double if") <|
     .note (.rem "x is subnormal (sign bit of W set); double-double log2 gives (Lh, Ll).") <|
    .let_ "ah" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64)))
    -- a: [ah, W, Y, E]
    (.let_ "a" (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 w1024) (.f64 w1076))
    -- al: [a, ah, W, Y, E]
    (.let_ "al" (.f64 0)
    -- ah again: [al, a, ah, W, Y, E]
    (.let_ "" (v# 2)
    -- [ah, al, a, ah, W, Y, E]
    (.unpack (names := ["Lh", "Ll"]) (ddLog2IR L Q)
    -- y: [Ll, Lh, ah, al, a, ah, W, Y(7), E(8)]
    (.note (.rem "(Xh, Xl) = y*(Lh, Ll); y is rebuilt from its significand and exponent bits.") <|
    .let_ "y" (.ofBits64 (.or (.shl (v# 8) 52) (.and (v# 7) (.word 0xfffffffffffff#64))))
    -- ph: [y, Ll, Lh]
    (.let_ "ph" (.mul64 (v# 0) (v# 2))
    -- pl: [ph, y, Ll, Lh]
    (.let_ "pl" (.fma64 (v# 1) (v# 3) (.neg64 (v# 0)))
    -- pl2: [pl, ph, y, Ll]
    (.let_ "pl2" (.fma64 (v# 2) (v# 3) (v# 0))
    -- Xh: [pl2, pl, ph, y]
    (.let_ "Xh" (.add64 (v# 2) (v# 0))
    -- Xl: [Xh, pl2, pl, ph, y]
    (.let_ "Xl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3)))
    -- w: [Xl, Xh, pl2, pl, ph, y]
    (.note (.rem "w bounds the relative error of 2^(Xh + Xl), for the rounding that follows.") <|
    .let_ "w" (.add64 (.mul64 (.fma64 (absIR (v# 1)) (.f64 w2m98) (.mul64 (.f64 w2m94)
        (absIR (v# 5)))) (.f64 wLn2u)) (.f64 w2m93))
    -- [w, Xl, Xh, …]: then Xl, Xh again on top
    (.let_ "" (v# 1)
    (.let_ "" (v# 3) k)))))))))))))))
    (.word wUnd)

/-- `paMidXN` on `[W, Y, E]` where `paMidOK`, then `k`; else `wUnd`. -/
def paMidXNIR (L : L64Words) (Q : DdWords)
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64] .u64 :=
  .note (.rem "Mid path: 2^(y*log2 x) in double-double, for 2^-60 <= |y| < 2^13 and x != 1.") <|
  .ite (.ult (.isub (.and (v# 2) (.word 0x7ff#64)) (.word 963#64)) (.word 73#64))
    (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.word wUnd)
    -- ah: [W, Y, E]
    (.note (.rem "log2 x = log2 x' + 1024 - a: x' = x, or x scaled by 2^52 read as a double if") <|
     .note (.rem "x is subnormal (sign bit of W set); double-double log2 gives (Lh, Ll).") <|
    .let_ "ah" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64)))
    -- a: [ah, W, Y, E]
    (.let_ "a" (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 w1024) (.f64 w1076))
    -- al: [a, ah, W, Y, E]
    (.let_ "al" (.f64 0)
    -- ah again: [al, a, ah, W, Y, E]
    (.let_ "" (v# 2)
    -- [ah, al, a, ah, W, Y, E]
    (.unpack (names := ["Lh", "Ll"]) (ddLog2NIR L Q)
    -- y: [Ll, Lh, ah, al, a, ah, W, Y(7), E(8)]
    (.note (.rem "(Xh, Xl) = y*(Lh, Ll); y is rebuilt from its significand and exponent bits.") <|
    .let_ "y" (.ofBits64 (.or (.shl (v# 8) 52) (.and (v# 7) (.word 0xfffffffffffff#64))))
    -- ph: [y, Ll, Lh]
    (.let_ "ph" (.mul64 (v# 0) (v# 2))
    -- pl: [ph, y, Ll, Lh]
    (.let_ "pl" (dkPCall (v# 1) (v# 3) (v# 0))
    -- pl2: [pl, ph, y, Ll]
    (.let_ "pl2" (.add64 (.mul64 (v# 2) (v# 3)) (v# 0))
    -- Xh: [pl2, pl, ph, y]
    (.let_ "Xh" (.add64 (v# 2) (v# 0))
    -- Xl: [Xh, pl2, pl, ph, y]
    (.let_ "Xl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3)))
    -- w: [Xl, Xh, pl2, pl, ph, y]
    (.note (.rem "w bounds the relative error of 2^(Xh + Xl), for the rounding that follows.") <|
    .let_ "w" (.add64 (.mul64 (.add64 (.mul64 (absIR (v# 1)) (.f64 w2m98))
        (.mul64 (.f64 w2m94) (absIR (v# 5)))) (.f64 wLn2u)) (.f64 w2m93))
    -- [w, Xl, Xh, …]: then Xl, Xh again on top
    (.let_ "" (v# 1)
    (.let_ "" (v# 3) k)))))))))))))))
    (.word wUnd)

/-- **`paMidW`** on `[W, Y, E]`. -/
def paMidIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64] .u64 :=
  paMidXIR L Q (ddRoundIR E Q)

/-- **`paMidInW`** on `[W, Y, E]`. -/
def paMidInIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64] .u64 :=
  paMidXIR L Q (ddRoundInIR E Q)

/-- **`paMidWN`** on `[W, Y, E]`. -/
def paMidNIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64] .u64 :=
  paMidXNIR L Q (ddRoundNIR E Q)

/-- **`paMidInWN`** on `[W, Y, E]`. -/
def paMidInNIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64] .u64 :=
  paMidXNIR L Q (ddRoundInNIR E Q)

/-- **The accurate word with the mid path in front**, on `[W, Y, E]`: `mid` as the C function
`nm`, then, where it gives `wUnd`, `acc` as `na`. -/
def paMidAccIR (nm na : String) (mid acc : Exp [.u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64] .u64 :=
  .note (.rem "Try the double-double mid path; where it cannot decide (wUnd), the integer path.") <|
  .let_ "m" (.call (ps := [.u64, .u64, .u64]) (params := ["ye", "ym", "xw"]) nm .dontCare mid
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
  -- [m, W, Y, E]
  (.ite (.eq (v# 0) (.word wUnd))
    (.call (ps := [.u64, .u64, .u64]) (params := ["ye", "ym", "xw"]) na .cold acc
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
    (v# 0))

/-! ## The programs compute the models -/

section
variable (L : L64Words) (E64 : E64Words) (Q : DdWords) (pool : Nat → Binary32) (W Y E : BitVec 64)

theorem paMidIR_eval :
    (paMidIR L E64 Q).evalP pool (.cons W (.cons Y (.cons E .nil))) = paMidW L E64 Q W Y E := by
  by_cases h1 : ((E &&& 0x7ff#64) - 963#64).toNat < (73#64).toNat <;>
    by_cases h2 : W = 0x3ff0000000000000#64 <;>
    simp only [paMidIR, paMidW, paMidOK, paMidXIR, Exp.evalP, Env.get, Env.pushT,
      List.reverseAux, paMidX, paMidH, paMidA, paMidY, ddLog2IR_eval, ddRoundIR_eval, absIR, h1,
      h2, decide_true, decide_false, Bool.and_self, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  rfl

theorem paMidInIR_eval :
    (paMidInIR L E64 Q).evalP pool (.cons W (.cons Y (.cons E .nil))) =
      paMidInW L E64 Q W Y E := by
  by_cases h1 : ((E &&& 0x7ff#64) - 963#64).toNat < (73#64).toNat <;>
    by_cases h2 : W = 0x3ff0000000000000#64 <;>
    simp only [paMidInIR, paMidInW, paMidOK, paMidXIR, Exp.evalP, Env.get, Env.pushT,
      List.reverseAux, paMidX, paMidH, paMidA, paMidY, ddLog2IR_eval, ddRoundInIR_eval, absIR, h1,
      h2, decide_true, decide_false, Bool.and_self, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  rfl

theorem paMidNIR_eval :
    (paMidNIR L E64 Q).evalP pool (.cons W (.cons Y (.cons E .nil))) = paMidWN L E64 Q W Y E := by
  by_cases h1 : ((E &&& 0x7ff#64) - 963#64).toNat < (73#64).toNat <;>
    by_cases h2 : W = 0x3ff0000000000000#64 <;>
    simp only [paMidNIR, paMidWN, paMidOK, paMidXNIR, Exp.evalP, Env.get, Env.pushT,
      List.reverseAux, paMidXN, paMidH, paMidA, paMidY, ddLog2NIR_eval, ddRoundNIR_eval,
      dkPCall_eval, absIR, h1, h2, decide_true, decide_false, Bool.and_self, Bool.and_true,
      Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  rfl

theorem paMidInNIR_eval :
    (paMidInNIR L E64 Q).evalP pool (.cons W (.cons Y (.cons E .nil))) =
      paMidInWN L E64 Q W Y E := by
  by_cases h1 : ((E &&& 0x7ff#64) - 963#64).toNat < (73#64).toNat <;>
    by_cases h2 : W = 0x3ff0000000000000#64 <;>
    simp only [paMidInNIR, paMidInWN, paMidOK, paMidXNIR, Exp.evalP, Env.get, Env.pushT,
      List.reverseAux, paMidXN, paMidH, paMidA, paMidY, ddLog2NIR_eval, ddRoundInNIR_eval,
      dkPCall_eval, absIR, h1, h2, decide_true, decide_false, Bool.and_self, Bool.and_true,
      Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  rfl

theorem paMidIR_fails :
    (paMidIR L E64 Q).failsP pool (.cons W (.cons Y (.cons E .nil))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem paMidInIR_fails :
    (paMidInIR L E64 Q).failsP pool (.cons W (.cons Y (.cons E .nil))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem paMidNIR_fails :
    (paMidNIR L E64 Q).failsP pool (.cons W (.cons Y (.cons E .nil))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem paMidInNIR_fails :
    (paMidInNIR L E64 Q).failsP pool (.cons W (.cons Y (.cons E .nil))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

end

/-- The wrapped program's word: `mid`'s, or `acc`'s where that is `wUnd`. -/
theorem paMidAccIR_eval (nm na : String) (mid acc : Exp [.u64, .u64, .u64] .u64)
    (pool : Nat → Binary32) (W Y E : BitVec 64) :
    (paMidAccIR nm na mid acc).evalP pool (.cons W (.cons Y (.cons E .nil))) =
      if mid.evalP pool (.cons W (.cons Y (.cons E .nil))) = wUnd then
        acc.evalP pool (.cons W (.cons Y (.cons E .nil)))
      else mid.evalP pool (.cons W (.cons Y (.cons E .nil))) := by
  simp only [paMidAccIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]

theorem paMidAccIR_fails (nm na : String) {mid acc : Exp [.u64, .u64, .u64] .u64}
    (pool : Nat → Binary32) (hm : ∀ ρ, mid.failsP pool ρ = false)
    (ha : ∀ ρ, acc.failsP pool ρ = false) (ρ : Env [.u64, .u64, .u64]) :
    (paMidAccIR nm na mid acc).failsP pool ρ = false := by
  match ρ with
  | .cons W (.cons Y (.cons E .nil)) =>
    simp only [paMidAccIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hm, ha,
      Bool.or_false, ite_self]

end Mathri.Pow
