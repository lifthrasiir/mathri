/-
**The double-double mid path of `compoundn`** (`cnMidIR`, `cnMidInIR`), and the accurate word
with it in front (`cnAccMIR`): on the five words of `compoundn`'s accurate path (`x, X, T, q0, n`,
`X + T = 1 + x` from `Mathri.Log1p.log1pT`), so that it drops into the cores' `acc` parameter
(`cncMagWIR`, `cniMagWIR`) unchanged:

    compoundn_mid(X, T, n):  |n| < 2^13, else wUnd
        (Lh, Ll) = ddLog2(X, T, 1024)                                  (`Mathri.Log2.ddLog2`)
        (Xh, Xl) = n·(Lh, Ll):  ph = n·Lh, pl = fma(n, Lh, -ph), pl2 = fma(n, Ll, pl), Fast2Sum
        w  = (|Xh|·2^-98 + 2^-94·|n|)·ln2⁺ + 2^-93
        ddRoundW(Xh, Xl, w)  (cr),  ddRoundInW(Xh, Xl, w)  (_in)       (`Mathri.Exp2.ddRoundW`)
    cnAccMIR mid acc:  m = mid(x, X, T, q0, n); m if m ≠ wUnd, else acc(x, X, T, q0, n)

`log2(1 + x)`'s error is `|L|·2^-100 + 2^-94` (`Mathri.Log2.ddLog2_spec`), so `n·L`'s is within
`|X|·2^-98 + 2^-94·|n|`. The mid path never decides an exact `(1 + x)^n`: those stay with the
accurate path's exact checks.

The bound `2^-94·|n|` must stay below `ddRound_spec`'s `2^-80`, hence `|n| < 2^13`.
-/
module

public import Mathri.Rootn.F64.CR.AccMid
public import Mathri.Log1p.F64.P0.Fn

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst w1024 l2TabOKG DdWords ddLog2 ddLog2IR ddLog2IR_eval)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundIR ddRoundIR_eval ddRoundInIR ddRoundInIR_eval
  ddRoundInW ddRoundW)

/-! ## The Lean models -/

/-- `|n|` on the word. -/
def cnN (n : BitVec 64) : BitVec 64 :=
  if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 0#64 - n else n

/-- `X = n·log2(Xw + Tw)` as `(Xh, Xl)` and the width `w`. -/
noncomputable def cnMidX (L : L64Words) (Q : DdWords) (Xw Tw n : BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  let Lg := ddLog2 L Q (ofW64 Xw) (ofW64 Tw) (d64 w1024)
  let nd := cvt64F (cnN n)
  let ns := if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then -nd else nd
  let ph := ns * Lg.1
  let pl := ExecFloat.Binary.fma ns Lg.1 (-ph)
  let pl2 := ExecFloat.Binary.fma ns Lg.2 pl
  let Xh := ph + pl2
  let Xl := pl2 - (Xh - ph)
  (Xh, Xl, ExecFloat.Binary.fma (absF Xh) (d64 w2m98) (d64 w2m94 * nd) * d64 wLn2u + d64 w2m93)

/-- **`compoundn_mid`'s word** (`cr`): `RN((1 + x)^n)`, or `wUnd`. -/
noncomputable def cnMidW (L : L64Words) (E : E64Words) (Q : DdWords) (Xw Tw n : BitVec 64) :
    BitVec 64 :=
  if decide ((cnN n).toNat < (0x2000#64).toNat) then
    let X := cnMidX L Q Xw Tw n
    ddRoundW E Q X.1 X.2.1 X.2.2
  else wUnd

/-- **`compoundn_mid_in`'s word** (`_in`): the lower end of `[L, L⁺] ∋ (1 + x)^n`, or `wUnd`. -/
noncomputable def cnMidInW (L : L64Words) (E : E64Words) (Q : DdWords) (Xw Tw n : BitVec 64) :
    BitVec 64 :=
  if decide ((cnN n).toNat < (0x2000#64).toNat) then
    let X := cnMidX L Q Xw Tw n
    ddRoundInW E Q X.1 X.2.1 X.2.2
  else wUnd

/-- **The accurate word with the mid path in front**, by the programs `mid` and `acc`. -/
def cnAccMW (pool : Nat → Binary32) (mid acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (xw Xw Tw qw n : BitVec 64) : BitVec 64 :=
  let m := mid.evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil)))))
  if decide (m = wUnd) then
    acc.evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil)))))
  else m

/-! ## The programs -/

/-- `cnMidX` on `[x, X, T, q0, n]` for `|n| < 2^13`, then `k` on `[Xh, Xl, w, …]`; `wUnd` for
`|n| ≥ 2^13`. -/
def cnMidXIR (L : L64Words) (Q : DdWords)
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .u64, .u64, .u64, .u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  -- N: [x, X, T, q0, n]
  .note (.rem "Double-double mid path: (1 + x)^n = 2^(n*log2(X + T)), with X + T = 1 + x.") <|
  .let_ "N" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 4)) (.isub (.word 0#64) (v# 4)) (v# 4))
  -- [N, x, X, T, q0, n]
  (.note (.rem "Only for |n| = N < 2^13; otherwise return the undecided word.") <|
   .ite (.ult (v# 0) (.word 0x2000#64))
    -- a: [N, x, X, T, q0, n]
    (.note (.rem "\n(Lh, Ll) = log2(X + T), within |L|*2^-100 + 2^-94.") <|
     .let_ "a" (.f64 w1024)
    -- al = T: [a, N, x, X, T, q0, n]
    (.let_ "al" (.ofBits64 (v# 4))
    -- ah = X: [al, a, N, x, X, T, q0, n]
    (.let_ "ah" (.ofBits64 (v# 4))
    -- [ah, al, a, N, x, X, T, q0, n]
    (.unpack (names := ["Lh", "Ll"]) (ddLog2IR L Q)
    -- nd: [Ll, Lh, ah, al, a, N(5), x, X, T, q0, n(10)]
    (.note (.rem "\n(Xh, Xl) = n*(Lh, Ll): ph = n*Lh with its error from an FMA, the low term,") <|
     .note (.rem "then a two-sum.") <|
     .let_ "nd" (.cvt64 (v# 5))
    -- ns: [nd, Ll, Lh, ah, al, a, N, x, X, T, q0, n(11)]
    (.let_ "ns" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 11)) (.neg64 (v# 0)) (v# 0))
    -- ph: [ns, nd, Ll, Lh]
    (.let_ "ph" (.mul64 (v# 0) (v# 3))
    -- pl: [ph, ns, nd, Ll, Lh]
    (.let_ "pl" (.fma64 (v# 1) (v# 4) (.neg64 (v# 0)))
    -- pl2: [pl, ph, ns, nd, Ll]
    (.let_ "pl2" (.fma64 (v# 2) (v# 4) (v# 0))
    -- Xh: [pl2, pl, ph]
    (.let_ "Xh" (.add64 (v# 2) (v# 0))
    -- Xl: [Xh, pl2, pl, ph]
    (.let_ "Xl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3)))
    -- w: [Xl, Xh, pl2, pl, ph, ns, nd]
    (.note (.rem "w bounds the error of Xh + Xl: (|Xh|*2^-98 + 2^-94*|n|)*ln 2 + 2^-93.") <|
     .let_ "w" (.add64 (.mul64 (.fma64 (absIR (v# 1)) (.f64 w2m98) (.mul64 (.f64 w2m94) (v# 6)))
        (.f64 wLn2u)) (.f64 w2m93))
    -- [w, Xl, Xh, …]: then Xl, Xh again on top
    (.let_ "" (v# 1)
    (.let_ "" (v# 3) k))))))))))))))
    (.word wUnd))

/-- **`cnMidW`** on `[x, X, T, q0, n]`. -/
def cnMidIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  cnMidXIR L Q (ddRoundIR E Q)

/-- **`cnMidInW`** on `[x, X, T, q0, n]`. -/
def cnMidInIR (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  cnMidXIR L Q (ddRoundInIR E Q)

/-- **The accurate word with the mid path in front**, on `[x, X, T, q0, n]`: `mid` as the C
function `nm`, then, where it gives `wUnd`, `acc` as `na`. -/
def cnAccMIR (nm na : String) (mid acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Try the double-double mid path; take the accurate path only if it cannot") <|
  .note (.rem "decide.") <|
  .let_ "m" (.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := ["n", "q0", "T", "X", "x"]) nm
      .dontCare mid
      (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
  -- [m, x, X, T, q0, n]
  (.ite (.eq (v# 0) (.word wUnd))
    (.call (ps := [.u64, .u64, .u64, .u64, .u64]) (params := ["n", "q0", "T", "X", "x"]) na
      .cold acc
      (.tcons (v# 5) (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil))))))
    (v# 0))

/-! ## The programs compute the models -/

theorem cnMidIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidIR L E Q).evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      cnMidW L E Q Xw Tw n := by
  simp only [cnMidIR, cnMidW, cnMidXIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    cnMidX, cnN, ddLog2IR_eval, ddRoundIR_eval, absIR, decide_eq_true_eq]
  rfl

theorem cnMidInIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidInIR L E Q).evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      cnMidInW L E Q Xw Tw n := by
  simp only [cnMidInIR, cnMidInW, cnMidXIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    cnMidX, cnN, ddLog2IR_eval, ddRoundInIR_eval, absIR, decide_eq_true_eq]
  rfl

theorem cnMidIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidIR L E Q).failsP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem cnMidInIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidInIR L E Q).failsP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem cnAccMIR_eval (nm na : String) (mid acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64)
    (pool : Nat → Binary32) (xw Xw Tw qw n : BitVec 64) :
    (cnAccMIR nm na mid acc).evalP pool
        (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      cnAccMW pool mid acc xw Xw Tw qw n := by
  simp only [cnAccMIR, cnAccMW, Exp.evalP, Env.get, Env.pushT, List.reverseAux]

theorem cnAccMIR_fails (nm na : String) {mid acc : Exp [.u64, .u64, .u64, .u64, .u64] .u64}
    (pool : Nat → Binary32) (xw Xw Tw qw n : BitVec 64)
    (hm : mid.failsP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) = false) :
    (cnAccMIR nm na mid acc).failsP pool
        (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      (decide (mid.evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) = wUnd) &&
        acc.failsP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil)))))) := by
  simp only [cnAccMIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hm,
    Bool.or_false]
  by_cases h : mid.evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) = wUnd <;>
    simp [h]

end Mathri.Compoundn
