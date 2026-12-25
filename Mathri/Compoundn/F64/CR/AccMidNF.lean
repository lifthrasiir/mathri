/-
**The FMA-free double-double mid path of `compoundn`** (`cnMidNIR`, `cnMidInNIR`):
`Mathri.Compoundn.cnMidIR` with `Mathri.Log2.ddLog2N` and `ddRoundWN`/`ddRoundInWN`
(`Mathri.Log2.F64.Dd.NoFma`, `Mathri.Exp2.F64.Dd.NoFma`), and its three FMAs replaced:

    pl  = dkP(n, Lh, ph)                    the product's error, as fma(n, Lh, -ph)
    pl2 = RN(RN(n·Ll) + pl)                 one more rounding, of a term below 2^-39
    w   = (RN(|Xh|·2^-98) + 2^-94·|n|)·ln2⁺ + 2^-93

`dkP` is exact for `|Lh| ≥ 2^-484` (`dkP_spec`), and below it too, since `n` is an integer with
`0 < |n| ≤ 2^13` and `|Lh| < 2^11` (`dkP_int`, `AccMidNFMul`). It drops into `cnAccMIR`
(`Mathri.Compoundn.AccMid`) as the FMA program does.
-/
module

public import Mathri.Compoundn.F64.CR.AccMid
public import Mathri.Exp2.F64.Dd.NoFma

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Rootn Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst w1024 l2TabOKG DdWords ddLog2N ddLog2NIR ddLog2NIR_eval)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInNIR ddRoundInNIR_eval ddRoundInWN ddRoundNIR
  ddRoundNIR_eval ddRoundWN)

/-! ## The Lean models -/

/-- `X = n·log2(Xw + Tw)` as `(Xh, Xl)` and the width `w`, without FMA. -/
noncomputable def cnMidXN (L : L64Words) (Q : DdWords) (Xw Tw n : BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  let Lg := ddLog2N L Q (ofW64 Xw) (ofW64 Tw) (d64 w1024)
  let nd := cvt64F (cnN n)
  let ns := if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then -nd else nd
  let ph := ns * Lg.1
  let pl := dkP ns Lg.1 ph
  let pl2 := ns * Lg.2 + pl
  let Xh := ph + pl2
  let Xl := pl2 - (Xh - ph)
  (Xh, Xl, (absF Xh * d64 w2m98 + d64 w2m94 * nd) * d64 wLn2u + d64 w2m93)

/-- **`compoundn_mid`'s word without FMA** (`cr`): `RN((1 + x)^n)`, or `wUnd`. -/
noncomputable def cnMidWN (L : L64Words) (E : E64Words) (Q : DdWords) (Xw Tw n : BitVec 64) :
    BitVec 64 :=
  if decide ((cnN n).toNat < (0x2000#64).toNat) then
    let X := cnMidXN L Q Xw Tw n
    ddRoundWN E Q X.1 X.2.1 X.2.2
  else wUnd

/-- **`compoundn_mid_in`'s word without FMA** (`_in`): the lower end of `[L, L⁺] ∋ (1 + x)^n`,
or `wUnd`. -/
noncomputable def cnMidInWN (L : L64Words) (E : E64Words) (Q : DdWords) (Xw Tw n : BitVec 64) :
    BitVec 64 :=
  if decide ((cnN n).toNat < (0x2000#64).toNat) then
    let X := cnMidXN L Q Xw Tw n
    ddRoundInWN E Q X.1 X.2.1 X.2.2
  else wUnd

/-! ## The programs -/

/-- `cnMidXN` on `[x, X, T, q0, n]` for `|n| < 2^13`, then `k` on `[Xh, Xl, w, …]`; `wUnd` for
`|n| ≥ 2^13`. -/
def cnMidXNIR (L : L64Words) (Q : DdWords)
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
    (.unpack (names := ["Lh", "Ll"]) (ddLog2NIR L Q)
    -- nd: [Ll, Lh, ah, al, a, N(5), x, X, T, q0, n(10)]
    (.note (.rem "\n(Xh, Xl) = n*(Lh, Ll): ph = n*Lh, its error pl without FMA, the low term,") <|
     .note (.rem "then a two-sum.") <|
     .let_ "nd" (.cvt64 (v# 5))
    -- ns: [nd, Ll, Lh, ah, al, a, N, x, X, T, q0, n(11)]
    (.let_ "ns" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 11)) (.neg64 (v# 0)) (v# 0))
    -- ph: [ns, nd, Ll, Lh]
    (.let_ "ph" (.mul64 (v# 0) (v# 3))
    -- pl: [ph, ns, nd, Ll, Lh]
    (.let_ "pl" (dkPCall (v# 1) (v# 4) (v# 0))
    -- pl2: [pl, ph, ns, nd, Ll]
    (.let_ "pl2" (.add64 (.mul64 (v# 2) (v# 4)) (v# 0))
    -- Xh: [pl2, pl, ph]
    (.let_ "Xh" (.add64 (v# 2) (v# 0))
    -- Xl: [Xh, pl2, pl, ph]
    (.let_ "Xl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3)))
    -- w: [Xl, Xh, pl2, pl, ph, ns, nd]
    (.note (.rem "w bounds the error of Xh + Xl: (|Xh|*2^-98 + 2^-94*|n|)*ln 2 + 2^-93.") <|
     .let_ "w" (.add64
        (.mul64 (.add64 (.mul64 (absIR (v# 1)) (.f64 w2m98)) (.mul64 (.f64 w2m94) (v# 6)))
          (.f64 wLn2u)) (.f64 w2m93))
    -- [w, Xl, Xh, …]: then Xl, Xh again on top
    (.let_ "" (v# 1)
    (.let_ "" (v# 3) k))))))))))))))
    (.word wUnd))

/-- **`cnMidWN`** on `[x, X, T, q0, n]`. -/
def cnMidNIR (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  cnMidXNIR L Q (ddRoundNIR E Q)

/-- **`cnMidInWN`** on `[x, X, T, q0, n]`. -/
def cnMidInNIR (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64, .u64] .u64 :=
  cnMidXNIR L Q (ddRoundInNIR E Q)

/-! ## The programs compute the models -/

theorem cnMidNIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidNIR L E Q).evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      cnMidWN L E Q Xw Tw n := by
  simp only [cnMidNIR, cnMidWN, cnMidXNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    cnMidXN, cnN, ddLog2NIR_eval, ddRoundNIR_eval, dkPCall_eval, absIR, decide_eq_true_eq]
  rfl

theorem cnMidInNIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidInNIR L E Q).evalP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      cnMidInWN L E Q Xw Tw n := by
  simp only [cnMidInNIR, cnMidInWN, cnMidXNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    cnMidXN, cnN, ddLog2NIR_eval, ddRoundInNIR_eval, dkPCall_eval, absIR, decide_eq_true_eq]
  rfl

theorem cnMidNIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidNIR L E Q).failsP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem cnMidInNIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (xw Xw Tw qw n : BitVec 64) :
    (cnMidInNIR L E Q).failsP pool (.cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil))))) =
      false :=
  Exp.failsP_of_hasFail pool _ rfl _

end Mathri.Compoundn
