/-
**The FMA-free double-double mid path of `rootn`** (`rtMidNIR`, `rtMidInNIR`):
`Mathri.Rootn.rtMidIR` with `Mathri.Log2.ddLog2N` and `ddRoundWN`/`ddRoundInWN`
(`Mathri.Log2.F64.Dd.NoFma`, `Mathri.Exp2.F64.Dd.NoFma`), and its two FMAs replaced:

    rem = (Lh - RN(qh·|n|)) - dkP(qh, |n|, RN(qh·|n|))
    w   = (RN(|Xh|·2^-98) + 2^-94/|n|)·ln2⁺ + 2^-93

`rem` is `fma(-qh, |n|, Lh)`: `Lh - RN(qh·|n|)` is exact (Sterbenz) and `dkP` is the product's
error (`dkP_spec`; below `2^-484`, `dkP_near`'s `2^-300` goes into the bound's `2^-94/|n|`).
`RN(|Xh|·2^-98)` is exact above `2^-976` and below it adds at most `2^-1075`.

It drops into `rtAccMIR` (`Mathri.Rootn.AccMid`) as the FMA program does.
-/
module

public import Mathri.Rootn.F64.CR.AccMid
public import Mathri.Exp2.F64.Dd.NoFma

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst w1024 w1076 l2TabOKG DdWords ddLog2N ddLog2NIR ddLog2NIR_eval)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInNIR ddRoundInNIR_eval ddRoundInWN ddRoundNIR
  ddRoundNIR_eval ddRoundWN)

/-! ## The Lean models -/

/-- `X = log2(x)/n` as `(Xh, Xl)` and the width `w`, from `W`, `n`, `dw`, without FMA. -/
noncomputable def rtMidXN (L : L64Words) (Q : DdWords) (W n dw : BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  let a := if decide ((0x7fffffffffffffff#64).toNat < W.toNat) then d64 w1076 else d64 w1024
  let Lg := ddLog2N L Q (ofW64 (W &&& 0x7fffffffffffffff#64)) (d64 0) a
  let ng := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
  let Lh := if ng then -Lg.1 else Lg.1
  let Ll := if ng then -Lg.2 else Lg.2
  let nd := ofW64 dw
  let qh := Lh / nd
  let rem := (Lh - qh * nd) - dkP qh nd (qh * nd)
  let ql := (rem + Ll) / nd
  let Xh := qh + ql
  let Xl := ql - (Xh - qh)
  (Xh, Xl, (absF Xh * d64 w2m98 + d64 w2m94 / nd) * d64 wLn2u + d64 w2m93)

/-- **`rootn_mid`'s word without FMA** (`cr`): `RN(x^(1/n))`, or `wUnd`. -/
noncomputable def rtMidWN (L : L64Words) (E : E64Words) (Q : DdWords) (W n dw : BitVec 64) :
    BitVec 64 :=
  if decide (dw.toNat < w2p53.toNat) then
    let X := rtMidXN L Q W n dw
    ddRoundWN E Q X.1 X.2.1 X.2.2
  else wUnd

/-- **`rootn_mid_in`'s word without FMA** (`_in`): the lower end of `[L, L⁺] ∋ x^(1/n)`, or
`wUnd`. -/
noncomputable def rtMidInWN (L : L64Words) (E : E64Words) (Q : DdWords) (W n dw : BitVec 64) :
    BitVec 64 :=
  if decide (dw.toNat < w2p53.toNat) then
    let X := rtMidXN L Q W n dw
    ddRoundInWN E Q X.1 X.2.1 X.2.2
  else wUnd

/-! ## The programs -/

def rtMidXNIR (L : L64Words) (Q : DdWords) {t : Ty}
    (k : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64,
      .f64, .f64, .u64, .u64, .u64, .u64] t) :
    Exp [.u64, .u64, .u64, .u64] t :=
  -- a: [W, n, dw, qw]
  .note (.rem "X = log2(x)/n = Xh + Xl in double-double, with its error bound w") <|
  .note (.rem "Top bit of W: x was subnormal and is scaled by 2^52") <|
  .let_ "a" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 0)) (.f64 w1076) (.f64 w1024))
  -- al: [a, W, n, dw, qw]
  (.let_ "al" (.f64 0)
  -- ah: [al, a, W, n, dw, qw]
  (.let_ "ah" (.ofBits64 (.and (v# 2) (.word 0x7fffffffffffffff#64)))
  -- [ah, al, a, W, n, dw, qw]
  (.unpack (names := ["Lh0", "Ll0"]) (ddLog2NIR L Q)
  -- Lh: [Ll0, Lh0, ah, al, a, W, n(6), dw, qw]
  (.note (.rem "log2(x) is negated for n < 0, then divided by |n|")
  (.let_ "Lh" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 6)) (.neg64 (v# 1)) (v# 1))
  -- Ll: [Lh, Ll0, Lh0, ah, al, a, W, n(7), dw, qw]
  (.let_ "Ll" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 7)) (.neg64 (v# 1)) (v# 1))
  -- nd: [Ll, Lh, Ll0, Lh0, ah, al, a, W, n, dw(9), qw]
  (.let_ "nd" (.ofBits64 (v# 9))
  -- qh: [nd, Ll, Lh, …]
  (.let_ "qh" (.div64 (v# 2) (v# 0))
  -- rem = (Lh - qh·nd) - dkP(qh, nd, qh·nd): [qh, nd, Ll, Lh, …]
  (.note (.rem "rem = Lh - qh*nd without FMA: exact difference minus Dekker's product error")
  (.let_ "rem" (.sub64 (.sub64 (v# 3) (.mul64 (v# 0) (v# 1)))
      (dkPCall (v# 0) (v# 1) (.mul64 (v# 0) (v# 1))))
  -- ql: [rem, qh, nd, Ll, Lh, …]
  (.let_ "ql" (.div64 (.add64 (v# 0) (v# 3)) (v# 2))
  -- Xh: [ql, rem, qh, nd, …]
  (.let_ "Xh" (.add64 (v# 2) (v# 0))
  -- Xl: [Xh, ql, rem, qh, nd, …]
  (.let_ "Xl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3)))
  -- w: [Xl, Xh, ql, rem, qh, nd, …]
  (.note (.rem "w = (|Xh| 2^-98 + 2^-94/|n|) ln2 + 2^-93, error width passed to the rounding")
  (.let_ "w" (.add64 (.mul64 (.add64 (.mul64 (absIR (v# 1)) (.f64 w2m98)) (.div64 (.f64 w2m94) (v# 5)))
      (.f64 wLn2u)) (.f64 w2m93))
  -- [w, Xl, Xh, …]: then Xl, Xh again on top
  (.let_ "" (v# 1)
  (.let_ "" (v# 3) k)))))))))))))))))

/-- **`rtMidWN`** on `[W, n, dw, qw]`. -/
def rtMidNIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Mid path: needs |n| < 2^53; wUnd means the result is still undecided") <|
  .ite (.ult (v# 2) (.word w2p53)) (rtMidXNIR L Q (ddRoundNIR E Q)) (.word wUnd)

/-- **`rtMidInWN`** on `[W, n, dw, qw]`. -/
def rtMidInNIR (L : L64Words) (E : E64Words) (Q : DdWords) :
    Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Mid path: needs |n| < 2^53; wUnd means the result is still undecided") <|
  .ite (.ult (v# 2) (.word w2p53)) (rtMidXNIR L Q (ddRoundInNIR E Q)) (.word wUnd)

/-! ## The programs compute the models -/

theorem rtMidNIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidNIR L E Q).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtMidWN L E Q W n dw := by
  simp only [rtMidNIR, rtMidWN, rtMidXNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    rtMidXN, ddLog2NIR_eval, ddRoundNIR_eval, dkPCall_eval, absIR, decide_eq_true_eq]
  rfl

theorem rtMidInNIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidInNIR L E Q).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtMidInWN L E Q W n dw := by
  simp only [rtMidInNIR, rtMidInWN, rtMidXNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    rtMidXN, ddLog2NIR_eval, ddRoundInNIR_eval, dkPCall_eval, absIR, decide_eq_true_eq]
  rfl

theorem rtMidNIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidNIR L E Q).failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem rtMidInNIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidInNIR L E Q).failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

end Mathri.Rootn
