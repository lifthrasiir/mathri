/-
**The double-double mid path of `rootn`** (`rtMidIR`, `rtMidInIR`), and the accurate word with
it in front (`rtAccMIR`): on the four words of `rootn`'s accurate path (`W, n, dw, qw`), so that
it drops into the cores' `acc` parameter (`rtcMagWIR`, `rtiMagWIR`) unchanged:

    rootn_mid(W, n, dw):  |n| < 2^53 (dw = RN(|n|) below 2^53), else wUnd
        x' = W without the top bit,  a = 1076 if the top bit (x scaled by 2^52), else 1024
        (Lh, Ll) = ddLog2(x', 0, a)                                   (`Mathri.Log2.ddLog2`)
        (Lh, Ll) negated for n < 0
        qh = Lh/|n|,  rem = fma(-qh, |n|, Lh),  ql = (rem + Ll)/|n|,  (Xh, Xl) = Fast2Sum(qh, ql)
        w  = (|Xh|·2^-98 + 2^-94/|n|)·ln2⁺ + 2^-93,   ln2⁺ ≥ ln 2·(1 + 2^-20)
        ddRoundW(Xh, Xl, w)  (cr),  ddRoundInW(Xh, Xl, w)  (_in)      (`Mathri.Exp2.ddRoundW`)
    rtAccMIR mid acc:  m = mid(W, n, dw, qw); m if m ≠ wUnd, else acc(W, n, dw, qw)

`log2 x'`'s error is `|L|·2^-100 + 2^-94` (`Mathri.Log2.ddLog2_spec`), so `X = L/n`'s is within
`|X|·2^-98 + 2^-94/|n|` (the division's roundings included).
-/
module

public import Mathri.Exp2.F64.Dd.Spec
public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.IR.Lin
public import Mathri.Rootn.F64.CR.AccMidErr

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.Lin (ow)
open Mathri.Log2 (L64Words L64Inst l64AccW w1024 w1076 l2TabOKG DdWords ddLog2 ddLog2IR
  ddLog2IR_eval)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundIR ddRoundIR_eval ddRoundInIR ddRoundInIR_eval
  ddRoundInW ddRoundW)

/-! ## The Lean models -/

/-- `X = log2(x)/n` as `(Xh, Xl)` and the width `w`, from `W`, `n`, `dw`. -/
noncomputable def rtMidX (L : L64Words) (Q : DdWords) (W n dw : BitVec 64) :
    Binary64 × Binary64 × Binary64 :=
  let a := if decide ((0x7fffffffffffffff#64).toNat < W.toNat) then d64 w1076 else d64 w1024
  let Lg := ddLog2 L Q (ofW64 (W &&& 0x7fffffffffffffff#64)) (d64 0) a
  let ng := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
  let Lh := if ng then -Lg.1 else Lg.1
  let Ll := if ng then -Lg.2 else Lg.2
  let nd := ofW64 dw
  let qh := Lh / nd
  let rem := ExecFloat.Binary.fma (-qh) nd Lh
  let ql := (rem + Ll) / nd
  let Xh := qh + ql
  let Xl := ql - (Xh - qh)
  (Xh, Xl, ExecFloat.Binary.fma (absF Xh) (d64 w2m98) (d64 w2m94 / nd) * d64 wLn2u + d64 w2m93)

/-- **`rootn_mid`'s word** (`cr`): `RN(x^(1/n))`, or `wUnd`. -/
noncomputable def rtMidW (L : L64Words) (E : E64Words) (Q : DdWords) (W n dw : BitVec 64) :
    BitVec 64 :=
  if decide (dw.toNat < w2p53.toNat) then
    let X := rtMidX L Q W n dw
    ddRoundW E Q X.1 X.2.1 X.2.2
  else wUnd

/-- **`rootn_mid_in`'s word** (`_in`): the lower end of `[L, L⁺] ∋ x^(1/n)`, or `wUnd`. -/
noncomputable def rtMidInW (L : L64Words) (E : E64Words) (Q : DdWords) (W n dw : BitVec 64) :
    BitVec 64 :=
  if decide (dw.toNat < w2p53.toNat) then
    let X := rtMidX L Q W n dw
    ddRoundInW E Q X.1 X.2.1 X.2.2
  else wUnd

/-- **The accurate word with the mid path in front**, by the programs `mid` and `acc`. -/
def rtAccMW (pool : Nat → Binary32) (mid acc : Exp [.u64, .u64, .u64, .u64] .u64)
    (W n dw qw : BitVec 64) : BitVec 64 :=
  let m := mid.evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil))))
  if decide (m = wUnd) then acc.evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) else m

/-! ## The programs -/

/-- `|v|`, by the word. -/
def absIR {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 v) (.word 0x7fffffffffffffff#64))

/-- `rtMidX` on `[W, n, dw, qw]`, then `k` on `[Xh, Xl, w, …]`. -/
def rtMidXIR (L : L64Words) (Q : DdWords) {t : Ty}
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
  (.unpack (names := ["Lh0", "Ll0"]) (ddLog2IR L Q)
  -- Lh: [Ll0, Lh0, ah, al, a, W, n(6), dw, qw]
  (.note (.rem "log2(x) is negated for n < 0, then divided by |n|")
  (.let_ "Lh" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 6)) (.neg64 (v# 1)) (v# 1))
  -- Ll: [Lh, Ll0, Lh0, ah, al, a, W, n(7), dw, qw]
  (.let_ "Ll" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 7)) (.neg64 (v# 1)) (v# 1))
  -- nd: [Ll, Lh, Ll0, Lh0, ah, al, a, W, n, dw(9), qw]
  (.let_ "nd" (.ofBits64 (v# 9))
  -- qh: [nd, Ll, Lh, …]
  (.let_ "qh" (.div64 (v# 2) (v# 0))
  -- rem: [qh, nd, Ll, Lh, …]
  (.note (.rem "rem = Lh - qh*nd, exact by FMA")
  (.let_ "rem" (.fma64 (.neg64 (v# 0)) (v# 1) (v# 3))
  -- ql: [rem, qh, nd, Ll, Lh, …]
  (.let_ "ql" (.div64 (.add64 (v# 0) (v# 3)) (v# 2))
  -- Xh: [ql, rem, qh, nd, …]
  (.let_ "Xh" (.add64 (v# 2) (v# 0))
  -- Xl: [Xh, ql, rem, qh, nd, …]
  (.let_ "Xl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 3)))
  -- w: [Xl, Xh, ql, rem, qh, nd, …]
  (.note (.rem "w = (|Xh| 2^-98 + 2^-94/|n|) ln2 + 2^-93, error width passed to the rounding")
  (.let_ "w" (.add64 (.mul64 (.fma64 (absIR (v# 1)) (.f64 w2m98) (.div64 (.f64 w2m94) (v# 5)))
      (.f64 wLn2u)) (.f64 w2m93))
  -- [w, Xl, Xh, …]: then Xl, Xh again on top
  (.let_ "" (v# 1)
  (.let_ "" (v# 3) k)))))))))))))))))

/-- **`rtMidW`** on `[W, n, dw, qw]`. -/
def rtMidIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Mid path: needs |n| < 2^53; wUnd means the result is still undecided") <|
  .ite (.ult (v# 2) (.word w2p53)) (rtMidXIR L Q (ddRoundIR E Q)) (.word wUnd)

/-- **`rtMidInW`** on `[W, n, dw, qw]`. -/
def rtMidInIR (L : L64Words) (E : E64Words) (Q : DdWords) : Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Mid path: needs |n| < 2^53; wUnd means the result is still undecided") <|
  .ite (.ult (v# 2) (.word w2p53)) (rtMidXIR L Q (ddRoundInIR E Q)) (.word wUnd)

/-- **The accurate word with the mid path in front**, on `[W, n, dw, qw]`: `mid` as the C function
`nm`, then, where it gives `wUnd`, `acc` as `na`. -/
def rtAccMIR (nm na : String) (mid acc : Exp [.u64, .u64, .u64, .u64] .u64) :
    Exp [.u64, .u64, .u64, .u64] .u64 :=
  .note (.rem "Try the double-double mid path; where it is undecided, the integer accurate path") <|
  .let_ "m" (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"]) nm .dontCare
      mid
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  -- [m, W, n, dw, qw]
  (.ite (.eq (v# 0) (.word wUnd))
    (.call (ps := [.u64, .u64, .u64, .u64]) (params := ["qw", "dw", "n", "W"]) na .cold acc
      (.tcons (v# 4) (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) .tnil)))))
    (v# 0))

/-! ## The programs compute the models -/

theorem rtMidIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidIR L E Q).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtMidW L E Q W n dw := by
  simp only [rtMidIR, rtMidW, rtMidXIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    rtMidX, ddLog2IR_eval, ddRoundIR_eval, absIR, decide_eq_true_eq]
  rfl

theorem rtMidInIR_eval (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidInIR L E Q).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtMidInW L E Q W n dw := by
  simp only [rtMidInIR, rtMidInW, rtMidXIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    rtMidX, ddLog2IR_eval, ddRoundInIR_eval, absIR, decide_eq_true_eq]
  rfl

theorem rtMidIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidIR L E Q).failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem rtMidInIR_fails (L : L64Words) (E : E64Words) (Q : DdWords) (pool : Nat → Binary32)
    (W n dw qw : BitVec 64) :
    (rtMidInIR L E Q).failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem rtAccMIR_eval (nm na : String) (mid acc : Exp [.u64, .u64, .u64, .u64] .u64)
    (pool : Nat → Binary32) (W n dw qw : BitVec 64) :
    (rtAccMIR nm na mid acc).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAccMW pool mid acc W n dw qw := by
  simp only [rtAccMIR, rtAccMW, Exp.evalP, Env.get, Env.pushT, List.reverseAux]

theorem rtAccMIR_fails (nm na : String) {mid acc : Exp [.u64, .u64, .u64, .u64] .u64}
    (pool : Nat → Binary32) (W n dw qw : BitVec 64)
    (hm : mid.failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = false) :
    (rtAccMIR nm na mid acc).failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      (decide (mid.evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = wUnd) &&
        acc.failsP pool (.cons W (.cons n (.cons dw (.cons qw .nil))))) := by
  simp only [rtAccMIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hm,
    Bool.or_false]
  by_cases h : mid.evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) = wUnd <;>
    simp [h]

end Mathri.Rootn
