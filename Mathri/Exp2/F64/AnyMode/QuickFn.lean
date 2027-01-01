/-
The first stage of the directed roundings of the binary64 `exp_cr`, `exp2_cr` and `exp10_cr` with FMA, in the
caller's mode: that of round-to-nearest (`Mathri.Exp2.quickFn`), on its table, with one more coefficient, as
the reduced argument is up to a whole step long, and another rounding test:

    s, r, v                                   the reduction of `quickFn`, `quickEFn`, `quick10Fn`; `|r·λ| ≤ 1.0001·log 2/512`
    t, tr                                     2^(k/512) from the word of s (`Mathri.Exp2.quickTF`)
    q  ≈ e^(λr) - 1 + tr                      (`Mathri.Exp2.DirQuick.q5`)
    lb = fma(t, q - E, t);  ub = fma(t, q + E, t)
    if lb = ub then lb                        rounding is monotone: the rounding of all between
    else slow(x)                              the rounding test on the 4096-entry kernel, out of line

`E = 9·2^-62` bounds the error of `q` and of the two sums (`Mathri.Exp2.DirQuick.test5`). The test fails on
2 to 3% of the inputs. The branch and the call make it a scalar program.
-/
module

public import Mathri.Exp2.F64.AnyMode.Deg4
public import Mathri.Exp2.F64.AnyMode.QuickErr
public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Exp2.DirQuick

open Mathri.IR Mathri.Exp2 Mathri.Exp2.Deg4 FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (wQInv wQL2H wQL2L wSH52)
open Mathri.Exp10 (wQInv10 wQL2H10 wQL2L10)

/-- The coefficients of `(b^r - 1 - r·log b)/r²`. -/
structure Words where
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat

/-! ## The program -/

/-- The rounding test on `q` (variable 0) and `t` (variable `it`), then `slow`. -/
def endIR {Γ : List Ty} (t : Var (.f64 :: Γ) .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are t + t*q with q moved down and up by its error E.") <|
  .let_ "lb" (.fma64 (.var t) (.sub64 (v# 0) (.f64 wE)) (.var t))
  (.let_ "ub" (.fma64 (.var t.succ) (.add64 (v# 1) (.f64 wE)) (.var t.succ))
    (.note (.rem "If they round differently, the second stage.") <|
      .ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) slow))

/-- The reduction by two fused steps, then `k` on `[v, r, k, s, x]`. -/
def redIR (inv l2h l2l : Nat) {τ : Ty} (k : Exp [.u64, .f64, .f64, .f64, .f64] τ) : Exp [.f64] τ :=
  .note (.rem "s = 1.5*2^52 + k, k = 512*log2(b)*x rounded in the mode; r = x - k/(512*log2(b)).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 inv) (.f64 wSH52))
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 l2l) (.fma64 (.neg64 (v# 0)) (.f64 l2h) (v# 2)))
  (.let_ "v" (.bits64 (v# 2)) k)))

/-- The reduction of `2^x`, then `k` on `[v, r, s, x]`. -/
def red2IR {τ : Ty} (k : Exp [.u64, .f64, .f64, .f64] τ) : Exp [.f64] τ :=
  .note (.rem "s = x + 1.5*2^43 rounds x to k/512 in the mode; r = x - k/512.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH43))
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
  (.let_ "v" (.bits64 (v# 1)) k))

/-- `q`, from its linear term `l` on `[r2, tr, t, i, v, r]`, then `k` on `[q, r2, tr, t, i, v, r]`. -/
def qIR (W : Words) {Γ : List Ty} {τ : Ty}
    (l : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ :=
  .note (.rem "q = b^r - 1 + tr.") <|
  .let_ "r2" (.mul64 (v# 4) (v# 4))
  (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC5) (.f64 W.wC4))
      (.fma64 (v# 5) (.f64 W.wC3) (.f64 W.wC2))) l) k)

/-- `e^x`, `slow` out of line where the test fails. -/
def expFn (W : Words) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, redIR wQInv wQL2H wQL2L (quickTabIR T (qIR W (.add64 (v# 5) (v# 1))
    (endIR (.succ (.succ (.succ .zero))) (slow.cold slowName (v# 11)))))⟩

/-- `10^x`. -/
def exp10Fn (W : Words) (c1 : Nat) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, redIR wQInv10 wQL2H10 wQL2L10 (quickTabIR T (qIR W (.fma64 (v# 5) (.f64 c1) (v# 1))
    (endIR (.succ (.succ (.succ .zero))) (slow.cold slowName (v# 11)))))⟩

/-- `2^x`, whose reduction is exact but next to `0`. -/
def exp2Fn (W : Words) (c1 : Nat) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, red2IR (quickTabIR T (qIR W (.fma64 (v# 5) (.f64 c1) (v# 1))
    (endIR (.succ (.succ (.succ .zero))) (slow.cold slowName (v# 10)))))⟩

/-! ## The Lean model in the mode `m` -/

/-- The end of the first stage. -/
noncomputable def endM (m : Mode) (t q z : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbM m t q)) =
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubM m t q)) then lbM m t q else z

/-- **The first stage**, with what the second gives: NaN, or `F` rounded. -/
theorem endM_spec {m : Mode} {F : ℝ} {t q z : Binary64}
    (h : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lbM m t q)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ubM m t q)) → Mathri.F64.IsRound m F (lbM m t q))
    {N : Binary64} (hz : z = N ∨ Mathri.F64.IsRound m F z) :
    endM m t q z = N ∨ Mathri.F64.IsRound m F (endM m t q z) := by
  unfold endM
  split_ifs with hc
  · exact Or.inr (h hc)
  · exact hz

/-- The reduced argument of `exp` and `exp10`. -/
noncomputable def rM (m : Mode) (inv wH wL : Nat) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(kM m inv x)) (d64 wL) (zM m inv wH x) m

/-- The shifted argument of `exp2`. -/
noncomputable def s2M (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.add x (d64 wSH43) m

/-- The reduced argument of `exp2`. -/
noncomputable def r2M (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.sub (s2M m x) (d64 wSH43) m) m

/-- The word of the shifted argument. -/
noncomputable def wordM (s : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)

private theorem end_eval (m : Mode) {Γ : List Ty} (t : Var (.f64 :: Γ) .f64)
    (slow : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) (q : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (endIR t slow).evalM m pool (.cons q ρ) = endM m (Env.get (.cons q ρ) t) q
      (slow.evalM m pool (.cons (ubM m (Env.get (.cons q ρ) t) q) (.cons (lbM m (Env.get (.cons q ρ) t) q) (.cons q ρ)))) := by
  unfold endIR endM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

private theorem tab_eval (m : Mode) (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (k : Exp (.f64 :: .f64 :: .u64 :: .u64 :: Γ) τ) (v : BitVec 64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (quickTabIR T k).evalM m pool (.cons v ρ) =
      k.evalM m pool (.cons (quickTrF T v) (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v ρ)))) := rfl

private theorem q_eval (m : Mode) (W : Words) {Γ : List Ty} {τ : Ty}
    (l : Exp (.f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) .f64)
    (k : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ)
    (tr t r : Binary64) (i v : BitVec 64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (qIR W l k).evalM m pool (.cons tr (.cons t (.cons i (.cons v (.cons r ρ))))) =
      k.evalM m pool (.cons (qM5 m W.wC2 W.wC3 W.wC4 W.wC5 r (l.evalM m pool (.cons (ExecFloat.Binary.mul r r m)
        (.cons tr (.cons t (.cons i (.cons v (.cons r ρ)))))))) (.cons (ExecFloat.Binary.mul r r m)
        (.cons tr (.cons t (.cons i (.cons v (.cons r ρ))))))) := rfl

private theorem red_eval (m : Mode) (inv wH wL : Nat) {τ : Ty} (k : Exp [.u64, .f64, .f64, .f64, .f64] τ)
    (x : Binary64) (pool : Nat → Binary32) :
    (redIR inv wH wL k).evalM m pool (.cons x .nil) = k.evalM m pool (.cons (wordM (sM m inv x))
      (.cons (rM m inv wH wL x) (.cons (kM m inv x) (.cons (sM m inv x) (.cons x .nil))))) := rfl

private theorem red2_eval (m : Mode) {τ : Ty} (k : Exp [.u64, .f64, .f64, .f64] τ) (x : Binary64)
    (pool : Nat → Binary32) :
    (red2IR k).evalM m pool (.cons x .nil) = k.evalM m pool (.cons (wordM (s2M m x))
      (.cons (r2M m x) (.cons (s2M m x) (.cons x .nil)))) := rfl

theorem expFn_runM (W : Words) (T : List (BitVec 64)) (slow : Fn1D) (sn name : String) (m : Mode) (x : Binary64) :
    (expFn W T slow sn name).runM m x =
      endM m (quickTF T (wordM (sM m wQInv x))) (qM5 m W.wC2 W.wC3 W.wC4 W.wC5 (rM m wQInv wQL2H wQL2L x)
        (ExecFloat.Binary.add (rM m wQInv wQL2H wQL2L x) (quickTrF T (wordM (sM m wQInv x))) m))
        (slow.runM m x) := by
  unfold expFn Fn1D.runM
  dsimp only
  rw [red_eval, tab_eval, q_eval, end_eval]
  rfl

theorem exp10Fn_runM (W : Words) (c1 : Nat) (T : List (BitVec 64)) (slow : Fn1D) (sn name : String) (m : Mode)
    (x : Binary64) :
    (exp10Fn W c1 T slow sn name).runM m x =
      endM m (quickTF T (wordM (sM m wQInv10 x)))
        (qM5 m W.wC2 W.wC3 W.wC4 W.wC5 (rM m wQInv10 wQL2H10 wQL2L10 x)
          (ExecFloat.Binary.fma (rM m wQInv10 wQL2H10 wQL2L10 x) (d64 c1) (quickTrF T (wordM (sM m wQInv10 x))) m))
        (slow.runM m x) := by
  unfold exp10Fn Fn1D.runM
  dsimp only
  rw [red_eval, tab_eval, q_eval, end_eval]
  rfl

theorem exp2Fn_runM (W : Words) (c1 : Nat) (T : List (BitVec 64)) (slow : Fn1D) (sn name : String) (m : Mode)
    (x : Binary64) :
    (exp2Fn W c1 T slow sn name).runM m x =
      endM m (quickTF T (wordM (s2M m x))) (qM5 m W.wC2 W.wC3 W.wC4 W.wC5 (r2M m x)
        (ExecFloat.Binary.fma (r2M m x) (d64 c1) (quickTrF T (wordM (s2M m x))) m)) (slow.runM m x) := by
  unfold exp2Fn Fn1D.runM
  dsimp only
  rw [red2_eval, tab_eval, q_eval, end_eval]
  rfl

end Mathri.Exp2.DirQuick
