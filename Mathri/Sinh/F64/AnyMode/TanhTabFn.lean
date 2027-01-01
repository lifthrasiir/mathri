/-
The kernels of `tanh` on the table of `Mathri.Sinh.t2F` in any rounding mode `m`, with FMA. From `1/16` up,
row `i` of the interval of `|x|` gives `T + Tl = tanh c` and `A ≈ 1 - tanh² c` at its midpoint `c`, with the
sign of `x` on `T` and `Tl`:

    r = x - c                                        exact in every mode
    w = r²;  n = r·fma(w, 2/21, 1);  q = fma(w, fma(w, 1/105, 3/7), 1)
    l = A·n/fma(T, n, q)
    T + l                                            within 4 ulp (`tmQuickF`)
    fixDD(T, l + Tl)                                 faithful (`tmFaithF`)

Below `1/16` both take the polynomial of `Mathri.Sinh.thaF` (`thaPoly`).
-/
module

public import Mathri.Sinh.F64.P2.TanhTabFn
public import Mathri.Sinh.F64.AnyMode.TanhFn
public import Mathri.Sinh.F64.AnyMode.HypFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 a64Sgn wSgn64 wOne64 fixDD)

/-! ## The Lean model -/

/-- The numerator `r·(1 + 2/21·r²)`. -/
noncomputable def tmN (m : Mode) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.mul r (ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m) (d64 tqW1) (d64 wOne64) m) m

/-- The correction, `A·n/(q + Ts·n)`. -/
noncomputable def tmL (m : Mode) (Ts A r : Binary64) : Binary64 :=
  ExecFloat.Binary.div (ExecFloat.Binary.mul A (tmN m r) m) (ExecFloat.Binary.fma Ts (tmN m r)
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m) (ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m)
      (d64 tqW2) (d64 tqW3) m) (d64 wOne64) m) m) m

/-- `T`, with the sign of `x`, and `l`. -/
noncomputable def tmTL (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  (a64Sgn (tqTabF T x 0#64) x,
    tmL m (a64Sgn (tqTabF T x 0#64) x) (tqTabF T x 2#64) (ExecFloat.Binary.sub x (tqMid x) m))

/-- Within 4 ulp. -/
noncomputable def tmQuickF (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (tmTL m T x).1 (tmTL m T x).2 m

/-- Faithful. -/
noncomputable def tmFaithF (m : Mode) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  fixDD m (tmTL m T x).1 (ExecFloat.Binary.add (tmTL m T x).2 (a64Sgn (tqTabF T x 1#64) x) m)

/-! ## The program -/

/-- What the kernel leaves in scope: `[l, n, w, r, A, Ts, i, …]`. -/
abbrev TmCtx (Γ : List Ty) : List Ty := .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: Γ

/-- The kernel on `x` (variable 1, under `a = |x|`), then `k`. -/
def tmIR (T : List (BitVec 64)) {τ : Ty} (k : Exp (TmCtx [.f64, .f64]) τ) : Exp [.f64, .f64] τ :=
  -- i: [i, a, x]
  .note (.rem "tanh c = T and 1 - tanh^2 c = A at the midpoint c of the interval of |x|, row i") <|
  .let_ "i" (.shl (.isub (.shr (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) 47) (.word 0x7f60#64)) 2)
  -- Ts: [Ts, i, a, x]
  (.let_ "Ts" (tqSgnIR (.ofBits64 (.table "" T (.trunc (.iadd (v# 0) (.word 0#64)))))
      (.and (.bits64 (v# 2)) (.word wSgn64)))
  -- A: [A, Ts, i, a, x]
  (.let_ "A" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 2#64)))))
  -- r: [r, A, Ts, i, a, x]
  (.note (.rem "r = x - c, exact; tanh(c + r) = T + A n/(q + T n), tanh r ~ n/q") <|
  .let_ "r" (.sub64 (v# 4) (.ofBits64 (.or (.and (.bits64 (v# 4)) (.word 0xffff800000000000#64))
      (.word 0x0000400000000000#64))))
  -- w: [w, r, A, Ts, i, a, x]
  (.let_ "w" (.mul64 (v# 0) (v# 0))
  -- n: [n, w, r, A, Ts, i, a, x]
  (.let_ "n" (.mul64 (v# 1) (.fma64 (v# 0) (.f64 tqW1) (.f64 wOne64)))
  -- l: [l, n, w, r, A, Ts, i, a, x]
  (.let_ "l" (.div64 (.mul64 (v# 3) (v# 0))
      (.fma64 (v# 4) (v# 0) (.fma64 (v# 1) (.fma64 (v# 1) (.f64 tqW2) (.f64 tqW3)) (.f64 wOne64)))) k))))))

/-- The polynomial below `1/16`, the kernel and `k` from there on. -/
def tmFn (T : List (BitVec 64)) (k : Exp (TmCtx [.f64, .f64]) .f64) (name : String) : Fn1D :=
  ⟨name, .let_ "a" hyAbsIR
    (.ite (.ult (.bits64 (v# 0)) (.word wQuickLoT))
      (.note (.rem "a < 1/16: tanh a ~ a + a z h(z), z = a^2, h the odd Taylor terms up to a^15") <|
      .let_ "z" (.mul64 (v# 0) (v# 0))
      (.let_ "h" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
        (.fma64 (v# 0) (.f64 wTC15) (.f64 wTC13)) (.f64 wTC11)) (.f64 wTC9)) (.f64 wTC7))
        (.f64 wTC5)) (.f64 wTC3))
      (.let_ "hh" (v# 2) (.let_ "l" (.mul64 (v# 3) (.mul64 (v# 2) (v# 1))) (hySgnIR fixIR (v# 5))))))
      (tmIR T k))⟩

/-- Within 4 ulp. -/
def tmQuickFn (T : List (BitVec 64)) (name : String) : Fn1D := tmFn T (.add64 (v# 5) (v# 0)) name

/-- Faithful. -/
def tmFaithFn (T : List (BitVec 64)) (name : String) : Fn1D :=
  tmFn T (.note (.rem "T has a tail Tl") <| .let_ "Tl" (tqSgnIR (.ofBits64 (.table "" T (.trunc (.iadd (v# 6) (.word 1#64)))))
      (.and (.bits64 (v# 8)) (.word wSgn64)))
    (.let_ "h" (v# 6) (.let_ "hl" (.add64 (v# 2) (v# 1)) fixIR))) name

/-- `tanh x` below `1/16`. -/
noncomputable def tmSmallF (m : Mode) (x : Binary64) : Binary64 := hySgn (thaPoly m (hyAbs x)) x

theorem tmQuickFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tmQuickFn T name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat < wQuickLoT.toNat then tmSmallF m x
      else tmQuickF m T x := by
  unfold tmQuickFn tmFn tmIR Fn1D.runM hySgnIR fixIR tmSmallF tmQuickF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem tmFaithFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tmFaithFn T name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hyAbs x))).toNat < wQuickLoT.toNat then tmSmallF m x
      else tmFaithF m T x := by
  unfold tmFaithFn tmFn tmIR Fn1D.runM hySgnIR fixIR tmSmallF tmFaithF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Sinh
