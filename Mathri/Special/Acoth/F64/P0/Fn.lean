/-
The faithful binary64 `acoth` as a MathriIR program, on the FMA-free logarithm of `atanh_p0`
(`lnPN W X c`, `log X + c` rounded once), `a = |x|`:

    1 < a < 3·2^25:   (log X + (T/X + e))/2     d = a - 1 (exact), q = 2/d rounded, X + T = 1 + q
    3·2^25 ≤ a:       1/a

and the sign of `x`: `acoth a = log(1 + 2/(a - 1))/2`. `e = (2 - q·d)/(d + 2)` is the first-order term
of `log(1 + 2/d) - log(1 + q)` (`Mathri.Real.log1p_recip`), its residual exact by Dekker's product.
No FMA.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Asinh.F64.P0.NoFma.Fn
public import Mathri.Log1p.F64.OnePlus

@[expose] public section

namespace Mathri.Special.Acoth.P0

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Asinh Mathri.Log1p FloatLib.Floats

/-- `log(1 + 2/d)` for `d = a - 1`. -/
noncomputable def lnD (W : L64Words) (d : Binary64) : Binary64 :=
  let q := d64 0x4000000000000000 / d
  let p := log1pT q
  lnPN W p.1 (p.2 / p.1 + resN true q d (d64 0x4000000000000000) / (d + d64 0x4000000000000000))

/-- `acoth a` for `a > 1`. -/
noncomputable def acothK (W : L64Words) (a : Binary64) : Binary64 :=
  if a < d64 0x4198000000000000 then lnD W (a - d64 0x3ff0000000000000) * d64 wHalfAt
  else d64 0x3ff0000000000000 / a

/-- `acoth`. -/
noncomputable def acothF (W : L64Words) (x : Binary64) : Binary64 :=
  if d64 0x3ff0000000000000 < d64 (absW x).toNat then a64Sgn (acothK W (d64 (absW x).toNat)) x
  else if bits64 (d64 (absW x).toNat) = 0x3ff0000000000000#64 then a64Sgn (d64 0x7ff0000000000000) x
  else d64 0x7ff8000000000000

/-- `lnD`, on `[d, …]`. -/
def lnDIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [q, d, …]
  .let_ "q" (.div64 (.f64 0x4000000000000000) (v# 0))
  -- [e, q, d, …]
  (.let_ "e" (.div64 (resNIR true (v# 0) (v# 1) (.f64 0x4000000000000000))
    (.add64 (v# 1) (.f64 0x4000000000000000)))
  -- [q, e, q, d, …], [aq, q, e, q, d, …]
  (.let_ "" (v# 1)
  (.let_ "aq" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  -- [T, X, aq, q, e, q, d, …]
  (.unpack (names := ["X", "T"]) log1pTIR
  -- [c, T, X, …], [X, c, T, X, …]
  (.let_ "c" (.add64 (.div64 (v# 0) (v# 1)) (v# 4))
  (.let_ "" (v# 2) (lnPNIR W)))))))

theorem lnDIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (d : Binary64) (ρ : Env Γ) :
    (lnDIR W).evalP pool (.cons d ρ) = lnD W d := by
  unfold lnDIR lnD
  simp only [Exp.evalP, Env.get, resNIR_eval]
  rw [log1pTIR_eval]
  simp only [Env.pushT, List.reverseAux, lnPNIR_eval, Env.get]

/-- `acoth`. -/
def acothIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 0))
    (sgn64 (.ite (.lt64 (v# 0) (.f64 0x4198000000000000))
        (.mul64 (.let_ "" (.sub64 (v# 0) (.f64 0x3ff0000000000000)) (lnDIR W)) (.f64 wHalfAt))
        (.div64 (.f64 0x3ff0000000000000) (v# 0))) (v# 1))
    (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64))
      (.flag .divByZero (.f64 0) (sgn64 (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 1)))
      (nan64 (v# 1))))

/-- The program on the data `W`. -/
def acothFn (W : L64Words) (name : String) : Fn1D := ⟨name, acothIR W⟩

theorem acothFn_run (W : L64Words) (name : String) (x : Binary64) :
    (acothFn W name).run x = acothF W x := by
  unfold Fn1D.run acothFn Exp.eval acothIR sgn64 acothF acothK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, lnDIR_eval]
  rfl

end Mathri.Special.Acoth.P0
