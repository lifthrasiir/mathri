/-
The kernel of `Mathri.Special.Ndtri.F64.AnyMode.Row.Fn` as a function (`kerFM`), and the program in every mode.
-/
module

public import Mathri.Special.Ndtri.F64.AnyMode.Row.Fn
public import Mathri.Special.Ndtri.F64.AnyMode.Row.Table
import Mathri.Log.F64.AnyMode.NoFma.Front

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode.Row

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Special.Erfinv Mathri.Special.Erfinv.F64 Mathri.Special.Erfinv.F64.Row
  FloatLib.Floats
open Mathri.Special.Ndtri.F64.P3.Gen (wR2)

/-- The two parts of `-ln u`. -/
noncomputable def lnHM (m : Mode) (u : Binary64) : Binary64 := -lnaH m true LP LN u
noncomputable def lnLM (m : Mode) (u : Binary64) : Binary64 := -lnaL m true LP LN u

/-- The word of `q`, and `q` less the middle of its cell. -/
noncomputable def qWM (m : Mode) (u : Binary64) : BitVec 64 :=
  if tiny u = true then bits64 (add64M m (lnHM m u) (lnLM m u)) else bits64 u
noncomputable def qTM (m : Mode) (u : Binary64) : Binary64 :=
  if tiny u = true then
    add64M m (sub64M m (lnHM m u) (midW (bits64 (add64M m (lnHM m u) (lnLM m u))))) (lnLM m u)
  else sub64M m u (midW (bits64 u))

/-- The word of `z² + 1 + 1/256`, and `z²` less the multiple of `1/128` in it. -/
def cenW (m : Mode) (z : Binary64) : BitVec 64 := bits64 (add64M m (mul64M m z z) (f64w wB1))
def cenTM (m : Mode) (z : Binary64) : Binary64 :=
  sub64M m (mul64M m z z) (sub64M m (d64 (cenW m z &&& 0xffffe00000000000#64).toNat) (f64w wOne64))

/-- The kernel. -/
noncomputable def kerFM (m : Mode) (T H : List (BitVec 64)) (u z : Binary64) : Binary64 :=
  mul64M m (if isTail u = true then d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat else z)
    (rowFM m T H (if isTail u = true then qWM m u >>> 49 - 8008#64 else (cenW m z >>> 45 &&& 63#64) + 168#64)
      (if isTail u = true then qTM m u else cenTM m z))

theorem lnBody_evalM (m : Mode) (u : Binary64) : lnBody.evalM m pool (.cons u .nil) =
    (bits64 (add64M m (lnHM m u) (lnLM m u)),
      add64M m (sub64M m (lnHM m u) (midW (bits64 (add64M m (lnHM m u) (lnLM m u))))) (lnLM m u), ()) := by
  unfold lnBody lnHM lnLM
  rw [Exp.evalM, lnaCore_evalM]
  generalize lnaL m true LP LN u = l
  generalize lnaH m true LP LN u = h
  simp only [Exp.evalM, Env.get]
  rfl

private theorem rowBody_evalM (m : Mode) (T H : List (BitVec 64)) (tq tc s zz z u : Binary64) (w ic : BitVec 64)
    (b : Bool) : (rowBody false T H).evalM m pool
      (.cons tq (.cons w (.cons tc (.cons ic (.cons s (.cons zz (.cons b (.cons z (.cons u .nil))))))))) =
    mul64M m (if b = true then d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat else z)
      (rowFM m T H (if b = true then w >>> 49 - 8008#64 else ic) (if b = true then tq else tc)) := by
  have h5 : ∀ (T : List (BitVec 64)) (r : BitVec 32) (k : ℕ), (ExecFloat.Binary.ofNatBits
      (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat : Binary64) = coefW T r k := fun _ _ _ => rfl
  simp only [rowBody, Exp.evalM, Env.get, fmaNIR, Bool.false_eq_true, ite_false, coefIR, coefHIR, h5]
  rfl

theorem kerBodyM_evalM (m : Mode) (T H : List (BitVec 64)) (u z : Binary64) :
    (kerBodyM T H).evalM m pool (.cons z (.cons u .nil)) = kerFM m T H u z := by
  have h := fun p : Ty.denoteL [.u64, .f64] => rowBody_evalM m T H p.2.1 (cenTM m z) (add64M m (mul64M m z z) (f64w wB1))
    (mul64M m z z) z u p.1 ((cenW m z >>> 45 &&& 63#64) + 168#64) (isTail u)
  have e : (qWM m u, qTM m u, ()) = if tiny u = true then
      (bits64 (add64M m (lnHM m u) (lnLM m u)),
        add64M m (sub64M m (lnHM m u) (midW (bits64 (add64M m (lnHM m u) (lnLM m u))))) (lnLM m u), ())
      else (bits64 u, sub64M m u (midW (bits64 u)), ()) := by
    unfold qWM qTM; cases tiny u <;> rfl
  refine Eq.trans ?_ (h (qWM m u, qTM m u, ()))
  rw [e, ← lnBody_evalM]
  unfold kerBodyM
  generalize rowBody false T H = R
  generalize lnBody = L
  rfl

/-- `X` or `2 - X`. -/
def sideM (m : Mode) (X : Binary64) : Binary64 :=
  if (bits64 X).toNat < 0x3ff0000000000000 then X else sub64M m (f64w 0x4000000000000000) X

/-- `X - 1`, `+0` for `X = 1`. -/
def zM (m : Mode) (X : Binary64) : Binary64 :=
  if bits64 X = 0x3ff0000000000000#64 then f64w 0 else sub64M m X (f64w wOne64)

/-- The value on `[2^-1022, 1)`. -/
noncomputable def ndR (m : Mode) (T H : List (BitVec 64)) (x : Binary64) : Binary64 :=
  mul64M m (f64w wR2) (kerFM m T H (sideM m (add64M m x x)) (zM m (add64M m x x)))

theorem ndRowFn_runM (T H : List (BitVec 64)) (g : Fn1D) (rest nm : String) (m : Mode) (x : Binary64) :
    (ndRowFn T H g rest nm).runM m x = if posDom 0x3fe0000000000000 x then ndR m T H x else g.runM m x := by
  have hk := kerBodyM_evalM m T H (sideM m (add64M m x x)) (zM m (add64M m x x))
  unfold Fn1D.runM ndRowFn sideIR posDom
  generalize kerBodyM T H = K at *
  simp only [Mathri.Erf.dirCall, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold ndR
  rw [← hk]
  rfl

end Mathri.Special.Ndtri.F64.AnyMode.Row
