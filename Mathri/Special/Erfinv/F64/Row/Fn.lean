/-
The binary64 kernel of `erf⁻¹`, `erfc⁻¹` and `Φ⁻¹` (docs/erfinv.md), from one table of 256 rows of 10
coefficients (8 in `T`, 2 in `H`): the design of the binary32 kernel (`Mathri.Special.Erfinv.F32.Row.Fn`).

    u ≥ 1/2:     z·P(z² - c)        z = erf(result), u = 1 - |z|; 33 rows, c a multiple of 1/128
    otherwise    ±P(q - c)          q = u from 2^-22 on: 168 rows, 8 to a binade
                                    q = -ln u below: 45 rows, 8 to a binade

`-ln u` is the pair `h + l` of the FMA-free logarithm (`Mathri.Log.LFN.lfCoreNIR`), so that its error is below
the rounding of `q`; it takes a normal `u`. `P` has degree 9, with FMA or without (`nf`).
-/
module

public import Mathri.Special.Erfinv.Cell
public import Mathri.Special.Erfinv.F64.Row.Eval
public import Mathri.Log.F64.AnyMode.NoFma.Front
public import Mathri.Log.F64.CR.NoFma.Data
public import Mathri.Log.F64.CR.FastData
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Erfinv.F64.Row

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

/-! ## The models -/

/-- The logarithm's tables and polynomial, and its constants without FMA. -/
abbrev LP := Mathri.Log.F64.CR.FastData.P
abbrev LN := Mathri.Log.F64.CR.NoFma.Data.N

/-- The two parts of `-ln u`. -/
noncomputable def lnH (u : Binary64) : Binary64 := -lnaH .nearest true LP LN u
noncomputable def lnL (u : Binary64) : Binary64 := -lnaL .nearest true LP LN u

/-- `u` is below `2^-22`. -/
def tiny (u : Binary64) : Bool := decide ((bits64 u).toNat < 0x3e90000000000000)

/-- The word of `q`. -/
noncomputable def qW (u : Binary64) : BitVec 64 := if tiny u = true then bits64 (lnH u + lnL u) else bits64 u
/-- `q` less the middle of its cell. -/
noncomputable def qT (u : Binary64) : Binary64 :=
  if tiny u = true then lnH u - midW (bits64 (lnH u + lnL u)) + lnL u else u - midW (bits64 u)

/-- The polynomial of the row `i`. -/
def rowF (nf : Bool) (T H : List (BitVec 64)) (i : BitVec 64) (t : Binary64) : Binary64 :=
  let r := i.setWidth 32 <<< 3
  let s := i.setWidth 32 <<< 1
  F64.fmaN nf t (q9 nf t (coefW T r 1) (coefW T r 2) (coefW T r 3) (coefW T r 4) (coefW T r 5) (coefW T r 6)
    (coefW T r 7) (coefW H s 0) (coefW H s 1)) (coefW T r 0)

/-- `u < 1/2`: a tail. -/
def isTail (u : Binary64) : Bool := decide ((bits64 u).toNat < 0x3fe0000000000000)

/-- The kernel. -/
noncomputable def kerF (nf : Bool) (T H : List (BitVec 64)) (u z : Binary64) : Binary64 :=
  (if isTail u = true then d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat else z) *
    rowF nf T H (if isTail u = true then qW u >>> 49 - 8008#64 else (bits64 (z * z + f64w wB) &&& 63#64) + 168#64)
      (if isTail u = true then qT u else cenT z)

/-! ## The terms -/

variable {Γ : List Ty}

/-- The coefficient `k`, of `T` or of `H`. -/
def coefIR (T : List (BitVec 64)) (r : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "erfinv_rows" T (.iadd r (.word (BitVec.ofNat 32 k))))
def coefHIR (H : List (BitVec 64)) (r : Exp Γ .u32) (k : ℕ) : Exp Γ .f64 :=
  .ofBits64 (.table "erfinv_rows_hi" H (.iadd r (.word (BitVec.ofNat 32 k))))

def midIR (w : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.or (.and w (.word 0xfffe000000000000#64)) (.word 0x1000000000000#64))

/-- `(qW, qT)` for `u` below `2^-22`. -/
def lnBody : Exp [.f64] (.tup [.u64, .f64]) :=
  .note (.rem "q = -log(u) = -(h + l), 2^-1022 <= u < 2^-22: its word, and q minus the middle of its row.") <|
  LFN.lfCoreNIR true LP LN <|
    .let_ "nh" (.neg64 (v# 2)) <|
    .let_ "nl" (.neg64 (v# 1)) <|
    .let_ "w" (.bits64 (.add64 (v# 1) (v# 0))) <|
    .tcons (v# 0) (.tcons (.add64 (.sub64 (v# 2) (midIR (v# 0))) (v# 1)) .tnil)

/-- The kernel once both arguments are known: on `[tq, w, tc, ic, s, zz, tail, z, u]`. -/
def rowBody (nf : Bool) (T H : List (BitVec 64)) :
    Exp [.f64, .u64, .f64, .u64, .f64, .f64, .bool, .f64, .f64] .f64 :=
  .let_ "iq" (.isub (.shr (v# 1) 49) (.word 8008#64)) <|
  .let_ "sg" (.ofBits64 (.or (.word 0x3ff0000000000000#64) (.and (.bits64 (v# 8)) (.word wSgn64)))) <|
  -- [sg, iq, tq, w, tc, ic, s, zz, tail, z, u]
  .let_ "i" (.ite (v# 8) (v# 1) (v# 5)) <|
  .let_ "t" (.ite (v# 9) (v# 3) (v# 5)) <|
  .let_ "m" (.ite (v# 10) (v# 2) (v# 11)) <|
  -- [m, t, i, …]
  .note (.rem "\nc0 + t*Q(t), the polynomial of degree 9 of the row, Q by Estrin's scheme.") <|
  .let_ "r" (.shl (.trunc (v# 2)) 3) <|
  .let_ "rh" (.shl (.trunc (v# 3)) 1) <|
  .let_ "t2" (.mul64 (v# 3) (v# 3)) <|
  .let_ "t4" (.mul64 (v# 0) (v# 0)) <|
  -- [t4, t2, rh, r, m, t, i, …]
  .let_ "hi" (fmaNIR nf (v# 0) (coefHIR H (v# 2) 1)
    (fmaNIR nf (v# 1) (fmaNIR nf (v# 5) (coefHIR H (v# 2) 0) (coefIR T (v# 3) 7))
      (fmaNIR nf (v# 5) (coefIR T (v# 3) 6) (coefIR T (v# 3) 5)))) <|
  .let_ "lo" (fmaNIR nf (v# 2) (fmaNIR nf (v# 6) (coefIR T (v# 4) 4) (coefIR T (v# 4) 3))
    (fmaNIR nf (v# 6) (coefIR T (v# 4) 2) (coefIR T (v# 4) 1))) <|
  -- [lo, hi, t4, t2, rh, r, m, t, i, …]
  .mul64 (v# 6) (fmaNIR nf (v# 7) (fmaNIR nf (v# 2) (v# 1) (v# 0)) (coefIR T (v# 5) 0))

/-- The kernel, on `[z, u]`. -/
def kerBody (nf : Bool) (T H : List (BitVec 64)) : Exp [.f64, .f64] .f64 :=
  .note (.rem "u >= 1/2: the row of z^2 rounded to a multiple of 1/128, which the addition of") <|
  .note (.rem "1.5*2^45 leaves in the low bits of s; tc = z^2 minus that.") <|
  .let_ "tail" (.ult (.bits64 (v# 1)) (.word 0x3fe0000000000000#64)) <|
  .let_ "zz" (.mul64 (v# 1) (v# 1)) <|
  .let_ "s" (.add64 (v# 0) (.f64 wB)) <|
  -- [s, zz, tail, z, u]
  .let_ "ic" (.iadd (.and (.bits64 (v# 0)) (.word 63#64)) (.word 168#64)) <|
  .let_ "tc" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wB))) <|
  -- [tc, ic, s, zz, tail, z, u]
  .note (.rem "\nElse the row of q = u, or -log(u) for u < 2^-22, 8 to a binade; w is the word of q,") <|
  .note (.rem "tq = q minus the middle of the row.") <|
  .unpack (names := ["w", "tq"]) (.ite (.expect (.ult (.bits64 (v# 6)) (.word 0x3e90000000000000#64)) false)
    (.call (ps := [.f64]) (params := ["u"]) "erfinv_log_row" .dontCare lnBody (.tcons (v# 6) .tnil))
    (.tcons (.bits64 (v# 6)) (.tcons (.sub64 (v# 6) (midIR (.bits64 (v# 6)))) .tnil))) <|
  rowBody nf T H

/-- A call of the kernel. -/
def kerIR (nf : Bool) (T H : List (BitVec 64)) (u z : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) (params := ["u", "z"]) (if nf then "erfinv_row_nf" else "erfinv_row") .hot
    (kerBody nf T H) (.tcons u (.tcons z .tnil))

/-! ## The terms are the models -/

abbrev pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

theorem midIR_eval (w : Exp Γ .u64) (ρ : Env Γ) : (midIR w).evalP pool ρ = midW (w.evalP pool ρ) := rfl

theorem lnBody_eval (u : Binary64) : lnBody.evalP pool (.cons u .nil) =
    (bits64 (lnH u + lnL u), lnH u - midW (bits64 (lnH u + lnL u)) + lnL u, ()) := by
  rw [← Exp.evalM_nearest]
  unfold lnBody lnH lnL
  rw [Exp.evalM, lnaCore_evalM]
  generalize lnaL .nearest true LP LN u = l
  generalize lnaH .nearest true LP LN u = h
  simp only [Exp.evalM, Env.get]
  rfl

/-- The row's polynomial, from the choice of its row, argument and multiplier. -/
private theorem rowBody_eval (nf : Bool) (T H : List (BitVec 64)) (tq tc s zz z u : Binary64) (w ic : BitVec 64)
    (b : Bool) : (rowBody nf T H).evalP pool
      (.cons tq (.cons w (.cons tc (.cons ic (.cons s (.cons zz (.cons b (.cons z (.cons u .nil))))))))) =
    (if b = true then d64 (0x3ff0000000000000#64 ||| (bits64 z &&& wSgn64)).toNat else z) *
      rowF nf T H (if b = true then w >>> 49 - 8008#64 else ic) (if b = true then tq else tc) := by
  have h5 : ∀ (T : List (BitVec 64)) (r : BitVec 32) (k : ℕ), (ExecFloat.Binary.ofNatBits
      (T.getD ((r + BitVec.ofNat 32 k).toNat % T.length) 0).toNat : Binary64) = coefW T r k := fun _ _ _ => rfl
  simp only [rowBody, Exp.evalP, Env.get, fmaNIR_eval, coefIR, coefHIR, h5]
  rfl

theorem kerIR_eval (nf : Bool) (T H : List (BitVec 64)) (u z : Exp Γ .f64) (ρ : Env Γ) :
    (kerIR nf T H u z).evalP pool ρ = kerF nf T H (u.evalP pool ρ) (z.evalP pool ρ) := by
  show (kerBody nf T H).evalP pool (.cons (z.evalP pool ρ) (.cons (u.evalP pool ρ) .nil)) = _
  generalize z.evalP pool ρ = z'
  generalize u.evalP pool ρ = u'
  have h := fun p : Ty.denoteL [.u64, .f64] => rowBody_eval nf T H p.2.1 (cenT z') (z' * z' + f64w wB) (z' * z') z' u'
    p.1 ((bits64 (z' * z' + f64w wB) &&& 63#64) + 168#64) (isTail u')
  have e : (qW u', qT u', ()) = if tiny u' = true then
      (bits64 (lnH u' + lnL u'), lnH u' - midW (bits64 (lnH u' + lnL u')) + lnL u', ())
      else (bits64 u', u' - midW (bits64 u'), ()) := by
    unfold qW qT; cases tiny u' <;> rfl
  refine Eq.trans ?_ (h (qW u', qT u', ()))
  rw [e, ← lnBody_eval]
  unfold kerBody
  generalize rowBody nf T H = R
  generalize lnBody = L
  rfl

end Mathri.Special.Erfinv.F64.Row
