/-
The binary64 `atan2pi` of the directed modes on the rows of `mathri_atan2pif_cr`, one division: the kernel
`Mathri.Atan2.Row.KerM` with its quotient times `1/π`, in the frame of `Mathri.Atan2.F64.AnyMode.RowFn`. The far
quotients are `(|y|/|x|)·(1/π)`, in two roundings for the loose programs (`a2pLooseIR`). For `_p0` (`a2pTightIR`) it is
a double-double on the significands with the ending of `Mathri.F64.Nudge`, times the power of two that the exponents
give, or `0` where the result is below half the least subnormal number. It leaves a subnormal `y` and the
results about the least normal number undecided. Its quotient is behind a branch, so that the constants do not wait
for it (`a2pNeed`).
-/
module

public import Mathri.Atan2.F64.AnyMode.RowFn
public import Mathri.Atan2.F64.AnyMode.NoFma.Fn
public import Mathri.Atanpi.F32.CR.Atan2Row.Rows
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.F64.CR.Atan2ZFn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.Atan2 Mathri.Atan2.Row Mathri.Atan2.F64.AnyMode Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

noncomputable section

/-- The kernel of `atan2pi`: the quotient times `wIPh + wIPl ≈ 1/π`, the row and `C` in the unit of the result. -/
def kmPiF (W : KcW) (m : Mode) (a b c t C g : Binary64) : Binary64 :=
  let q := kmQuot m a b c g
  let f := kmFront m t C g
  let ph := ExecFloat.Binary.mul q.1 (d64 wIPh) m
  let pe := ExecFloat.Binary.fma q.1 (d64 wIPh) (-ph) m
  kmEnd W m f.1 ph q.1
    (ExecFloat.Binary.fma (ExecFloat.Binary.mul q.2.1 (d64 wIPh) m) q.2.2
      (ExecFloat.Binary.add (ExecFloat.Binary.fma q.1 (d64 wIPl) pe m) f.2 m) m)

/-- `(a/b)/π` in two roundings. -/
def a2pLoose (m : Mode) (a b : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (ExecFloat.Binary.div a b m) (d64 wIPh) m

/-- `(n/d)/π` for significands `n`, `d`, faithful. -/
def a2pSig (m : Mode) (n d : Binary64) : Binary64 :=
  let q := ExecFloat.Binary.div n d m
  let RK := ExecFloat.Binary.mul (ExecFloat.Binary.div (d64 wOne64) d m) (d64 wIPh) m
  let h := ExecFloat.Binary.mul q (d64 wIPh) m
  let l := ExecFloat.Binary.fma (ExecFloat.Binary.fma (-q) d n m) RK
    (ExecFloat.Binary.fma q (d64 wIPl) (ExecFloat.Binary.fma q (d64 wIPh) (-h) m) m) m
  nudgeDD m h l

/-- How far the exponent of `b` is above that of `a`, as a word `e·2^52`. -/
def a2pE (a b : Binary64) : BitVec 64 := nfExp (bits64 b) - nfExp (bits64 a)

/-- Whether that is from `1019` to `1077`. -/
def a2pMid (a b : Binary64) : Bool :=
  decide ((a2pE a b - 0x3fb0000000000000#64).toNat < (0x03a0000000000001#64).toNat)

/-- Whether it is at most `1018`. -/
def a2pNear (a b : Binary64) : Bool := decide ((a2pE a b).toNat < (0x3fb0000000000000#64).toNat)

/-- `(a/b)/π`, faithful; NaN for a subnormal `a` and for results about the least normal number. -/
def a2pTight (m : Mode) (a b : Binary64) : Binary64 :=
  let r := ExecFloat.Binary.mul (a2pSig m (d64 (nfSigW (bits64 a)).toNat) (d64 (nfSigW (bits64 b)).toNat))
    (d64 (if a2pNear a b = true then 0x3ff0000000000000#64 - a2pE a b else 0x3ff0000000000000#64).toNat) m
  if (bits64 a).toNat < (0x0010000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if a2pMid a b = true then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if a2pNear a b = true then r else d64 wZero64

/-- Whether the quotient is needed: `x`, of word `ux`, is positive and the exponent of `b` is above that of `a` by at
most `1018`. -/
def a2pNeed (ux : BitVec 64) (a b : Binary64) : Bool :=
  decide ((a2pE a b ||| (ux &&& 0x8000000000000000#64)).toNat < (0x3fb0000000000000#64).toNat)

/-- `a2pTight` for a positive `x`, of word `ux`, with the quotient in an arm of its own. -/
def a2pTightX (m : Mode) (ux : BitVec 64) (a b : Binary64) : Binary64 :=
  if a2pNeed ux a b = true then
    if (bits64 a).toNat < (0x0010000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
    else ExecFloat.Binary.mul (a2pSig m (d64 (nfSigW (bits64 a)).toNat) (d64 (nfSigW (bits64 b)).toNat))
      (d64 (0x3ff0000000000000#64 - a2pE a b).toNat) m
  else if (bits64 a).toNat < (0x0010000000000000#64).toNat then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else if a2pMid a b = true then ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else d64 wZero64

theorem a2pTightX_eq (m : Mode) {ux : BitVec 64} (h : ux.toNat < (0x8000000000000000#64).toNat) (a b : Binary64) :
    a2pTightX m ux a b = a2pTight m a b := by
  have h0 : ux &&& 0x8000000000000000#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change ux.toNat &&& 2 ^ 63 = 0
    rw [Nat.and_two_pow, Nat.testBit_lt_two_pow (show ux.toNat < 2 ^ 63 from h)]
    rfl
  have h1 : a2pNeed ux a b = a2pNear a b := by
    unfold a2pNeed a2pNear
    rw [h0, BitVec.or_zero]
  have h2 : a2pNear a b = true → a2pMid a b = false := by
    unfold a2pNear a2pMid
    generalize a2pE a b = e
    intro h
    have h := of_decide_eq_true h
    have := e.isLt
    rw [decide_eq_false_iff_not, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat] at h ⊢
    omega
  unfold a2pTightX a2pTight
  rw [h1]
  by_cases hn : a2pNear a b = true
  · simp only [hn, h2 hn, Bool.false_eq_true, ↓reduceIte]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]

end

section
variable {Γ : List Ty}

/-- `kmPiF`, on `[g, C, t, c, b, a, …]`. -/
def kmPiIR (W : KcW) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .unpack (ts := [.f64, .f64, .f64]) (names := ["z", "R", "r"]) kmQuotIR
  (.let_ "fh" (.note (.rem "fh + fl = g*t + C, the angle of the centre and the constant over pi.") <|
      .fma64 (v# 3) (v# 5) (v# 4))
  -- [fh, r, R, z, g, C, t, …]
  (.let_ "fl" (.fma64 (v# 4) (v# 6) (.sub64 (v# 5) (v# 0)))
  (.let_ "ph" (.note (.rem "z/pi = ph + z*IPl + its rounding error.") (.mul64 (v# 4) (.f64 wIPh)))
  (.let_ "pl" (.fma64 (v# 5) (.f64 wIPl) (.fma64 (v# 5) (.f64 wIPh) (.neg64 (v# 0))))
  -- [pl, ph, fl, fh, r, R, z, …]
  (.let_ "x1" (.fma64 (.mul64 (v# 5) (.f64 wIPh)) (v# 4) (.add64 (v# 0) (v# 2)))
  (.let_ "fh1" (v# 4) (.let_ "ph1" (v# 3) (.let_ "z1" (v# 9) (.let_ "x" (v# 3) (kmEndIR W))))))))))

theorem kmPiIR_evalM (W : KcW) (m : Mode) (pool : Nat → Binary32) (a b c t C g : Binary64)
    (ρ : Env Γ) : (kmPiIR W).evalM m pool (.cons g (.cons C (.cons t (.cons c (.cons b (.cons a ρ)))))) =
      kmPiF W m a b c t C g := by
  simp only [kmPiIR, Exp.evalM, Env.pushT, List.reverseAux, Env.get, kmQuotIR_evalM, kmEndIR_evalM]
  rfl

/-- `a2pLoose`, on `[b, a, …]`. -/
def a2pLooseIR : Exp (.f64 :: .f64 :: Γ) .f64 := .mul64 (.div64 (v# 1) (v# 0)) (.f64 wIPh)

/-- `a2pSig`, on `[d, n, …]`. -/
def a2pSigIR : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "q0" (.div64 (v# 1) (v# 0))
  (.let_ "RK" (.mul64 (.div64 (.f64 wOne64) (v# 1)) (.f64 wIPh))
  (.let_ "h" (.mul64 (v# 1) (.f64 wIPh))
  -- [h, RK, q, d, n]
  (.let_ "l" (.fma64 (.fma64 (.neg64 (v# 2)) (v# 3) (v# 4)) (v# 1) (.fma64 (v# 2) (.f64 wIPl) (.fma64 (v# 2) (.f64 wIPh) (.neg64 (v# 0)))))
  nudgeDDIR)))

theorem a2pSigIR_evalM (m : Mode) (pool : Nat → Binary32) (n d : Binary64) (ρ : Env Γ) :
    a2pSigIR.evalM m pool (.cons d (.cons n ρ)) = a2pSig m n d := by
  simp only [a2pSigIR, Exp.evalM, Env.get, nudgeDDIR_evalM, a2pSig]

/-- `a2pTightX`, on `[b, a]` before `flatEnv`. -/
def a2pTightIR : Exp (.f64 :: .f64 :: Flat) .f64 :=
  .note (.rem "ew/2^52: the difference of the exponents, negative for |y| > |x|. The quotient is needed for\n\
      x > 0 and ew/2^52 <= 1018 only; the constants need not wait for it.") <|
  .let_ "ew" (.isub (.and (.bits64 (v# 0)) (.word 0x7ff0000000000000#64))
    (.and (.bits64 (v# 1)) (.word 0x7ff0000000000000#64)))
  -- [ew, b, a, hi, lo, inv, ax, ay, ux, uy, x, y]
  (.ite (.ult (.or (v# 0) (.and (v# 8) (.word 0x8000000000000000#64))) (.word 0x3fb0000000000000#64))
    (.note (.rem "n/d: the significands in [1, 2).") <|
     .let_ "n" (.ofBits64 (.or (.and (.bits64 (v# 2)) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
    (.let_ "d" (.ofBits64 (.or (.and (.bits64 (v# 2)) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64)))
    (.let_ "r0" a2pSigIR
    -- [r0, d, n, ew, b, a]
    (.note (.rem "Scaled back, exactly. A subnormal |y|: undecided.") <|
     .let_ "r1" (.mul64 (v# 0) (.ofBits64 (.isub (.word 0x3ff0000000000000#64) (v# 3))))
     (.ite (.expect (.ult (.bits64 (v# 6)) (.word 0x0010000000000000#64)) false)
      (.ofBits64 (.word 0x7ff8000000000000#64)) (v# 0))))))
    (.note (.rem "A subnormal |y|, or a result about the least normal number: undecided. Below the least\n\
        subnormal number it may be 0.") <|
     .ite (.expect (.ult (.bits64 (v# 2)) (.word 0x0010000000000000#64)) false) (.ofBits64 (.word 0x7ff8000000000000#64))
      (.ite (.expect (.ult (.isub (v# 0) (.word 0x3fb0000000000000#64)) (.word 0x03a0000000000001#64)) false)
        (.ofBits64 (.word 0x7ff8000000000000#64)) (.f64 wZero64))))

theorem a2pTightIR_evalM (m : Mode) (pool : Nat → Binary32) (a b y x : Binary64) :
    a2pTightIR.evalM m pool (.cons b (.cons a (flatEnv y x))) = a2pTightX m (bits64 x) a b := by
  unfold flatEnv
  simp only [a2pTightIR, Exp.evalM, Env.get, a2pSigIR_evalM]
  unfold a2pTightX
  have e0 : decide ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) &&& 0x7ff0000000000000#64) -
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7ff0000000000000#64)) |||
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat <
        (0x3fb0000000000000#64).toNat) = a2pNeed (bits64 x) a b := rfl
  have e1 : decide ((((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) &&& 0x7ff0000000000000#64) -
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7ff0000000000000#64)) - 0x3fb0000000000000#64).toNat <
        (0x03a0000000000001#64).toNat) = a2pMid a b := rfl
  simp only [e0, e1]
  rcases a2pNeed (bits64 x) a b with _ | _
  · rcases a2pMid a b with _ | _ <;> simp only [decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · simp only [decide_eq_true_eq, ↓reduceIte]; rfl

end

/-- The program around the far quotients `q`. -/
def a2pRow (q : Exp (.f64 :: .f64 :: Flat) .f64) : Fn2D := ⟨"mathri_atan2pi_p0_any",
  flatIR (rowNearIR Mathri.Atanpi.F32.CR.Atan2Row.Data.K (kmPiIR kcW)) (farMIR wHalf64 wOne64 q)⟩

/-- The faithful program of the directed modes. -/
def a2pFn : Fn2D := a2pRow a2pTightIR

/-- The program of the loose promises, within 16 ulp. -/
def a2pLooseFn : Fn2D := a2pRow a2pLooseIR

end Mathri.Atanpi.F64.AnyMode
