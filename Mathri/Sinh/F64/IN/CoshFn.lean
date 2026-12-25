/-
The binary64 `cosh_in` as a MathriIR program: the shell `Mathri.Sinh.hypInFnG` (even) with

    |x| < 2^-26           → [1, succ 1] (`1` alone at `x = ±0`)
    2^-26 ≤ |x| < 26      → the middle path of `cr` with the last step of `zStepW` (`chMidInIR`)
    26 ≤ |x| < overflow   → the big path of `cr`, likewise, then the scaling (`chBigInIR`)
    from the overflow word → [the largest finite binary64, +∞]

the fast paths falling back on the cold accurate path `cosh_accurate_in` (`chAccInCall`) behind
the exceptions of `Mathri.TMD.coshInHard` (`chInAccIR`). The kernel is any `exp` kernel program,
and the square `lo` of the big path is FMA's or Dekker's (`chBigInIR`, `nfChBigInIR`).
-/
module

public import Mathri.Sinh.F64.IN.Fn
public import Mathri.Sinh.F64.IN.CoshLinAcc
public import Mathri.Sinh.F64.IN.FastCosh
public import Mathri.Sinh.F64.IN.TMD
public import Mathri.Sinh.F64.NoFma.Fn
public import Mathri.F64.ExcIR
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The middle path of `cosh_in` on `a` on top of the context. -/
def chMidInIR (kerIR : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "Middle path (|x| < 26): cosh a = (e^a + e^-a) / 2 from two exp kernels.") <|
  .unpack (names := ["thp", "flp", "sbp"]) kerIR
  -- [na, sbp, flp, thp, a, …]
  (.let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) kerIR
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "q = 2^(ie-1), by the exponent; P = thp qp and N = thn qn are exact") <|
  .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s + l ~ cosh a: s + e = P + N (Fast2Sum), l adds the low parts") <|
  .let_ "s" (.add64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.ite (.lt64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.sub64 (.var (.succ (.succ .zero))) (.sub64 (.var .zero) (.var (.succ .zero))))
      (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero))))))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "l" (.add64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [W, l, e, s, …]
  (.note (.rem "error bound W = s 2^-62: take y = s + l toward zero (d = exact error of y)") <|
  .let_ "W" (.mul64 (.var (.succ (.succ .zero))) (.f64 wE62))
  -- [y, W, l, e, s, …]
  (.let_ "y" (.add64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
  -- [d, y, W, l, e, s, …]
  (.let_ "d" (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)) (.var (.succ (.succ .zero))))
  (.note (.rem "if |W| >= |d| the sign is unsure: NaN, which sends to the accurate path") <|
  .ite (.ult (.and (.bits64 (.var (.succ (.succ .zero)))) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (.var (.succ .zero))) (.shr (.xor (.bits64 (.var .zero)) (.bits64 (.var (.succ .zero)))) 63)))
    (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))))))

/-- The big path of `cosh_in` on `a` on top of the context, with `lo` from `[hi, sb, fl, th, …]`. -/
def chBigInIRG (kerIR : Ker64IR) (lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64)
    {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .note (.rem "Big path (a >= 26): e^-a is negligible; cosh a ~ (e^(a/2))^2 / 2.") <|
  .let_ "h" (.mul64 (.var .zero) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (names := ["th", "fl", "sb"]) kerIR
  -- [hi, sb, fl, th, …]
  (.note (.rem "(th + fl)^2 = hi + lo + m, with lo the exact error of hi = th^2") <|
  .let_ "hi" (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  -- [lo, hi, sb, fl, th, …]
  (.let_ "lo" lo
  -- [m, lo, hi, sb, fl, th, …]
  (.let_ "m" (.mul64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
  -- [K, m, lo, hi, sb, fl, th, …]
  (.let_ "K" (.shl (.shr (.var (.succ (.succ (.succ .zero)))) 12) 52)
  -- [t, K, m, lo, hi, …]
  (.let_ "t" (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  -- [W, t, K, m, lo, hi, …]
  (.note (.rem "error bound W = hi 2^-61: y = hi + t toward zero, then scale by 2^(2 ie - 1)") <|
  .let_ "W" (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [y, W, t, K, m, lo, hi, …]
  (.let_ "y" (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [d, y, W, t, K, m, lo, hi, …]
  (.let_ "d" (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var .zero)) (.var (.succ (.succ .zero))))
  (.note (.rem "if |W| >= |d| the sign is unsure: NaN, which sends to the accurate path") <|
  .ite (.ult (.and (.bits64 (.var (.succ (.succ .zero)))) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)))
    -- [z, d, y, W, t, K, …]
    (.let_ "z" (.ofBits64 (.isub (.bits64 (.var (.succ .zero))) (.shr (.xor (.bits64 (.var .zero)) (.bits64 (.var (.succ .zero)))) 63)))
      (.ofBits64 (.iadd (.iadd (.iadd (.bits64 (.var .zero)) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.word 0xfff0000000000000#64))))
    (.ofBits64 (.word 0x7ff8000000000000#64))))))))))))

/-- `lo` by FMA. -/
def fmaLoIR {Γ : List Ty} : Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64 :=
  .fma64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))) (.neg64 (.var .zero))

/-- `lo` by Dekker's square. -/
def dkLoIR {Γ : List Ty} : Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64 :=
  nfDkCall (.var (.succ (.succ (.succ .zero)))) (.var .zero)

/-- The fast path of `cosh_in` on `[a, ax, ux, x]`. -/
def chInFastIR (kerIR : Ker64IR) (lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp [.f64, .u64, .u64, .f64] .f64 :=
  .ite (.ult (.bits64 (.var .zero)) (.word wMidCh64)) (chMidInIR kerIR) (chBigInIRG kerIR lo)

/-- The fast path of `cosh_in`. -/
noncomputable def chInFastK (ker : Ker64) (sq : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < wMidCh64.toNat then chMidInK ker a
  else chBigInK ker sq a

theorem chInFastIR_fma {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) :
    HypFastIR (chInFastIR kerIR fmaLoIR) (chInFastK ker fmaSq) := by
  intro a ρ
  unfold Ker64IR.Eval at hk
  simp only [chInFastIR, chInFastK, chMidInIR, chBigInIRG, fmaLoIR, chMidInK, chBigInK, zStepWF,
    zStepW, stepZ, chScaleK, fmaSq, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

theorem chInFastIR_dk {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) :
    HypFastIR (chInFastIR kerIR dkLoIR) (chInFastK ker dkE) := by
  intro a ρ
  unfold Ker64IR.Eval at hk
  simp only [chInFastIR, chInFastK, chMidInIR, chBigInIRG, dkLoIR, nfDkCall,
    nfDkIR, chMidInK, chBigInK, zStepWF, zStepW, stepZ, chScaleK, scaleIR, Exp.evalP,
    hk, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

/-- The exceptions as pairs of the word of `|x|` and that of the end toward zero. -/
def hardZ (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := l.map fun h => (h.1, zW h.2.1 h.2.2)

/-- The accurate path of `cosh_in` on `[ax, y, a, ax, ux, x]`: the exceptions, then
`cosh_accurate_in`. -/
def chInAccIR (I : ℕ) (D : A64Data) : Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .let_ "w" (.var .zero) (excIR (.word 0#64) (hardZ Mathri.TMD.coshInHard) (chAccInCall I D _))

/-- `2^-26`. -/
def wTinyIn64 : BitVec 64 := 0x3e50000000000000#64

/-- `cosh` on `|x| < 2^-26`: `endsSF(1, ax)`. -/
def chInTinyIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| < 2^-26: cosh x lies just above 1") <|
  .let_ "one" (.ofBits64 (.word 0x3ff0000000000000#64)) (.let_ "e" (.var (.succ .zero)) endsSIR)

/-- `cosh(±∞) = +∞`. -/
def chInInfIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word 0x7ff0000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff0000000000000#64)) .tnil)

/-- The binary64 `cosh_in` on any kernel program and `lo`. -/
def coshInFnG (kerIR : Ker64IR) (lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64)
    (I : ℕ) (D : A64Data) (name : String) : Fn1DI :=
  hypInFnG name false wTinyIn64 wHiCh64 0x7fefffffffffffff#64 chInTinyIR chInInfIR
    (chInFastIR kerIR lo) (chInAccIR I D)

end Mathri.Sinh
