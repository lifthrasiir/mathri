/-
The binary64 `sinh_in` as a MathriIR program: the shell `Mathri.Sinh.hypInFnG` (odd) with

    |x| < 2^-26           → [x, succ x] toward `+∞` (`x` alone at `x = ±0`)
    2^-26 ≤ |x| < 1/16    → the polynomial path of `cr` with the last step of `zStepW` (`shPolyInIR`)
    1/16 ≤ |x| < 26       → the middle path of `cr`, likewise (`shMidInIR`)
    26 ≤ |x| < overflow   → the big path of `cosh_in` (`Mathri.Sinh.chBigInIRG`)
    from the overflow word → [the largest finite binary64, +∞]

and the sign of `x` put back, the fast paths falling back on the cold accurate paths
`sinh_accurate_small_in` below `1/16` and `sinh_accurate_in` above, behind the exceptions of
`Mathri.TMD.sinhInHard` (`shInAccIR`).
-/
module

public import Mathri.Sinh.F64.IN.CoshFn
public import Mathri.Sinh.F64.IN.FastShPoly
public import Mathri.Sinh.F64.IN.FastShMid
public import Mathri.Sinh.F64.IN.SinhLinAccS
public import Mathri.Sinh.F64.IN.SinhLinAccB
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

/-- The polynomial path of `sinh_in` on `a` on top of the context. -/
def shPolyInIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [a2, a, …]
  .note (.rem "Small path: sinh a ~ a + n, n = a a^2 q(a^2) (odd Taylor terms up to a^9)") <|
  .let_ "a2" (.mul64 (.var .zero) (.var .zero))
  -- [n, a2, a, …]
  (.let_ "n" (.mul64 (.mul64 (.var (.succ .zero)) (.var .zero))
      (.add64 (.f64 wS3d) (.mul64 (.var .zero) (.add64 (.f64 wS5d) (.mul64 (.var .zero)
        (.add64 (.f64 wS7d) (.mul64 (.var .zero) (.f64 wS9d))))))))
  -- [W, n, a2, a, …]
  (.note (.rem "error bound W = n 2^-50: take y = a + n toward zero, NaN if unsure") <|
  .let_ "W" (.mul64 (.var .zero) (.f64 wE50))
  -- [y, W, n, a2, a, …]
  (.let_ "y" (.add64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
  -- [d, y, W, n, a2, a, …]
  (.let_ "d" (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)) (.var (.succ (.succ .zero))))
  (.ite (.ult (.and (.bits64 (.var (.succ (.succ .zero)))) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (.var (.succ .zero))) (.shr (.xor (.bits64 (.var .zero)) (.bits64 (.var (.succ .zero)))) 63)))
    (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-- The middle path of `sinh_in` on `a` on top of the context. -/
def shMidInIR (kerIR : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "Middle sinh path: sinh a = (e^a - e^-a) / 2 from two exp kernels.") <|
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
  (.note (.rem "s + l ~ sinh a: s + e = P - N (Fast2Sum), l adds the low parts") <|
  .let_ "s" (.sub64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.sub64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "l" (.add64 (.var .zero) (.sub64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [W, l, e, s, N, P, …]
  (.note (.rem "error bound W = P 2^-61: take y = s + l toward zero (d = exact error of y)") <|
  .let_ "W" (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [y, W, l, e, s, …]
  (.let_ "y" (.add64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
  -- [d, y, W, l, e, s, …]
  (.let_ "d" (.add64 (.sub64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var .zero)) (.var (.succ (.succ .zero))))
  (.note (.rem "if |W| >= |d| the sign is unsure: NaN, which sends to the accurate path") <|
  .ite (.ult (.and (.bits64 (.var (.succ (.succ .zero)))) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (.var (.succ .zero))) (.shr (.xor (.bits64 (.var .zero)) (.bits64 (.var (.succ .zero)))) 63)))
    (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))))))

/-- The fast path of `sinh_in` on `[a, ax, ux, x]`. -/
def shInFastIR (kerIR : Ker64IR) (lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp [.f64, .u64, .u64, .f64] .f64 :=
  .ite (.ult (.bits64 (.var .zero)) (.word wPolyShCR)) shPolyInIR
    (.ite (.ult (.bits64 (.var .zero)) (.word wMidCh64)) (shMidInIR kerIR) (chBigInIRG kerIR lo))

/-- The fast path of `sinh_in`. -/
noncomputable def shInFastK (ker : Ker64) (sq : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < wPolyShCR.toNat then shPolyIn a
  else if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < wMidCh64.toNat then shMidInK ker a
  else chBigInK ker sq a

theorem shPolyInIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shPolyInIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = shPolyIn a := by
  simp only [shPolyInIR, shPolyIn, zStepWF, zStepW, stepZ, Exp.evalP, Env.get,
    decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

theorem shMidInIR_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (shMidInIR kerIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      shMidInK ker a := by
  unfold Ker64IR.Eval at hk
  simp only [shMidInIR, shMidInK, zStepWF, zStepW, stepZ, scaleIR, Exp.evalP, hk, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

theorem chBigInIR_fma_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (chBigInIRG kerIR fmaLoIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      chBigInK ker fmaSq a := by
  unfold Ker64IR.Eval at hk
  simp only [chBigInIRG, fmaLoIR, chBigInK, zStepWF, stepZ, chScaleK, fmaSq, Exp.evalP, hk,
    Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

theorem chBigInIR_dk_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (chBigInIRG kerIR dkLoIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      chBigInK ker dkE a := by
  unfold Ker64IR.Eval at hk
  simp only [chBigInIRG, dkLoIR, nfDkCall, nfDkIR, chBigInK, zStepWF, stepZ, chScaleK, Exp.evalP,
    hk, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

theorem shInFastIR_fma {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) :
    HypFastIR (shInFastIR kerIR fmaLoIR) (shInFastK ker fmaSq) := by
  intro a ρ
  simp only [shInFastIR, shInFastK, Exp.evalP, Env.get, decide_eq_true_eq, shPolyInIR_eval,
    shMidInIR_eval hk, chBigInIR_fma_eval hk]

theorem shInFastIR_dk {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) :
    HypFastIR (shInFastIR kerIR dkLoIR) (shInFastK ker dkE) := by
  intro a ρ
  simp only [shInFastIR, shInFastK, Exp.evalP, Env.get, decide_eq_true_eq, shPolyInIR_eval,
    shMidInIR_eval hk, chBigInIR_dk_eval hk]

/-- Two accurate paths behind exceptions, on `[ax, y, a, ax, ux, x]`: the exceptions `hard`, then
`S` below the word `cut` and `B` above. -/
def accIR2 (hard : List (ℕ × ℕ)) (cut : BitVec 64) (S B : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .let_ "w" (.var .zero) (excIR (.word 0#64) hard (.ite (.ult (.var .zero) (.word cut)) (S _) (B _)))

/-- The accurate paths of `sinh_in`: the exceptions, then `sinh_accurate_small_in` below `1/16`
and `sinh_accurate_in` above. -/
def shInAccIR (I : ℕ) (D : A64Data) : Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  accIR2 (hardZ Mathri.TMD.sinhInHard) wPolyShCR shAccSInCall (shAccBInCall I D)

/-- `sinh` on `|x| < 2^-26`: `endsSF(x, ux)`. -/
def shInTinyIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| < 2^-26: sinh x lies just beyond x, away from 0") <|
  .let_ "c" (.var (.succ (.succ .zero))) (.let_ "e" (.var (.succ (.succ .zero))) endsSIR)

/-- `sinh(±∞) = ±∞`. -/
def shInInfIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ (.succ .zero))) .tnil)

/-- The binary64 `sinh_in` on any kernel program and `lo`. -/
def sinhInFnG (kerIR : Ker64IR) (lo : {Γ : List Ty} → Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64)
    (I : ℕ) (D : A64Data) (name : String) : Fn1DI :=
  hypInFnG name true wTinyIn64 wHiCh64 0x7fefffffffffffff#64 shInTinyIR shInInfIR
    (shInFastIR kerIR lo) (shInAccIR I D)

end Mathri.Sinh
