/-
The binary64 `tanh_in` as a MathriIR program: the shell `Mathri.Sinh.hypInFnG` (odd) with

    |x| < 2^-26          → [x, pred x] toward `0` (`x` alone at `x = ±0`)
    2^-26 ≤ |x| < 1/8    → the polynomial path of `cr` with the last step of `zStepW` (`thPolyInIR`,
                           `nfThPolyInIR` without FMA)
    1/8 ≤ |x| < 19       → the exp path of `cr`, likewise (`thExpInIRG`)
    from 19              → [1 - 2^-53, 1]
    ±∞                   → [±1, ±1]

and the sign of `x` put back, the fast paths falling back on the cold accurate path
`tanh_accurate_in` (on the word of `a` below `1/8`, of `-2a` above), behind the exceptions of
`Mathri.TMD.tanhInHard` (`thInAccIR`).
-/
module

public import Mathri.Sinh.F64.IN.SinhFn
public import Mathri.Sinh.F64.IN.FastThExp
public import Mathri.Sinh.F64.IN.TanhLinAcc
public import Mathri.Sinh.F64.IN.NoFma.TanhPoly
public import Mathri.Sinh.F64.IN.NoFma.TanhDiv
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.NoFma FloatLib.Floats

/-- The word of `1/8`, where the polynomial path ends. -/
abbrev wThPolyIn : BitVec 64 := 0x3fc0000000000000#64

/-- The word of `19`, from which `tanh_in` returns `[1 - 2^-53, 1]`. -/
abbrev wThBigIn : BitVec 64 := 0x4033000000000000#64

/-- The last step of `zStepW` on `[W, l, h, …]`. -/
def zStepWIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [y, W, l, h, …]
  .let_ (.add64 (v# 2) (v# 1))
  -- [d, y, W, l, h, …]
  (.let_ (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
  (.ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.ofBits64 (.isub (.bits64 (v# 1)) (.shr (.xor (.bits64 (v# 0)) (.bits64 (v# 1))) 63)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))

theorem zStepWIR_eval {Γ : List Ty} (W l h : Binary64) (ρ : Env Γ) :
    (zStepWIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons W (.cons l (.cons h ρ))) =
      zStepW W h l := by
  simp only [zStepWIR, zStepWF, zStepW, stepZ, Exp.evalP, Env.get, decide_eq_true_eq, Mathri.Sin.mask_ofNat]
  rfl

/-- The polynomial path of `tanh_in` on `a` on top of the context. -/
def thPolyInIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  -- [h3, z, a, …]
  (.let_ (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
      (.fma64 (v# 0) (.f64 wTC15) (.f64 wTC13)) (.f64 wTC11)) (.f64 wTC9)) (.f64 wTC7))
      (.f64 wTC5)) (.f64 wTC3))
  -- [l, h3, z, a, …]
  (.let_ (.mul64 (v# 2) (.mul64 (v# 1) (v# 0)))
    (.let_ (v# 3) (.let_ (v# 1) (.let_ (.mul64 (v# 0) (.f64 wEM11)) zStepWIR)))))

/-- The polynomial path of `tanh_in` without FMA on `a` on top of the context. -/
def nfThPolyInIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  -- [h3, z, a, …]
  (.let_ nfThH3IR
  -- [l, h3, z, a, …]
  (.let_ (.mul64 (v# 2) (.mul64 (v# 1) (v# 0)))
    (.let_ (v# 3) (.let_ (v# 1) (.let_ (.mul64 (v# 0) (.f64 wEM11)) zStepWIR)))))

/-- The exp path of `tanh_in` on `a` on top of the context, with the quotient step `divIR` on
`[dl, nl, dh, nh, …]`. -/
def thExpInIRG (kerIR : Ker64IR) (divIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64)
    {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .let_ (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack kerIR
  -- [q, sb, fl, th, …]
  (.let_ (scaleIR (.f64 wHalf64) (v# 0))
  -- [P, q, sb, fl, th, …]
  (.let_ (.mul64 (v# 3) (v# 0))
  -- [F, P, …]
  (.let_ (.mul64 (v# 3) (v# 1))
  -- [Ph, F, P, …]
  (.let_ (.add64 (v# 1) (v# 0))
  -- [Pl, Ph, F, P, …]
  (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [nh, Pl, Ph, …]
  (.let_ (.sub64 (.f64 wHalf64) (v# 1))
  -- [dh, nh, Pl, Ph, …]
  (.let_ (.add64 (.f64 wHalf64) (v# 2))
  -- [nl, dh, nh, Pl, Ph, …]
  (.let_ (.sub64 (.sub64 (.sub64 (.f64 wHalf64) (v# 1)) (v# 3)) (v# 2))
  -- [dl, nl, dh, nh, Pl, Ph, …]
  (.let_ (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (.f64 wHalf64))) (v# 3))
    divIR))))))))))

/-- The one-division quotient with FMA and `zStepW (2^-64)`, on `[dl, nl, dh, nh, …]`. -/
def thDiv1InIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [inv, dl, nl, dh, nh, …]
  .let_ (.div64 (.f64 wOne64) (v# 2))
  -- [q0, inv, dl, nl, dh, nh, …]
  (.let_ (.mul64 (v# 4) (v# 0))
  -- [ql, q0, inv, dl, nl, dh, nh, …]
  (.let_ (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 4) (v# 5))
      (.fma64 (.neg64 (v# 0)) (v# 2) (v# 3))) (v# 1))
    (.let_ (.f64 wE64) zStepWIR)))

/-- The FMA-free quotient and `zStepW (2^-63)`, on `[dl, nl, dh, nh, …]`. -/
def nfThDivInIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- [q0, dl, nl, dh, nh, …]
  .let_ (.div64 (v# 3) (v# 2))
  -- [r, q0, dl, nl, dh, nh, …]
  (.let_ nfRemIR
  -- [l, r, q0, dl, nl, dh, nh, …]
  (.let_ (.div64 (.add64 (v# 0) (.sub64 (v# 3) (.mul64 (v# 1) (v# 2)))) (v# 4))
    (.let_ (v# 2) (.let_ (v# 1) (.let_ (.f64 wE63) zStepWIR)))))

/-- The fast path of `tanh_in` on `[a, ax, ux, x]`. -/
def thInFastIR (kerIR : Ker64IR) (poly : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (divIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) :
    Exp [.f64, .u64, .u64, .f64] .f64 :=
  .ite (.ult (.bits64 (v# 0)) (.word wThPolyIn)) poly (thExpInIRG kerIR divIR)

/-- The fast path of `tanh_in`. -/
noncomputable def thInFastK (ker : Ker64) (poly : Binary64 → Binary64)
    (dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)).toNat < wThPolyIn.toNat then poly a
  else thExpInK ker dv a

theorem thPolyInIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (thPolyInIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = thPolyIn a := by
  simp only [thPolyInIR, Exp.evalP, Env.get, zStepWIR_eval]
  rfl

theorem nfThPolyInIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (nfThPolyInIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = nfThPolyIn a := by
  simp only [nfThPolyInIR, nfThH3IR, Exp.evalP, Env.get, zStepWIR_eval]
  rfl

theorem thExpInIR_fma_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (thExpInIRG kerIR thDiv1InIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      thExpInK ker thDiv1In a := by
  unfold Ker64IR.Eval at hk
  simp only [thExpInIRG, thDiv1InIR, thExpInK, thDiv1In, thExpNDK, scaleIR, Exp.evalP, hk,
    Env.pushT, List.reverseAux, Env.get, zStepWIR_eval]
  rfl

theorem thExpInIR_nf_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (thExpInIRG kerIR nfThDivInIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      thExpInK ker nfThDivIn a := by
  unfold Ker64IR.Eval at hk
  simp only [thExpInIRG, nfThDivInIR, nfRemIR, hiIR, thExpInK, nfThDivIn, nfRem, thExpNDK, scaleIR,
    Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get, zStepWIR_eval]
  rfl

theorem thInFastIR_fma {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) :
    HypFastIR (thInFastIR kerIR thPolyInIR thDiv1InIR) (thInFastK ker thPolyIn thDiv1In) := by
  intro a ρ
  simp only [thInFastIR, thInFastK, Exp.evalP, Env.get, decide_eq_true_eq, thPolyInIR_eval,
    thExpInIR_fma_eval hk]

theorem thInFastIR_nf {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker) :
    HypFastIR (thInFastIR kerIR nfThPolyInIR nfThDivInIR) (thInFastK ker nfThPolyIn nfThDivIn) := by
  intro a ρ
  simp only [thInFastIR, thInFastK, Exp.evalP, Env.get, decide_eq_true_eq, nfThPolyInIR_eval,
    thExpInIR_nf_eval hk]

/-- The accurate path of `tanh_in`: the exceptions, then `tanh_accurate_in` on the word of `a`
below `1/8` and on that of `-2a` above. -/
def thInAccIR (I : ℕ) (E : A64Data) (D : Mathri.Atan.ArcAccData) :
    Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  accIR2 (hardZ Mathri.TMD.tanhInHard) wThPolyIn (thAccInCall I E D)
    (fun Γ => .let_ (.bits64 (.neg64 (.add64 (.ofBits64 (v# 0)) (.ofBits64 (v# 0)))))
      (thAccInCall I E D (.u64 :: Γ)))

/-- `tanh` on `|x| < 2^-26`: `endsSF(x, bits(-x))`. -/
def thInTinyIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ (v# 2) (.let_ (.bits64 (.neg64 (v# 0))) endsSIR)

/-- `tanh(±∞) = ±1`. -/
def thInInfIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 1) (.word 0x8000000000000000#64))
    (.tcons (.ofBits64 (.word 0x3ff0000000000000#64)) (.tcons (.ofBits64 (.word 0x3ff0000000000000#64)) .tnil))
    (.tcons (.ofBits64 (.word 0xbff0000000000000#64)) (.tcons (.ofBits64 (.word 0xbff0000000000000#64)) .tnil))

/-- The binary64 `tanh_in` on any kernel program, polynomial path and quotient step. -/
def tanhInFnG (kerIR : Ker64IR) (poly : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (divIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64) (I : ℕ)
    (E : A64Data) (D : Mathri.Atan.ArcAccData) (name : String) : Fn1DI :=
  hypInFnG name true wTinyIn64 wThBigIn 0x3fefffffffffffff#64 thInTinyIR thInInfIR
    (thInFastIR kerIR poly divIR) (thInAccIR I E D)

end Mathri.Sinh
