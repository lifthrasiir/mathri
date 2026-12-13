/-
The kernel of the fast path of the binary64 `tan_in` (`tanKerZIn`) as a MathriIR program: the pair
kernel and quotient of `mathri_tan_cr` (`tanKerZIR` up to its test), then the test and the step
toward zero (`Mathri.Sin.zStep`) as the hot C function `tan_in_step`.
-/
module

public import Mathri.Tan.F64.IN.Fast
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats

/-- The test and the step toward zero, on `[l, h, …]`, for the word `wE` of `e`. -/
def zStepIR (wE : ℕ) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, l, h]
  .let_ (.add64 (v# 1) (v# 0))
  -- d: [d, y, l, h]
  (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- [bits d, d, y, l, h]
  (.let_ (.bits64 (v# 0))
  -- [bits y, bits d, d, y, l, h]
  (.let_ (.bits64 (v# 2))
    (.ite (.ult (.and (.bits64 (.mul64 (v# 5) (.f64 wE))) (.word 0x7fffffffffffffff#64))
        (.and (v# 1) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.isub (v# 0) (.shr (.xor (v# 1) (v# 0)) 63)))
      (.ofBits64 (.word 0x7ff8000000000000#64))))))

theorem zStepIR_eval (wE : ℕ) (e : Env [.f64, .f64]) :
    (zStepIR wE).evalP (fun w => ExecFloat.Binary.ofNatBits w) e =
      zStep (ExecFloat.Binary.ofNatBits wE) (e.get (.succ .zero)) (e.get .zero) := by
  cases e with
  | cons a e => cases e with
    | cons b e =>
      cases e
      simp only [zStepIR, Exp.evalP, Env.get, mask_ofNat, decide_eq_true_eq, zStep, stepZ]

/-- The kernel of `tan_in`, in the context `[rl, rh, i, …]`: `tanKerZIR` with the test and the step
toward zero in place of Ziv's test. -/
def tanKerZInIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [sl, sh, rl, rh, i]
  .unpack (.call (ps := [.u32, .f64, .f64]) "sin_cr_pair" .hot (c64FKPIR ws (Γ := []))
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
  -- [cl, ch, sl, sh, rl, rh, i]
  (.unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
    (.call (ps := [.u32, .f64, .f64]) "sin_cr_pair" .hot (c64FKPIR ws (Γ := []))
      (.tcons (.iadd (v# 4) (.word 64#32))
        (.tcons (v# 3) (.tcons (v# 2) .tnil))))
  -- q: [q, cl, ch, sl, sh, …]
  (.let_ (.div64 (v# 3) (v# 1))
  -- t: [t, q, cl, ch, sl, sh, …]
  (.let_ (.fma64 (.neg64 (v# 0)) (v# 2) (v# 4))
  -- t2: [t2, t, q, cl, ch, sl, sh, …]
  (.let_ (.fma64 (.neg64 (v# 1)) (v# 2)
      (.add64 (v# 0) (v# 4)))
    (.call (ps := [.f64, .f64]) "tan_in_step" .hot (zStepIR wE60)
      (.tcons (v# 2)
        (.tcons (.div64 (v# 0) (.add64 (v# 4)
          (v# 3))) .tnil)))))))

set_option maxRecDepth 10000 in
theorem tanKerZInIR_eval (ws : List (BitVec 64)) : D1KerIR (tanKerZInIR ws) (tanKerZIn (c64FKP ws)) := by
  intro Γ i rh rl ρ
  simp only [tanKerZInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, c64FKPIR_eval]
  refine (zStepIR_eval _ _).trans ?_
  unfold tanKerZIn
  refine congrArg₂ (zStep _) ?_ ?_
  · simp only [Env.get, tanPair, tanQ]
  · simp only [Env.get, tanPair, tanQ]

end Mathri.Tan
