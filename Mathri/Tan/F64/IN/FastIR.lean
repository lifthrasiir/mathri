/-
The kernel of the fast path of the binary64 `tan_in` (`tanKerZIn`) as a MathriIR program: the pair
kernel and quotient of `mathri_tan_cr` (`tanKerZIR` up to its test), then the test and the step
toward zero (`Mathri.Sin.zStep`) as the hot C function `tan_in_step`.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.IN.Fast
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats

/-- The test and the step toward zero, on `[l, h, …]`, for the word `wE` of `e`. -/
def zStepIR (wE : ℕ) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, l, h]
  .note (.rem "y = RN(h + l), d = RN((h - y) + l): y + d is the value h + l of the kernel.") <|
  .let_ "y" (.add64 (v# 1) (v# 0))
  -- d: [d, y, l, h]
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- [bits d, d, y, l, h]
  (.let_ "wd" (.bits64 (v# 0))
  -- [bits y, bits d, d, y, l, h]
  (.let_ "wy" (.bits64 (v# 2))
    (.note (.rem "If |d| > |RN(y*e)| the truncation toward zero is certain: y, moved one ulp") <|
     .note (.rem "toward zero") <|
     .note (.rem "when d has the sign opposite to y. Else the test fails and the result is NaN.") <|
    .ite (.ult (.and (.bits64 (.mul64 (v# 5) (.f64 wE))) (.word 0x7fffffffffffffff#64))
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

/-- The kernel of `tan_in`, in the context `[rl, rh, i, …]`: shared `(sin, cos)` pair and
one-division quotient (`tanPairIR`), then the test and step toward zero (`wE80`). -/
def tanKerZInIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "tan from the sine and cosine pair, then the test and step toward zero.") <|
  .unpack (names := ["h", "l"]) (tanPairIR ws)
    (.call (ps := [.f64, .f64]) (params := ["h", "l"]) "tan_in_step" .hot (zStepIR wE80)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

set_option maxRecDepth 100000 in
theorem tanKerZInIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) :
    D1KerIR (tanKerZInIR ws) (tanKerZIn (c64FKP ws)) := by
  intro Γ i rh rl ρ
  simp only [tanKerZInIR, Exp.evalP, tanPairIR_eval hw, Env.pushT, List.reverseAux]
  refine (zStepIR_eval wE80 _).trans ?_
  simp only [Env.get, tanKerZIn]

/-- The kernel with the tight test (`wE3`), in the context `[rl, rh, i, …]`. -/
def tanKerZTIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "tan from the sine and cosine pair, then the truncation with a tighter bound.") <|
  .unpack (names := ["h", "l"]) (tanPairIR ws)
    (.call (ps := [.f64, .f64]) (params := ["h", "l"]) "tan_in_tight_step" .hot (zStepIR wE3)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

set_option maxRecDepth 100000 in
theorem tanKerZTIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) :
    D1KerIR (tanKerZTIR ws) (tanKerZT (c64FKP ws)) := by
  intro Γ i rh rl ρ
  simp only [tanKerZTIR, Exp.evalP, tanPairIR_eval hw, Env.pushT, List.reverseAux]
  refine (zStepIR_eval wE3 _).trans ?_
  simp only [Env.get, tanKerZT]

end Mathri.Tan
