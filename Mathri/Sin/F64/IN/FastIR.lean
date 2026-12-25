/-
The kernel of the fast path of the binary64 `sin_in` (`c64FKerZ`) as a MathriIR program: the kernel
of `mathri_sin_cr` before its test (`c64FKPIR`), then the test on magnitude words and the step
toward zero.
-/
module

public import Mathri.Sin.F64.IN.Fast
public import Mathri.Sin.F64.CR.FastKernelIR

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel of `sin_in`. In the context `[rl, rh, i, …]`. -/
def c64FKerZIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "Fast kernel of sin_in: the sine of the reduced argument as h + l.") <|
  .unpack (names := ["h", "l"]) (c64FKPIR ws)
  (.note (.rem "\ny = h + l rounded, d the part that the rounding lost.") <|
    .let_ "y" (.add64 (v# 1) (v# 0))
  (.let_ "d" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  (.let_ "ud" (.bits64 (v# 0))
  (.let_ "uy" (.bits64 (v# 2))
    (.note (.rem "If |d| is above the error bound |h*2^-62|, the sign of d tells on which side of \
        y the sine lies: step y one word toward zero if it is on the zero side. Else NaN: the \
        accurate path decides.") <|
     .ite (.ult (.and (.bits64 (.mul64 (v# 5) (.f64 wZ62))) (.word 0x7fffffffffffffff#64))
        (.and (v# 1) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.isub (v# 0) (.shr (.xor (v# 1) (v# 0)) 63)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem mask_ofNat (a : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits a % 2 ^ 63 := by
  rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]

theorem c64FKerZIR_eval (ws : List (BitVec 64)) : D1KerIR (c64FKerZIR ws) (c64FKerZ ws) := by
  intro Γ i rh rl ρ
  simp only [c64FKerZIR, Exp.evalP, Env.pushT, c64FKPIR_eval]
  simp only [Env.get, mask_ofNat, decide_eq_true_eq, c64FKerZ, zStep, stepZ]
  rfl

end Mathri.Sin
