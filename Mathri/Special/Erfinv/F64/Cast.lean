/-
Binary32 functions as a binary64 one between `ext` and `rnd`: what `ext` and `rnd` do with NaN and
the infinities, and that the promise of the binary64 function gives that of the binary32 one
(`Mathri.Special.Erfinv.close32` for the finite results).
-/
module

public import Mathri.F64.Cvt
public import Mathri.F32.Special
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN
import Mathri.F32.Sign
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem ext_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (extF x) = true := by
  have h' : Model.isNaN (ExecFloat.Binary.toModel x) = true := h
  have hc : Model.isNaN (Model.cast FloatFormat.binary32 FloatFormat.binary64
      (ExecFloat.Binary.toModel x)) = true :=
    Model.isNaN_cast_of_isNaN (by decide) h' .nearest
  exact (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans hc

theorem rnd_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (rndF x) = true := by
  have h' : Model.isNaN (ExecFloat.Binary.toModel x) = true := h
  have hc : Model.isNaN (Model.cast FloatFormat.binary64 FloatFormat.binary32
      (ExecFloat.Binary.toModel x)) = true :=
    Model.isNaN_cast_of_isNaN (by decide) h' .nearest
  exact (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans hc

theorem ext_inf : extF F32.inf32 = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by
  apply Configured.Family.toModel_injective; decide +kernel

theorem ext_ninf : extF F32.ninf32 = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  apply Configured.Family.toModel_injective; decide +kernel

theorem rnd_inf64 : rndF (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) = F32.inf32 := by
  apply Configured.Family.toModel_injective; decide +kernel

theorem rnd_ninf64 : rndF (ExecFloat.Binary.ofNatBits 0xfff0000000000000) = F32.ninf32 := by
  apply Configured.Family.toModel_injective; decide +kernel

theorem rnd_zero64 : rndF (ExecFloat.Binary.ofNatBits 0) = F32.zero32 := by
  apply Configured.Family.toModel_injective; decide +kernel

/-- A zero comes back with its sign. -/
theorem rnd_ext_zero {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) : rndF (extF x) = x := by
  have h1 : rndF (extF (ExecFloat.Binary.ofNatBits 0)) = ExecFloat.Binary.ofNatBits 0 := by
    apply Configured.Family.toModel_injective; decide +kernel
  have h2 : rndF (extF (ExecFloat.Binary.ofNatBits (2 ^ 31))) = ExecFloat.Binary.ofNatBits (2 ^ 31) := by
    apply Configured.Family.toModel_injective; decide +kernel
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra h; exact (F32.val_word_sign x hx).2.2.1 h h0
  have hlt : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31) with h | h
  · have e : x = ExecFloat.Binary.ofNatBits 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    rw [e]; exact h1
  · have e : x = ExecFloat.Binary.ofNatBits (2 ^ 31) := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]
    rw [e]; exact h2

end Mathri.Special.Erfinv
