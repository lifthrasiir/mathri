/-
The function of `tgamma_p0` and `tgamma_p3` out of the domain of their kernels: `RN(1/x)` for
`2^-1024 < |x| < 2^-56`, within an ulp (`Mathri.Tgamma.tgDiv_spec`), else a slower program, cold. It
is not cold itself, so that SPMD code runs it on its lanes together.
-/
module

public import Mathri.Tgamma.F64.QuickIR
import Mathri.Tgamma.F64.Tiny
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma FloatLib.Floats

/-- `2^-1024 < |x| < 2^-56`, on words. -/
def tgFarC (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) -
    0x0004000000000001#64).toNat < (0x3c6bffffffffffff#64).toNat

instance (x : Binary64) : Decidable (tgFarC x) := by unfold tgFarC; infer_instance

/-- The program. -/
def tgFarFn (g : Fn1D) (cold : String) : Fn1D :=
  ⟨"tgamma_far", .ite (.expect (.ult (.isub (.bits64 (absD (v# 0))) (.word 0x0004000000000001#64))
      (.word 0x3c6bffffffffffff#64)) true)
    (.div64 (.f64 0x3ff0000000000000) (v# 0)) (g.cold cold (v# 0))⟩

theorem tgFar_run (g : Fn1D) (cold : String) (x : Binary64) : (tgFarFn g cold).run x =
    if tgFarC x then fw 0x3ff0000000000000 / x else g.run x := by
  change (tgFarFn g cold).body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _
  unfold tgFarFn tgFarC
  simp only [ev_ite, ev_expect, ev_ult, ev_isub, ev_bits, absD_eval, ev_word, ev_div, ev_f64, ev_var,
    get0, Fn1D.cold_eval, decide_eq_true_eq]

/-- The word of an input of the quotient. -/
theorem tgFarC_word {x : Binary64} (h : tgFarC x) :
    0x0004000000000001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000 := by
  unfold tgFarC at h
  have a := toNatBits_abs64 x
  have lt := toNatBits_lt64 x
  rw [BitVec.toNat_sub, a] at h
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- **Within an ulp**, for a `g` that is. -/
theorem tgFar_spec {g : Fn1D} (hg : TgammaSpec64 g.run 0) (cold : String) :
    TgammaSpec64 (tgFarFn g cold).run 0 := by
  have key : ∀ x, tgFarC x → Fin64 x ∧ Reg (val x) := fun x h => by
    obtain ⟨h1, h2⟩ := tgFarC_word h
    have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have lt : |val x| < 1 := (abs_lt_of_word fx (T := 1023) (by norm_num) (by omega)).trans_le
      (by norm_num)
    refine ⟨fx, fun n hn => ?_⟩
    rw [hn, abs_neg, Nat.abs_cast] at lt
    have n0 : n = 0 := by
      have : n < 1 := by exact_mod_cast lt
      omega
    exact (val_word_sign x fx).2.2.1 (by omega) (by rw [hn, n0]; simp)
  refine ⟨fun x fx reg => ?_, tg_ends_of hg.2 fun x hx => ?_⟩
  · rw [tgFar_run]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := tgFarC_word h
      exact tgDiv_spec fx h1 h2
    · exact hg.1 x fx reg
  · rw [tgFar_run, ite_eq_right]
    exact fun c => hx (key x c)

end Mathri.Tgamma
