/-
What the binary64 `cospi_in` with FMA runs in round-to-nearest outside `2^-60 ≤ |x| < 2^43`, as `Mathri.Pi.F64.RowFar`
for one double: tiny arguments and the even integers from `2^53` on without a branch between the two, the
unpredictable one of arguments of every magnitude. The rest (`2^43 ≤ |x| < 2^53`, infinities, NaN) is a cold call.
-/
module

public import Mathri.Pi.F64.AnyMode.NoFma.Fn
public import Mathri.Pi.F64.IN.Promise
public import Mathri.Pi.F64.RowShell
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
public import Mathri.Pi.F64.IN.Fn
import Mathri.Pi.F64.AnyMode.NoFma.Tiny
import Mathri.Pi.F64.AnyMode.NoFma.Spec
import Mathri.Pi.F64.AnyMode.Spec
import Mathri.Pi.F64.IN.Spec
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `[1⁻, 1]` below `2^-60`, `[1, 1]` at 0 and at the even integers. -/
def cosInEndsIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Just below 1 for a tiny x, exactly 1 at 0 and from 2^53 on, where x is an even integer.") <|
  .let_ "c" (.f64 0x3ff0000000000000) <|
  .let_ "e" (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wAnPiTiny))
    (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x8000000000000000#64)) (.word 0#64)) endsSIR

/-- `cosInEndsIR`. -/
def cosInEnds (x : Binary64) : Binary64 × Binary64 :=
  if alt64Cond wAnPiTiny x then inTiny .cos x else endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 0#64

/-- `cospi_in` off the main range, from `slow`. -/
def rowFarInFn (slow : Fn1DI) (sname name : String) : Fn1DI := ⟨name,
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wAnPiTiny))
      (.word (wPiNfAll - wAnPiTiny))) false) (rowSlowI slow sname (v# 0))
    (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wAnInf)) true) cosInEndsIR
      (rowSlowI slow sname (v# 0)))⟩

private theorem cosInEndsIR_eval (x : Binary64) :
    cosInEndsIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((cosInEnds x).1, (cosInEnds x).2, ()) := by
  simp only [cosInEndsIR, Exp.evalP, Env.get, endsSIR_eval, decide_eq_true_eq]
  unfold cosInEnds alt64Cond inTiny
  split_ifs <;> rfl

private theorem rowFarInFn_run (slow : Fn1DI) (sname name : String) (x : Binary64) :
    (rowFarInFn slow sname name).run x =
      if ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x then slow.run x
      else if alt64Cond wAnInf x then cosInEnds x else slow.run x := by
  have window (u : BitVec 64) : (u - wAnPiTiny).toNat < (wPiNfAll - wAnPiTiny).toNat ↔
      ¬u.toNat < wAnPiTiny.toNat ∧ u.toNat < wPiNfAll.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, show wAnPiTiny.toNat = 0x3c30000000000000 from rfl,
      show wPiNfAll.toNat = 0x4340000000000000 from rfl]
    have := u.isLt
    omega
  unfold Fn1DI.run Exp.eval rowFarInFn rowSlowI
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq, window, cosInEndsIR_eval]
  unfold alt64Cond
  split_ifs <;> rfl

/-- **`cospi_in` off the main range.** -/
theorem cosFarIn_spec {slow : Fn1DI} (hs : CosPiSpec64In slow.run) (sname name : String) :
    CosPiSpec64In (rowFarInFn slow sname name).run := by
  obtain ⟨h1, h2, h3⟩ := hs
  have key : ∀ x, (rowFarInFn slow sname name).run x = slow.run x ∨
      (Fin64 x ∧ (rowFarInFn slow sname name).run x = cosInEnds x ∧
        ((alt64Cond wAnPiTiny x ∧ |val x| < 1 / 2 ^ 60) ∨ (¬alt64Cond wAnPiTiny x ∧ ∃ j : ℤ, val x = 2 * j))) := by
    intro x
    rw [rowFarInFn_run]
    by_cases h : ¬alt64Cond wAnPiTiny x ∧ alt64Cond wPiNfAll x
    · left; exact ite_eq_left h
    rw [ite_eq_right h]
    by_cases hi : alt64Cond wAnInf x
    · right
      have hx := anInf_cond hi
      refine ⟨hx, ite_eq_left hi, ?_⟩
      by_cases ht : alt64Cond wAnPiTiny x
      · exact .inl ⟨ht, (piTiny_cond hx).1 ht⟩
      · exact .inr ⟨ht, pnf_even hx fun h' => h ⟨ht, h'⟩⟩
    · left; exact ite_eq_right hi
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, h, ⟨ht, hs⟩ | ⟨ht, j, hj⟩⟩
    · rw [h]; exact h1 x hx hn
    · rw [h]; unfold cosInEnds; rw [ite_eq_left ht]; exact inTiny_cos hx hs
    · rw [h]; unfold cosInEnds; rw [ite_eq_right ht]
      have e : endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) 0#64 =
          (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
        decide +kernel
      have v := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      push_cast at v
      rw [e, hj, show Real.pi * (2 * (j : ℝ)) = 0 + j * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_zero, ← v.2]
      exact enclX_self v.1
  · rcases key x with h | ⟨-, -, ⟨-, hs⟩ | ⟨-, j, hj⟩⟩
    · rw [h]; exact h2 x hx n hn
    · exfalso
      have h1 : |((2 * n + 1 : ℤ) : ℝ)| < 1 := by
        have e : ((2 * n + 1 : ℤ) : ℝ) = 2 * val x := by rw [hn]; push_cast; ring
        rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hs]
      have : |2 * n + 1| < 1 := by exact_mod_cast h1
      have := Int.abs_lt_one_iff.1 this
      omega
    · exact absurd hn (pnf_not_half hj n)
  · rcases key x with h | ⟨f, -⟩
    · rw [h]; exact h3 x hx
    · exact absurd f hx

end Mathri.Pi
