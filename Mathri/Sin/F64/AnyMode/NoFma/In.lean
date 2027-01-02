/-
The binary64 `sin_in` of every rounding mode without FMA, on a double-double `h + l` close to `sin x` in the
mode (`sinInM_spec`): the shell `Mathri.F64.inShellIR` on `2^-26 ≤ |x| < 2^1024` with a second stage and
the accurate path of `sin_in`, which is in integer arithmetic.
-/
module

public import Mathri.F64.InShellMid
public import Mathri.Sin.F64.IN.Fn
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The tiny and the special inputs. -/
def sinRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
    (.note (.rem "|x| < 2^-26: sin x is between x and the next double toward zero (zeros: both ends are x).")
      (.let_ "x" (v# 2) (.let_ "e" (.bits64 (.neg64 (v# 3))) endsSIR)))
    nanEndsIR

/-- `sin_in` on a program `hl` of `h + l`, `wE` the word of the width of its test, and behind it `hl2` and `wE2`, in the
function `cname`. -/
def sinInFnM (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (wE : Nat) (cname : String)
    (hl2 : Exp [.f64] (.tup [.f64, .f64])) (wE2 : Nat) (name : String) : Fn1DI :=
  ⟨name, inShellIR "sin_in: the two neighboring doubles around sin x, the lower one first. The float \
      operations may round in any mode." (midIR (BitVec.ofNat 64 (997 * 2 ^ 52)) (BitVec.ofNat 64 ((2047 - 997) * 2 ^ 52)))
    hl wE (midEndsIR cname hl2 wE2 (.let_ "ux" (.bits64 (v# 6)) (accInCall _))) sinRestIR⟩

private theorem accInCall_noRnd (Γ : List Ty) : (accInCall Γ).noRnd = true := by
  have h : (accZIR [.u64, .u64, .u64]).noRnd = true :=
    compile_noRnd (fun _ e => .ofBits64 e) (fun _ _ h => h) _ _ _
  simp only [accInCall, accInIRG, Exp.noRnd, Bool.true_and, Bool.and_true]
  exact excIR_noRnd rfl (by simp only [Exp.noRnd, h, Bool.and_self]) _

/-- **`sin_in` in the mode `m`** (axiom `Mathri.TMD.sin_in_tmd`). -/
theorem sinInM_spec (m : Mode) {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} {wE : Nat}
    {hl2 : Exp [.f64] (.tup [.f64, .f64])} {wE2 : Nat} {HL HL2 : Binary64 → Binary64 × Binary64} {e B e2 B2 : ℝ}
    (hhl : ∀ x, hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = ((HL x).1, (HL x).2, ()))
    (hhl2 : ∀ x, hl2.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((HL2 x).1, (HL2 x).2, ()))
    (near : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wE) (HL x).1 (HL x).2 (Real.sin (val x)) e B)
    (near2 : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
      NearDD (ExecFloat.Binary.ofNatBits wE2) (HL2 x).1 (HL2 x).2 (Real.sin (val x)) e2 B2)
    (cname name : String) : SinSpec64In ((sinInFnM hl wE cname hl2 wE2 name).runM m) := by
  have e26 : (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 := by norm_num
  have run : ∀ x, (sinInFnM hl wE cname hl2 wE2 name).runM m x = _ := fun x =>
    inShellIR_cases_mid m rfl (by simp only [Exp.noRnd, accInCall_noRnd, Bool.true_and]) rfl name x (hhl x) (hhl2 x)
      (y := (accInCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))
      fun d ub lb w l h => rfl
  have rest : ∀ x, sinRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 then
        ((endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).1,
          (endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x)))).2, ())
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat, ()) := by
    intro x
    simp only [sinRestIR, nanEndsIR, env3, Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval]
    rw [F64.word64_abs_toNat]
    rfl
  -- the tiny inputs
  have low : ∀ x, ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 → (sinInFnM hl wE cname hl2 wE2 name).runM m x =
      endsSF x (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-x))) := by
    intro x ht
    rw [run, ite_eq_right (by rw [midIR_eval 997 (by norm_num)]; omega), rest,
      ite_eq_left (by omega)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have hw := toNatBits_lt64 x
    have hfw := (fin_iff_word64 x).1 hx
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52
    · rw [low x ht]; exact (sin_tiny_ends hx ht).2
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [e26] at hlo
    rw [run, ite_eq_left ((midIR_eval 997 (by norm_num) x).2 (by omega))]
    exact endsDD_enclX m (near hx hlo) (endsDD_enclX m (near2 hx hlo)
      (enclX_trunc (accInCall_eval _ _ (word_cons_zero _ _) hx hlo)))
  · have hf : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hx ((fin_iff_word64 x).2 h)
    have hw := toNatBits_lt64 x
    rw [run, ite_eq_right (by rw [midIR_eval 997 (by norm_num)]; omega), rest, ite_eq_right (by omega)]
    exact ⟨by decide, by decide⟩
  · have ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 997 * 2 ^ 52 := by
      by_contra hc
      have hw := toNatBits_lt64 x
      have hfw := (fin_iff_word64 x).1 hx
      have := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
      rw [h0, abs_zero, e26] at this
      norm_num at this
    rw [low x ht]; exact (sin_tiny_ends hx ht).1 h0

end Mathri.Sin
