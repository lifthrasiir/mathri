/-
`mathri_sinmx_p0` with FMA outside round-to-nearest (`Mathri.TryMode`), in the caller's mode: the kernel `anyK`
for `2^-300 ≤ |x| < 2`, `-x` from `2^53`, a zero below `2^-360`, and NaN on the other inputs, which the program
itself takes in round-to-nearest.
-/
module

public import Mathri.Special.Sinmx.F64.AnyMode.Spec
public import Mathri.Special.Sinmx.F64.P0.Gen
public import Mathri.Special.Sinmx.Promise
public import Mathri.Promise.Try
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Sinmx.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The model: NaN where it does not decide. -/
noncomputable def anyT (m : Mode) (x : Binary64) : Binary64 :=
  if In (absW x) 0x2d30000000000000#64 0x12d0000000000000#64 then anyK m x
  else if (absW x).toNat < (0x2970000000000000#64).toNat then
    ExecFloat.Binary.mul x (d64 0x8000000000000000) m
  else if (absW x).toNat < (0x4340000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else -x

/-- The program. -/
def anyFn : Fn1D := ⟨"mathri_sinmx_p0_any",
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x2d30000000000000#64)) (.word 0x12d0000000000000#64)) true)
    (.call (ps := [.f64]) "sinmx_any_kernel" .hot anyKIR (.tcons (v# 1) .tnil) (params := ["x"]))
  (.ite (.ult (v# 0) (.word 0x2970000000000000#64))
    (.note (.rem "|x| < 2^-360: the result underflows to 0.") (.mul64 (v# 1) (.f64 0x8000000000000000)))
  (.ite (.ult (v# 0) (.word 0x4340000000000000#64))
    (.note (.rem "Not decided here.") (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.note (.rem "|x| >= 2^53, infinities, NaN: -x.") (.neg64 (v# 1))))))⟩

theorem anyFn_runM (m : Mode) (x : Binary64) : anyFn.runM m x = anyT m x := by
  have h := anyKIR_evalM m x
  unfold anyFn anyT Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl h (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl))

private theorem w300 : wordAbs 0x2d30000000000000 = 2 ^ (-300 : ℤ) := by unfold wordAbs; norm_num
private theorem w1 : wordAbs 0x4000000000000000 = 2 ^ (1 : ℤ) := by unfold wordAbs; norm_num
private theorem w53 : wordAbs 0x4340000000000000 = 2 ^ (53 : ℤ) := by unfold wordAbs; norm_num
private theorem w360 : wordAbs 0x2970000000000000 = 2 ^ (-360 : ℤ) := by unfold wordAbs; norm_num

/-- Where it decides, within an ulp. -/
theorem anyT_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (hn : ExecFloat.Binary.isNaN (anyT m x) = false) :
    Fin64 (anyT m x) ∧ |val (anyT m x) - sinmxR (val x)| ≤ ulp (sinmxR (val x)) := by
  have c1 := cmp fx (by norm_num) w300
  have c2 := cmp fx (by norm_num) w1
  have c3 := cmp fx (by norm_num) w53
  have c4 := cmp fx (by norm_num) w360
  unfold anyT at hn ⊢
  split_ifs at hn ⊢ with h1 h2 h3
  · have h := (in_iff x (by decide)).1 h1
    rw [show (0x2d30000000000000#64).toNat = 0x2d30000000000000 from rfl,
      show (0x12d0000000000000#64).toNat = 0x12d0000000000000 from rfl] at h
    refine anyK_spec hm fx ?_ ((c2.1 (by omega)).le.trans (by norm_num))
    have := c1.2 h.1
    rwa [show (2 : ℝ) ^ (-300 : ℤ) = 1 / 2 ^ 300 by norm_num] at this
  · rw [sp64_absW] at h2
    obtain ⟨f0, v0⟩ := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)
    rw [Rat.cast_zero] at v0
    obtain ⟨f, v⟩ := mulM_exact m fx f0 (by rw [v0, mul_zero, abs_zero]; positivity)
      (by rw [v0, mul_zero]; exact onGrid_zero)
    refine ⟨f, ?_⟩
    rw [v, v0, mul_zero, zero_sub, abs_neg]
    exact small_ulp (c4.1 h2)
  · exact absurd hn (by decide +kernel)
  · rw [sp64_absW] at h3
    exact big_spec fx (c3.2 (by exact Nat.le_of_not_lt h3))

/-- What `mathri_sinmx_p0` does in the mode `m` (`Mathri.Kind.runTry`). -/
noncomputable def tried (m : Mode) (x : Binary64) : Binary64 :=
  if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anyFn.runM m x) = false then anyFn.runM m x
  else P0.Gen.p0.fn.run x

/-- **`mathri_sinmx_p0` trying `anyFn` keeps its promise in every mode.** -/
theorem p0_ok (m : Mode) (hm : m.InC) :
    Spec64 (tried m) 0 := by
  obtain ⟨h1, z1, z2, i1, i2, n⟩ := P0.Gen.p0.sound
  have key : ∀ x, tried m x = P0.Gen.p0.fn.run x ∨
      ((m = .down ∨ m = .up ∨ m = .towardZero) ∧ ExecFloat.Binary.isNaN (anyT m x) = false ∧
        tried m x = anyT m x) := by
    intro x
    unfold tried
    split_ifs with h
    · refine .inr ⟨hm.resolve_left h.1, ?_, anyFn_runM m x⟩
      rw [← anyFn_runM]; exact h.2
    · exact .inl rfl
  have ends : ∀ x y : Binary64, P0.Gen.p0.fn.run x = y → (∀ m, anyT m x = y) →
      tried m x = y := by
    intro x y e h
    rcases key x with c | ⟨-, -, c⟩
    · rw [c, e]
    · rw [c, h m]
  have off : ∀ x m, ¬ In (absW x) 0x2d30000000000000#64 0x12d0000000000000#64 → anyT m x =
      if (absW x).toNat < (0x2970000000000000#64).toNat then
        ExecFloat.Binary.mul x (d64 0x8000000000000000) m
      else if (absW x).toNat < (0x4340000000000000#64).toNat then
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat else -x := fun x m h => by
    unfold anyT; rw [ite_eq_right h]
  refine ⟨fun x hx => ?_, ends _ _ z1 fun m => ?_, ends _ _ z2 fun m => ?_, ends _ _ i1 fun m => ?_,
    ends _ _ i2 fun m => ?_, fun x hx => ?_⟩
  · rcases key x with c | ⟨hd, hn, c⟩
    · rw [c]; exact h1 x hx
    · rw [c, zpow_zero, one_mul]; exact anyT_spec hd hx hn
  · rw [off _ m (by decide +kernel)]; cases m <;> decide +kernel
  · rw [off _ m (by decide +kernel)]; cases m <;> decide +kernel
  · rw [off _ m (by decide +kernel)]; cases m <;> decide +kernel
  · rw [off _ m (by decide +kernel)]; cases m <;> decide +kernel
  · rcases key x with c | ⟨-, hn, c⟩
    · rw [c]; exact n x hx
    · have h := sp64_nan_word hx
      rw [off x m (by
        rw [in_iff x (by decide), show (0x2d30000000000000#64).toNat = 0x2d30000000000000 from rfl,
          show (0x12d0000000000000#64).toNat = 0x12d0000000000000 from rfl]; omega),
        ite_eq_right (by rw [sp64_absW, show (0x2970000000000000#64).toNat = 0x2970000000000000 from rfl]; omega),
        ite_eq_right (by rw [sp64_absW, show (0x4340000000000000#64).toNat = 0x4340000000000000 from rfl]; omega),
        isNaN_neg, hx] at hn
      exact absurd hn (by decide)

/-- The entry for `Mathri.Registry.tryModes`. -/
def p0 : TryMode where
  F := Sinmx.sinmx
  onRun g _ := fun | .cr => False | .p n => Spec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := Sinmx.ofSinmx P0.Gen.p0
  alt := anyFn
  anyMode := p0_ok
  theorem_ := "Mathri.Special.Sinmx.F64.AnyMode.p0_ok"

end Mathri.Special.Sinmx.F64.AnyMode
