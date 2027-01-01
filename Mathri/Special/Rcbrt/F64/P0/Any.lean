/-
`mathri_rcbrt_p0_any` (`anyFn`): `rcbrt` within one ulp in every directed rounding mode, run in the
caller's mode, with FMA or without, on every input: what `mathri_rcbrt_p0` runs outside round-to-nearest
(`Mathri.AltMode64`). The sextic's correction makes `h + h·P`, a double-double ended by `fixDD`
(`Mathri.Special.Rcbrt.rV6M`); subnormals are scaled as in round-to-nearest (`slow6Fn`, called cold).
-/
module

public import Mathri.Special.Rcbrt.AnyKer
public import Mathri.Special.Rcbrt.Promise
public import Mathri.Special.Rcbrt.F64.P0.Gen
public import Mathri.Promise.Alt64
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.Special.Rcbrt.AnyErr
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.Word
import Mathri.Rsqrt.F64.P43.Core

@[expose] public section

namespace Mathri.Special.Rcbrt.F64.P0.Any

open Mathri Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt (nzero64)
open Mathri.Cbrt.F64 (dNormal)

set_option exponentiation.threshold 2000

/-- The model. -/
noncomputable def rFM (m : Mode) (b : Bool) (x : Binary64) : Binary64 :=
  if dNormal (bits64 x) then rV6M m b (bits64 x)
  else if Sub (bits64 x) then mul64M m (rV6M m b (bits64 (mul64M m x (d64 w54)))) (d64 w18)
  else ExecFloat.Binary.div (d64 wOne64) x m

/-- The program on the other `x`. -/
def slow6Fn (b : Bool) : Fn1D := ⟨"rcbrt_any_slow",
  -- a0: [a0, x]
  .let_ "a0" (.note (.rem "Subnormals: scaled by 2^54, the result by 2^18.")
    (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0xfffffffffffff#64))
    -- w: [w, a0, x]
    (.let_ "w" (.bits64 (.mul64 (v# 1) (.f64 w54)))
    (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.let_ "r" (ker6IR b) (.mul64 (v# 0) (.f64 w18)))))
    (.note (.rem "\nZero, infinities and NaN.") (.div64 (.f64 wOne64) (v# 1))))⟩

/-- The program. -/
def anyFn (b : Bool) (slowName name : String) : Fn1D := ⟨name,
  -- w: [w, x]
  .let_ "w" (.note (.rem "1/cbrt(x) in the caller's rounding mode, normal x.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (ker6IR b)
    (.note (.rem "\nSubnormals, zero, infinities and NaN.") ((slow6Fn b).cold slowName (v# 2)))))⟩

private theorem slow6_runM (m : Mode) (b : Bool) (x : Binary64) : (slow6Fn b).runM m x =
    if Sub (bits64 x) then mul64M m (rV6M m b (bits64 (mul64M m x (d64 w54)))) (d64 w18)
    else ExecFloat.Binary.div (d64 wOne64) x m := by
  unfold slow6Fn Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl
    (congrArg (fun z => mul64M m z (d64 w18)) (ker6IR_evalM m b (bits64 (mul64M m x (d64 w54))) _)) rfl

theorem anyFn_runM (m : Mode) (b : Bool) (slowName name : String) (x : Binary64) :
    (anyFn b slowName name).runM m x = rFM m b x := by
  unfold anyFn rFM Fn1D.runM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (ker6IR_evalM m b (bits64 x) _) (slow6_runM m b x)

private theorem c_val {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q :=
  of_decodes h

/-- The nonzero subnormals. -/
private theorem sub_err {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (b : Bool) {x : Binary64}
    (h : Sub (bits64 x)) :
    Fin64 (mul64M m (rV6M m b (bits64 (mul64M m x (d64 w54)))) (d64 w18)) ∧
      |val (mul64M m (rV6M m b (bits64 (mul64M m x (d64 w54)))) (d64 w18)) - rcbrtR (val x)| ≤
        ulp (rcbrtR (val x)) := by
  obtain ⟨f54, v54⟩ := c_val (show decodes w54 (2 ^ 54) = true by decide +kernel)
  obtain ⟨f18, v18⟩ := c_val (show decodes w18 (2 ^ 18) = true by decide +kernel)
  push_cast at v54 v18
  obtain ⟨fx, x0, xs⟩ := sub_spec h
  obtain ⟨fy, vy⟩ := mulM_exact m fx f54 (by
    rw [v54, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
    exact (mul_le_mul_of_nonneg_right xs.le (by positivity)).trans (by norm_num)) (by
    obtain ⟨f, v⟩ := Rsqrt.F64.P43.mul_pow2 fx f54 54 v54 (by
      exact (mul_le_mul_of_nonneg_right xs.le (by positivity)).trans (by norm_num))
    rw [v54, ← v]; exact onGrid_val f)
  rw [v54] at vy
  obtain ⟨hn, hr⟩ := sub_scale h fy vy
  obtain ⟨fr, er⟩ := rV6M_err hm b hn
  generalize rV6M m b (bits64 (ExecFloat.Binary.mul x (d64 w54) m)) = r at *
  obtain ⟨fz, vz, hz, ez⟩ := hr r fr er
  obtain ⟨gz, wz⟩ := mulM_exact m fr f18 (by rw [v18]; exact hz) (by rw [v18, ← vz]; exact onGrid_val fz)
  refine ⟨gz, ?_⟩
  rw [wz, v18, ← vz]
  exact ez

/-- **Within one ulp of `1/∛x`** in the directed modes. -/
theorem anyFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (b : Bool)
    (slowName name : String) : Spec64 ((anyFn b slowName name).runM m) 0 := by
  rw [show (anyFn b slowName name).runM m = rFM m b from funext (anyFn_runM m b slowName name)]
  have hdiv : ∀ {x : Binary64}, ¬ dNormal (bits64 x) → ¬ Sub (bits64 x) →
      rFM m b x = ExecFloat.Binary.div (d64 wOne64) x m := by
    intro x h1 h2
    unfold rFM; rw [ite_eq_right h1, ite_eq_right h2]
  refine ⟨fun x hx h0 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    unfold rFM
    split_ifs with h1 h2
    · exact rV6M_err hm b h1
    · exact sub_err hm b h2
    · exact absurd (sub_of_not_normal hx h0 h1) h2
  · rw [hdiv (by decide) (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (by decide) (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (by decide) (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (by decide) (by decide)]; cases m <;> decide +kernel
  · rw [hdiv (fun h => sp64_nan_not_fin hx (red h).1) (fun h => sp64_nan_not_fin hx (sub_spec h).1)]
    unfold ExecFloat.Binary.isNaN
    rw [ExecFloat.Binary.toModel_div]
    exact Model.isNaN_div_of_isNaN (Or.inr hx) _

/-! ## The registrations -/

/-- The promise of `mathri_rcbrt_<acc>`, of the function a program computes. -/
def rcbrtOn (g : Binary64 → Binary64) : Acc → Prop
  | .cr => False
  | .p n => Spec64 g n

/-- `f` in round-to-nearest and `anyFn` in the others. -/
theorem alt_spec (b : Bool) (slowName name : String) {f : Fn1D} (hf : Spec64 f.run 0) (m : Mode)
    (hm : m.InC) : Spec64 (f.runAlt64 (anyFn b slowName name) wEvery64 m) 0 := by
  have hc : ∀ x : Binary64, alt64Cond wEvery64 x := fun x => by
    unfold alt64Cond
    rw [word64_abs_toNat, show wEvery64.toNat = 0xffffffffffffffff from rfl]
    omega
  by_cases hn : m = .nearest
  · rw [show f.runAlt64 (anyFn b slowName name) wEvery64 m = f.run from funext fun x => by
      unfold Fn1D.runAlt64; rw [ite_eq_right (fun h => h.1 hn)]]
    exact hf
  · rw [show f.runAlt64 (anyFn b slowName name) wEvery64 m = (anyFn b slowName name).runM m from
      funext fun x => by unfold Fn1D.runAlt64; rw [ite_eq_left ⟨hn, hc x⟩]]
    exact anyFn_spec (hm.resolve_left hn) b slowName name

/-- `mathri_rcbrt_p0` with FMA. -/
def alt : AltMode64 :=
  ⟨rcbrt, rcbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofRcbrt Gen.p0,
    anyFn true "rcbrt_p0_any_slow" "mathri_rcbrt_p0_any", wEvery64,
    alt_spec true _ _ Gen.p0.sound, "Mathri.Special.Rcbrt.F64.P0.Any.alt"⟩

/-- `mathri_rcbrt_p0` without FMA. -/
def altNoFma : AltMode64 :=
  ⟨rcbrt, rcbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofRcbrt Gen.p0NoFma,
    anyFn false "rcbrt_p0_nf_any_slow" "mathri_rcbrt_p0_any", wEvery64,
    alt_spec false _ _ Gen.p0NoFma.sound, "Mathri.Special.Rcbrt.F64.P0.Any.altNoFma"⟩

end Mathri.Special.Rcbrt.F64.P0.Any
