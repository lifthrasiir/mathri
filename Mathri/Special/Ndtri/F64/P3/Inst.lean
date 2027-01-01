/-
`mathri_ndtri_p3`: the binary64 `Φ⁻¹` within 8 ulp, with no axiom, with FMA or without (`nf`): `√2` times
`-erfc⁻¹ (2x)` from the table of `Mathri.Special.Erfinv.F64.Row.Fn` on the normal `x < 1`; elsewhere (the
subnormals, zeros, ends and NaN) the program of every rounding mode (`Mathri.Special.Ndtri.F64.AnyMode.ndFn`), out of
line, which outside round-to-nearest runs on every input without FMA; with FMA the table does there too
(`Mathri.Special.Ndtri.F64.AnyMode.Row.ndRowFn`).
-/
module

public import Mathri.Special.Erfinv.F64.Row.Prog
public import Mathri.Special.Ndtri.F64.AnyMode.NoFma
public import Mathri.Special.Ndtri.F64.AnyMode.Row.Fn
import Mathri.Special.Ndtri.F64.AnyMode.Row.Spec
public import Mathri.Special.Ndtri.Promise
public import Mathri.Promise.Alt64
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Ndtri.F64.P3.Inst

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv.F64 Mathri.Special.Ndtri.F64.AnyMode FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.Erfinv.F64.AnyMode (runAlt64_wEvery64 runAlt64_wEvery64_nearest)
open Mathri.Special.Erfinv (erfcInv erfcInv_abs_le eq_half)
open Mathri.Special.Ndtri.F64.P3.Gen (wR2 mul_r2 close_r2 r2_err two_mul_ok ndtri_eq_low)
open Mathri.Special.Erfinv.F64.Row (kerIR kerIR_eval sideIR side pool posDom posDom_val rest_eval ndtrR ndtrR_spec rows
  ker_zero)

set_option exponentiation.threshold 2000

/-- `Φ⁻¹`. -/
def body (nf : Bool) : Exp [.f64] .f64 :=
  .note (.rem "2^-1022 <= x < 1; X = 2*x, u = min(X, 2 - X), z = X - 1.") <|
  .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x0010000000000000#64)) (.word 0x3fe0000000000000#64)) true)
    (.let_ "X" (.add64 (v# 0) (v# 0)) <|
      sideIR "X" (.mul64 (.f64 wR2) (kerIR nf Row.Data.T Row.Data.H (v# 0) (.sub64 (v# 2) (.f64 wOne64)))))
    (.call (ps := [.f64]) (params := ["x"]) "ndtri_rest" .cold ndFn.body (.tcons (v# 0) .tnil))

theorem run_eq (nf : Bool) (nm : String) (x : Binary64) : (⟨nm, body nf⟩ : Fn1D).run x =
    if posDom 0x3fe0000000000000 x then f64w wR2 * ndtrR nf Row.Data.T Row.Data.H (x + x) else ndFn.run x := by
  change (body nf).evalP pool (.cons x .nil) = _
  have hr := rest_eval ndFn "ndtri_rest" x (v# 0 : Exp [.f64] .f64) (.cons x .nil) rfl
  have hk := kerIR_eval nf Row.Data.T Row.Data.H (v# 0 : Exp [.f64, .f64, .f64, .f64] .f64)
    (.sub64 (v# 2) (.f64 wOne64))
    (.cons (side (x + x)) (.cons (f64w 0x4000000000000000 - (x + x)) (.cons (x + x) (.cons x .nil))))
  unfold body sideIR posDom
  generalize (Exp.call (ps := [.f64]) (params := ["x"]) "ndtri_rest" .cold ndFn.body (.tcons (v# 0) .tnil) :
    Exp [.f64] .f64) = R at *
  generalize kerIR nf Row.Data.T Row.Data.H (v# 0 : Exp [.f64, .f64, .f64, .f64] .f64)
    (.sub64 (v# 2) (.f64 wOne64)) = K at *
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  change (if (bits64 x - 0x0010000000000000#64).toNat < 0x3fe0000000000000 then
    f64w wR2 * K.evalP pool
      (.cons (side (x + x)) (.cons (f64w 0x4000000000000000 - (x + x)) (.cons (x + x) (.cons x .nil))))
      else R.evalP pool (.cons x .nil)) = _
  rw [hr, hk]; rfl

/-- `x + x` is exact. -/
private theorem dbl {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1) : Fin64 (x + x) ∧ val (x + x) = 2 * val x := by
  have h1 : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have f : Fin64 (x + x) := add_fin fx fx (by
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h, h1])
  obtain ⟨f2, v2⟩ := two_mul_ok fx h
  refine ⟨f, ?_⟩
  rw [add_val f, ← two_mul]
  exact roundAt_of_onGrid (v2 ▸ onGrid_val f2)

private theorem row_close (nf : Bool) {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1022 : ℤ) ≤ val x) (h1 : val x < 1) :
    Fin64 (f64w wR2 * ndtrR nf Row.Data.T Row.Data.H (x + x)) ∧
      |val (f64w wR2 * ndtrR nf Row.Data.T Row.Data.H (x + x)) - ndtri (val x)| ≤ 2 ^ (3 : ℤ) * ulp (ndtri (val x)) := by
  have hp : 0 < val x := lt_of_lt_of_le (two_zpow_pos _) h0
  obtain ⟨f2, v2⟩ := dbl fx (by rw [abs_of_pos hp]; exact h1.le)
  obtain ⟨fr, er⟩ := ndtrR_spec rows nf f2 (by rw [v2]; linarith only [h0, hp]) (by rw [v2]; linarith only [h1])
  have hy := erfcInv_abs_le f2 (by rw [v2]; linarith only [hp]) (by rw [v2]; linarith only [h1])
  obtain ⟨f, e⟩ := mul_r2 (σ := 1) (by norm_num) (w := wR2) (by decide +kernel) r2_err fr (y := -erfcInv (val (x + x)))
    (by rw [abs_neg]; exact hy) (by
      rw [abs_neg]
      refine er.trans (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (abs_nonneg _)) (le_add_of_nonneg_right (by positivity))))
  rw [v2, show 1 * √2 * -erfcInv (2 * val x) = ndtri (val x) by rw [ndtri_eq_low hp h1]; ring] at e
  exact ⟨f, close_r2 e⟩

theorem spec (nf : Bool) (nm : String) : NdtriSpec64 (⟨nm, body nf⟩ : Fn1D).run 3 := by
  have h := nd_spec .nearest
  rw [show ndFn.runM .nearest = ndFn.run from funext fun x => Fn1D.runM_nearest _ x] at h
  obtain ⟨hc, h0, h1, h2, h3, h4, h5, h6⟩ := h
  have hv : ∀ {x}, posDom 0x3fe0000000000000 x → Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x ∧ val x < 1 := fun k => by
    have := posDom_val (by norm_num) k
    rwa [show wordAbs (2 ^ 52 + 0x3fe0000000000000) = 1 by unfold wordAbs; norm_num] at this
  have hd : ∀ x, ¬ posDom 0x3fe0000000000000 x → (⟨nm, body nf⟩ : Fn1D).run x = ndFn.run x := fun x k => by
    rw [run_eq, ite_eq_right k]
  have lo := two_zpow_pos (-1022)
  refine ⟨fun x fx hx hx2 => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · by_cases k : posDom 0x3fe0000000000000 x
    · rw [run_eq, ite_eq_left k]; exact row_close nf fx (hv k).2.1 hx2
    · rw [hd x k]; exact hc x fx hx hx2
  · by_cases k : posDom 0x3fe0000000000000 x
    · rw [run_eq, ite_eq_left k, eq_half fx hx]
      unfold ndtrR
      rw [show f64w 0x3fe0000000000000 + f64w 0x3fe0000000000000 = f64w wOne64 by
          apply Configured.Family.toModel_injective; decide +kernel,
        show f64w wOne64 - f64w wOne64 = d64 0 by apply Configured.Family.toModel_injective; decide +kernel,
        ker_zero nf (by decide +kernel)]
      apply Configured.Family.toModel_injective; decide +kernel
    · rw [hd x k]; exact h0 x fx hx
  · rw [hd x fun k => by have := (hv k).2.1; rw [hx] at this; exact absurd lo (not_lt.2 this)]
    exact h1 x fx hx
  · rw [hd x fun k => by have := (hv k).2.2; rw [hx] at this; exact lt_irrefl _ this]
    exact h2 x fx hx
  · rw [hd x fun k => by
      obtain ⟨-, a, b⟩ := hv k
      rcases hx with hx | hx
      · exact lt_asymm hx (lo.trans_le a)
      · exact lt_asymm hx b]
    exact h3 x fx hx
  · rw [hd _ fun k => absurd (hv k).1 (by decide)]; exact h4
  · rw [hd _ fun k => absurd (hv k).1 (by decide)]; exact h5
  · rw [hd x fun k => nan_not_fin hx (hv k).1]; exact h6 x hx

/-- `mathri_ndtri_p3`. -/
def p3 (nf : Bool) : CertifiedNdtri where
  fn := ⟨"mathri_ndtri_p3", body nf⟩
  p := 3
  theorem_ := s!"Mathri.Special.Ndtri.F64.P3.Inst.p3 {nf}"
  sound := spec nf _

/-- The entry for `Mathri.Registry.altModes64NoFma`. -/
def alt (nf : Bool) : AltMode64 where
  F := ndtri64
  onRun g := fun | .cr => NdtriSpec64CR g | .p n => NdtriSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofNdtri (p3 nf)
  alt := ndFn
  bound := wEvery64
  anyMode m _ := by
    change NdtriSpec64 ((p3 nf).fn.runAlt64 ndFn wEvery64 m) 3
    by_cases hm : m = .nearest
    · rw [hm, runAlt64_wEvery64_nearest]; exact (p3 nf).sound
    · rw [runAlt64_wEvery64 _ _ _ hm]; exact nd_spec m
  theorem_ := "Mathri.Special.Ndtri.F64.AnyMode.nd_spec"

/-- The entry for `Mathri.Registry.altModes64`: the table in the caller's mode, with FMA. -/
def altRow : AltMode64 where
  F := ndtri64
  onRun g := fun | .cr => NdtriSpec64CR g | .p n => NdtriSpec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofNdtri (p3 false)
  alt := AnyMode.Row.ndRowFn Row.Data.T Row.Data.H ndFn "ndtri_any_rest" "mathri_ndtri_p3_any"
  bound := wEvery64
  anyMode m _ := by
    change NdtriSpec64 ((p3 false).fn.runAlt64 _ wEvery64 m) 3
    by_cases hm : m = .nearest
    · rw [hm, runAlt64_wEvery64_nearest]; exact (p3 false).sound
    · rw [runAlt64_wEvery64 _ _ _ hm]; exact AnyMode.Row.ndRow_spec _ _ m
  theorem_ := "Mathri.Special.Ndtri.F64.AnyMode.Row.ndRow_spec"

end Mathri.Special.Ndtri.F64.P3.Inst
