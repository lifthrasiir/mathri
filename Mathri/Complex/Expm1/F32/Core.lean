/-
`cexpm1f`, `cexp2m1f` and `cexp10m1f`: the binary64 program at the arguments, each part rounded to
binary32. The error is that of one rounding and `2^-28` of the binary64 one
(`Mathri.Complex.nclose32_rnd`), overflow included.
-/
module

public import Mathri.Complex.Expm1.Spec
import Mathri.Complex.Norm32
import Mathri.Complex.Sinh.Special

@[expose] public section

namespace Mathri.Complex.Expm1

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF)

/-- The binary64 program `K`, named `sub` in the C source, on the arguments, and one rounding of
each part. -/
def viaF64 (name sub : String) (K : Fn2DI) : Fn2I where
  name := name
  body := .note (.rem "The binary64 function, each part rounded once to binary32.") <|
    .unpack (names := ["re", "im"]) (.call (ps := [.f64, .f64]) sub .dontCare K.body
      (.tcons (.ext (v# 1)) (.tcons (.ext (v# 0)) .tnil)) (params := ["x", "y"]))
    (pairE (.rnd (v# 1)) (.rnd (v# 0)))

theorem viaF64_run (name sub : String) (K : Fn2DI) (x y : Binary32) :
    (viaF64 name sub K).run x y =
      (rndF (K.run (extF x) (extF y)).1, rndF (K.run (extF x) (extF y)).2) := rfl

private theorem ext_nfin {y : Binary32} (hy : ¬ F32.Fin32 y) : ¬ Fin64 (extF y) := by
  rcases inf_or_nan32 hy with (rfl | rfl) | h
  · rw [ext_inf.1]; decide
  · rw [ext_inf.2]; decide
  · intro h1
    have h2 := F64.not_nan_of_fin h1
    have h3 := nan_ext h
    unfold NaN64 at h3; rw [h3] at h2; exact absurd h2 (by decide)

private theorem rnd_zeroOf (r : ℝ) : rndF (zeroOf64 r) = zeroOf32 r := by
  unfold zeroOf64 zeroOf32; split_ifs <;> decide

private theorem rnd_consts : rndF F64.inf64 = F32.inf32 ∧ rndF mone64 = mone32 ∧
    rndF F64.zero64 = F32.zero32 := ⟨by decide, by decide, by decide⟩

private theorem rnd_ext_zero {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x = 0) :
    rndF (extF x) = x := by
  rcases eq_zero32 hx h with rfl | rfl
  · rw [ext_zero.1, rnd_zero.1]
  · rw [ext_zero.2, rnd_zero.2]

private theorem ends32 {L : ℝ} {g : Binary64 → Binary64 → Binary64 × Binary64} (h : Cm1Ends64 L g) :
    Cm1Ends32 L (fun x y => (rndF (g (extF x) (extF y)).1, rndF (g (extF x) (extF y)).2)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c1, c2, c3⟩ := rnd_consts
  refine ⟨fun x y hx h0 hy h0' => ?_, fun y hy h0 => ?_, fun y hy h0 => ?_, fun y hy => ?_,
    fun x y hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    dsimp only
    rw [h1 _ _ fx (vx.trans h0) fy (vy.trans h0')]
    exact Prod.ext (rnd_ext_zero hx h0) (rnd_ext_zero hy h0')
  · obtain ⟨fy, vy⟩ := F64.ext_spec hy
    obtain ⟨a1, a2, a3⟩ := h2 _ fy (vy.trans h0)
    dsimp only
    rw [ext_inf.1, ext_inf.2, a2, a3]
    exact ⟨fun x => by rw [a1]; exact rnd_ext_zero hy h0, c1, c2⟩
  · obtain ⟨fy, vy⟩ := F64.ext_spec hy
    obtain ⟨a1, a2⟩ := h3 _ fy (by rw [vy]; exact h0)
    dsimp only
    rw [ext_inf.1, ext_inf.2, a1, a2, vy]
    exact ⟨Prod.ext (rnd_infOf _) (rnd_infOf _), Prod.ext c2 (rnd_zeroOf _)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h4 _ (ext_nfin hy)
    dsimp only
    rw [ext_inf.1, ext_inf.2, a2, a4]
    exact ⟨fun x hx => ⟨nan_rnd (a1 _ (F64.ext_spec hx).1).1, nan_rnd (a1 _ (F64.ext_spec hx).1).2⟩,
      c1, nan_rnd a3, Prod.ext c2 c3⟩
  · obtain ⟨a1, a2⟩ := h5 _ (extF y) (nan_ext hx)
    refine ⟨nan_rnd a1, fun h => nan_rnd (a2 fun h' => h ?_)⟩
    by_cases hy : F32.Fin32 y
    · exact ⟨hy, (F64.ext_spec hy).2.symm.trans h'.2⟩
    · exact absurd h'.1 (ext_nfin hy)

/-- **One rounding from the binary64 program.** -/
theorem viaF64_sound (name sub : String) {K : Fn2DI} {E : ℂ → ℂ} {L e : ℝ} (he : 0 ≤ e)
    (h : Cm1Spec64 E L K.run e) :
    Cm1Spec32 E L (viaF64 name sub K).run (1 / 2 + e * 2 ^ (-28 : ℤ)) := by
  rw [show (viaF64 name sub K).run = _ from funext fun x => funext fun y => viaF64_run name sub K x y]
  refine ⟨fun x y hx hy => ?_, ends32 h.2⟩
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨fy, vy⟩ := F64.ext_spec hy
  have h1 := h.1 _ _ fx fy
  have e1 : c64 (extF x, extF y) = c32 (x, y) := Complex.ext vx vy
  rw [e1] at h1
  exact nclose32_rnd h1 he

end Mathri.Complex.Expm1
