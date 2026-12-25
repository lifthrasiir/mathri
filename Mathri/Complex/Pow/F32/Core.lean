/-
The binary32 complex powers with a complex exponent: a binary64 one, rounded (`powFn32_spec`). The
arguments are exact in binary64.
-/
module

public import Mathri.Complex.Pow.Spec
import Mathri.Complex.Pow.F32.Conv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Pow.F32

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val extF)
open Mathri.F32 (Fin32)

/-- `g` in binary32. -/
def powFn32 (name : String) (g : Fn4DI) : Fn4I where
  name := name
  body := .note (.rem "the binary64 function, rounded") <|
    .unpack (names := ["re", "im"])
      (.call (ps := [.f64, .f64, .f64, .f64]) (g.name ++ "_parts") .dontCare g.body
      (.tcons (.ext (v# 3)) (.tcons (.ext (v# 2)) (.tcons (.ext (v# 1)) (.tcons (.ext (v# 0)) .tnil))))
      (params := ["x", "y", "u", "v"]))
    (pairE (.rnd (v# 1)) (.rnd (v# 0)))

private theorem run_eq {name : String} {g : Fn4DI} (x y c d : Binary32) :
    (powFn32 name g).run x y c d = rnd2 (g.run (extF x) (extF y) (extF c) (extF d)) := rfl

theorem powFn32_spec (name : String) {powr : Bool} {g : Fn4DI} (h : CpowSpec64 powr g.run 5) :
    CpowSpec32 powr (powFn32 name g).run 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun x y c d hx hy hc hd hz hκ => ?_, fun x y c d hc hd c0 d0 => ?_,
    fun x y c d hx hy hu hv hc hd h0 => ?_, fun x y c d hi hc hd h0 => ?_,
    fun x y c d h => ?_, fun x y c d hN i1 i2 hc hd h0 => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    obtain ⟨fc, vc⟩ := F64.ext_spec hc
    obtain ⟨fd, vd⟩ := F64.ext_spec hd
    have := h1 _ _ _ _ fx fy fc fd
    rw [vx, vy, ext_negz hy, show c64 (extF c, extF d) = c32 (c, d) from Complex.ext vc vd] at this
    rw [run_eq]
    exact near32 (powK_nonneg _ _ _ _ _) (this hz hκ)
  · obtain ⟨fc, vc⟩ := F64.ext_spec hc
    obtain ⟨fd, vd⟩ := F64.ext_spec hd
    have := h2 (extF x) (extF y) _ _ fc fd (vc.trans c0) (vd.trans d0)
    have e : (Fin64 (extF x) ∧ Fin64 (extF y) ∧ (val (extF x) ≠ 0 ∨ val (extF y) ≠ 0)) ↔
        (Fin32 x ∧ Fin32 y ∧ (F32.val x ≠ 0 ∨ F32.val y ≠ 0)) := by
      by_cases hx : Fin32 x
      · by_cases hy : Fin32 y
        · rw [(F64.ext_spec hx).2, (F64.ext_spec hy).2]
          exact ⟨fun k => ⟨hx, hy, k.2.2⟩,
            fun k => ⟨(F64.ext_spec hx).1, (F64.ext_spec hy).1, k.2.2⟩⟩
        · exact ⟨fun k => absurd k.2.1 (ext_not_fin hy), fun k => absurd k.2.1 hy⟩
      · exact ⟨fun k => absurd k.1 (ext_not_fin hx), fun k => absurd k.1 hx⟩
    rw [run_eq]
    by_cases k : powr = true ∧ ¬ (Fin32 x ∧ Fin32 y ∧ (F32.val x ≠ 0 ∨ F32.val y ≠ 0))
    · rw [ite_eq_left ⟨k.1, fun q => k.2 (e.1 q)⟩] at this
      rw [ite_eq_left k]; exact rnd_nan2 this
    · rw [ite_eq_right (fun q => k ⟨q.1, fun r => q.2 (e.2 r)⟩)] at this
      rw [ite_eq_right k, this, rnd_one]
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    obtain ⟨fc, vc⟩ := F64.ext_spec hc
    obtain ⟨fd, vd⟩ := F64.ext_spec hd
    have := h3 _ _ _ _ fx fy (by rw [vx]; exact hu) (vy.trans hv) fc fd (by rwa [vc, vd])
    rw [vc] at this
    rw [run_eq]; exact rnd_lim this
  · obtain ⟨fc, vc⟩ := F64.ext_spec hc
    obtain ⟨fd, vd⟩ := F64.ext_spec hd
    have := h4 (extF x) (extF y) _ _ (hi.imp ext_inf ext_inf) fc fd (by rwa [vc, vd])
    rw [vc] at this
    rw [run_eq]; exact rnd_lim this
  · rw [run_eq]; exact rnd_nan2 (h5 (extF x) (extF y) _ _ (h.imp ext_not_fin ext_not_fin))
  · obtain ⟨fc, vc⟩ := F64.ext_spec hc
    obtain ⟨fd, vd⟩ := F64.ext_spec hd
    rw [run_eq]; exact rnd_nan2 (h6 (extF x) (extF y) _ _ (hN.imp ext_nan ext_nan) (ext_not_inf i1)
      (ext_not_inf i2) fc fd (by rwa [vc, vd]))

end Mathri.Complex.Pow.F32
