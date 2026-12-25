/-
The binary64 programs of the `pN` tiers on the rows of `Mathri.Atan2.Row`: the shell of
`Mathri.Atan2.Row.rowIR64` around the kernel `kerPIR` with a polynomial, and nothing after it
(`rowFn64`, `rowFn64_close`).
-/
module

public import Mathri.Atan2.Row.Shell64
public import Mathri.Atan2.Row.PolyFn
public import Mathri.IR.Cold
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)

/-- The program: `pe` the polynomial, `slow` the program outside the range, a cold function `cold`. -/
def rowFn64 (K : Tab) (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (slow : Fn2D) (cold name : String) :
    Fn2D := ⟨name, rowIR64 K (kerPIR pe) (slow.cold cold)⟩

/-- **The program is within `2^p` ulp** outside its slow path, for a kernel within `2^p·2^-53`. -/
theorem rowFn64_close {K : Tab} {κ : ℝ} (hK : TabOK K κ) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pf : Binary64 → Binary64}
    (he : PolyFnOK pe pf) {E₀ E₁ : ℝ} (hp : PolyP κ (fun h => pf (h * h)) E₀ E₁) (p : ℕ)
    (h00 : 0 ≤ E₀) (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hB0 : 1.002 * E₀ + 2.1 / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53)
    (hB1 : 0.137 * E₁ + 6.8 / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53) (slow : Fn2D) (cold name : String)
    (y x : Binary64) :
    (rowFn64 K pe slow cold name).run y x = slow.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 ((rowFn64 K pe slow cold name).run y x) ∧
        |val ((rowFn64 K pe slow cold name).run y x) - κ * atan2R (val y) (val x)| ≤
          2 ^ (p : ℤ) * ulp (κ * atan2R (val y) (val x))) := by
  rcases rowIR64_cases hK hT hO (kerPIR pe) (slow.cold cold) (f := slow.run)
    (fun a b ρ => slow.cold_eval cold a b ρ) y x with h | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, a, b,
      h, l, ax, ay, ux, uy, inv, -, -, A, e⟩
  · exact .inl h
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    let ρ : Env Rest64 := .cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l (.cons inv (.cons ax
      (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))
    have e2 := e.trans (kerPIR_eval he a b (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ρ)
    obtain ⟨f, v⟩ := A.close hp h00 h01 h10 h11 hB0 hB1
    rw [show (rowFn64 K pe slow cold name).run y x = _ from e2]
    refine ⟨f, v.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (ulp_ge (κ * atan2R (val y) (val x)))
      (by positivity : (0 : ℝ) ≤ 2 ^ p)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_num] at this
    rw [zpow_natCast]
    linarith only [this]

/-- The special values of the slow path. -/
theorem ends_of_slow64 {W : A2Words} {f g : Binary64 → Binary64 → Binary64}
    (h : ∀ y x, f y x = g y x ∨ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0))
    (hg : A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits W g) :
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits W f := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have key : ∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) → f y x = g y x :=
    fun y x hn => (h y x).resolve_right hn
  refine ⟨fun y x hh => ?_, fun y x a b c => ?_, fun y x a b c d => ?_, fun y x a b c => ?_,
    fun y x a c => ?_⟩
  · rw [key y x]
    · exact g1 y x hh
    · rintro ⟨fy, fx, -, -⟩
      rcases hh with hh | hh
      · rw [w64_not_nan_of_fin fy] at hh; exact Bool.noConfusion hh
      · rw [w64_not_nan_of_fin fx] at hh; exact Bool.noConfusion hh
  · rw [key y x (fun hn => hn.2.2.1 b)]; exact g2 y x a b c
  · rw [key y x (fun hn => hn.2.2.2 d)]; exact g3 y x a b c d
  · rw [key y x (fun hn => by have := hn.2.1; rw [Fin64, c.1] at this; exact Bool.noConfusion this)]
    exact g4 y x a b c
  · rw [key y x (fun hn => by have := hn.1; rw [Fin64, a.1] at this; exact Bool.noConfusion this)]
    exact g5 y x a c

end Mathri.Atan2.Row
