/-
The faithful binary32 programs on the rows of `Mathri.Atan2.Row`: the shell of
`Mathri.Atan2.Row.rowIR32W` around the kernel `kerPIR` with a polynomial of low degree, rounded to
binary32 with no test (`rowFn32`, `rowFn32_close`).
-/
module

public import Mathri.Atan2.Row.Shell32W
public import Mathri.Atan2.Row.PolyFn
public import Mathri.IR.Cold
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW)
open Mathri.Real (atan2R)

/-- The program: `pe` the polynomial, `slow` the program outside the range, a cold function `cold`. -/
def rowFn32 (K : Tab) (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (slow : Fn2) (cold name : String)
    (fm : Bool := true) : Fn2 := ⟨name, rowIR32W K false (.rnd (kerPIR pe fm)) (slow.cold cold)⟩

/-- Within half of `2^-24` of `F`, relatively, a binary64 rounds to within an ulp of `F`. -/
theorem rnd_close {v : Binary64} {F : ℝ} (fv : Fin64 v) (h : |val v - F| ≤ 1 / 2 ^ 25 * |F|)
    (h4 : |F| ≤ 7) : F32.Fin32 (rndF v) ∧ |F32.val (rndF v) - F| ≤ F32.ulp F := by
  have hb : |val v| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val v) F
    have h8 : (8 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, h, h4, h8]
  obtain ⟨f, e⟩ := rnd_spec fv hb
  refine ⟨f, ?_⟩
  rw [e]
  refine F32.faithful (h.trans ?_)
  have := F32.ulp_ge F
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by rw [zpow_neg, one_div]; norm_num] at this
  linarith only [this]

/-- **The program is faithful** outside its slow path. -/
theorem rowFn32_close {K : Tab} {κ : ℝ} (hK : TabOK K κ)
    (hz : K.T.getD 0 0 = 0#64 ∧ K.T.getD 1 0 = 0#64) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pf : Binary64 → Binary64}
    (he : PolyFnOK pe pf) {E₀ E₁ : ℝ} (hp : PolyP κ (fun h => pf (h * h)) E₀ E₁) (h00 : 0 ≤ E₀)
    (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hB0 : 1.002 * E₀ + 3.3 / 2 ^ 53 ≤ 1 / 2 ^ 25) (hB1 : 0.137 * E₁ + 12.3 / 2 ^ 53 ≤ 1 / 2 ^ 25)
    (slow : Fn2) (cold name : String) (y x : Binary32) (fm : Bool := true) :
    (rowFn32 K pe slow cold name fm).run y x = slow.run y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.Fin32 ((rowFn32 K pe slow cold name fm).run y x) ∧
        |F32.val ((rowFn32 K pe slow cold name fm).run y x) - κ * atan2R (F32.val y) (F32.val x)| ≤
          F32.ulp (κ * atan2R (F32.val y) (F32.val x))) := by
  rcases rowIR32W_cases hK hz hT hO (.rnd (kerPIR pe fm)) (slow.cold cold) (f := slow.run)
    (fun a b ρ => slow.cold_eval cold a b ρ) y x with h | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, h, l, ax, ay,
      ux, uy, inv, A, e⟩
  · exact .inl h
  · refine .inr ⟨fy, fx, y0, x0, ?_⟩
    have e2 : (rowFn32 K pe slow cold name fm).run y x =
        rndF (kerP (quotF (ofW l) (ofW h) (at2 K.T i 0) fm) (pf (quotF (ofW l) (ofW h) (at2 K.T i 0) fm *
          quotF (ofW l) (ofW h) (at2 K.T i 0) fm)) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) fm) := by
      let ρ : Env Rest32 := .cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l (.cons inv (.cons ax (.cons ay
        (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))
      exact e.trans (congrArg rndF (kerPIR_eval he fm _ _ _ _ _ _ ρ))
    have n1 := (nof_01 fm).2
    obtain ⟨f, v⟩ := A.close hp h00 h01 h10 h11 fm (B := 1 / 2 ^ 25) (by linarith only [hB0, n1])
      (by linarith only [hB1, n1])
    rw [e2]
    exact rnd_close f v A.F4

end Mathri.Atan2.Row
