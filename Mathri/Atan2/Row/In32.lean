/-
The binary32 interval programs on the rows of `Mathri.Atan2.Row`: the kernel `kerPIR` with a
polynomial of degree 3 and the neighbour test of `Mathri.F32.nbrF32` on its value (`rowInFn32`). The
test rejects about one input in a million; those and the ones outside the rows take the slow path. The
fast path needs no axiom (`rowInFn32_cases`).
-/
module

public import Mathri.Atan2.Row.Shell32
public import Mathri.Atan2.Row.PolyFn
public import Mathri.Atan2.ColdIn
public import Mathri.F32.NbrIR
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (ofW nbrF32IR nbrF32IR_eval nbrSel32 nbrF32 nbrOK32 nbr_enclX32)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- `24·2^52 + 2^32`. -/
def wN32 : BitVec 64 := 0x0180000100000000#64

/-- The program: `pe` the polynomial, `slow` the other program, a cold function `cold`. -/
def rowInFn32 (K : Tab) (pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (slow : Fn2I)
    (cold name : String) : Fn2I :=
  ⟨name, rowIR32 K 0x7f7fffff#32
    (.let_ (kerPIR pe) (nbrF32IR wN32 .zero (cold2I slow cold (v# 20) (v# 19)))) (cold2I slow cold)⟩

/-- **The program** runs the slow path or gives a strict enclosure of `κ·atan2(y, x)`. -/
theorem rowInFn32_cases {K : Tab} {κ : ℝ} (hK : TabOK K κ) (hT : K.T.length = 2 ^ 10)
    (hO : K.O.length = 2 ^ 4) {pe : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pf : Binary64 → Binary64}
    (he : PolyFnOK pe pf) {E₀ E₁ : ℝ} (hp : PolyP κ (fun h => pf (h * h)) E₀ E₁) (h00 : 0 ≤ E₀)
    (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hB0 : 1.002 * E₀ + 2.1 / 2 ^ 53 ≤ 64 / 2 ^ 53) (hB1 : 0.137 * E₁ + 6.8 / 2 ^ 53 ≤ 64 / 2 ^ 53)
    (slow : Fn2I) (cold name : String) (y x : Binary32) :
    (rowInFn32 K pe slow cold name).run y x = slow.run y x ∨
      (F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.EnclX ((rowInFn32 K pe slow cold name).run y x).1
          ((rowInFn32 K pe slow cold name).run y x).2 (κ * atan2R (F32.val y) (F32.val x))) := by
  rcases rowIR32_cases hK hT hO (top := 0x7f7fffff#32) (by decide)
    (.let_ (kerPIR pe) (nbrF32IR wN32 .zero (cold2I slow cold (v# 20) (v# 19)))) (cold2I slow cold)
    (f := fun y x => ((slow.run y x).1, (slow.run y x).2, ())) (fun a b ρ => cold2I_eval slow cold a b ρ)
    y x with h | ⟨fy, fx, y0, x0, H, A₀, C₀, i, j, h, l, ax, ay, ux, uy, inv, -, -, -, -, -, A, e⟩
  · refine .inl ?_
    unfold Fn2I.run
    rw [show (rowInFn32 K pe slow cold name).body.eval (.cons x (.cons y .nil)) = _ from h]
    rfl
  · obtain ⟨fv, ev⟩ := A.close hp h00 h01 h10 h11 hB0 hB1
    let ρ : Env Rest32 := .cons (j <<< 1) (.cons (i <<< 1) (.cons h (.cons l (.cons inv (.cons ax
      (.cons ay (.cons ux (.cons uy (.cons x (.cons y .nil))))))))))
    have ek := kerPIR_eval he (ofW l) (ofW h) (at2 K.T i 0) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1) ρ
    have hF0 := A.F0
    have hF4 := A.F4
    clear A
    set v := kerP (quotF (ofW l) (ofW h) (at2 K.T i 0)) (pf (quotF (ofW l) (ofW h) (at2 K.T i 0) *
      quotF (ofW l) (ofW h) (at2 K.T i 0))) (at2 K.T i 1) (at2 K.O j 0) (at2 K.O j 1)
    have e2 : (rowInFn32 K pe slow cold name).run y x = nbrSel32 (nbrF32 wN32 v) (slow.run y x) := by
      let ρ₁ : Env Ctx32 := .cons (at2 K.O j 1) (.cons (at2 K.O j 0) (.cons (at2 K.T i 1)
        (.cons (at2 K.T i 0) (.cons (ofW h) (.cons (ofW l) ρ)))))
      let ρ₂ : Env (.f64 :: Ctx32) := .cons ((kerPIR pe).eval ρ₁) ρ₁
      have e3 := e.trans (nbrF32IR_eval (slow := cold2I slow cold (v# 20) (v# 19)) wN32 .zero ρ₂
        (z := slow.run y x) (fun a b c => rfl))
      rw [show ρ₂.get .zero = v from ek] at e3
      unfold Fn2I.run
      rw [show (rowInFn32 K pe slow cold name).body.eval (.cons x (.cons y .nil)) = _ from e3]
      rfl
    rw [e2]
    by_cases hn : nbrOK32 (nbrF32 wN32 v).1 (nbrF32 wN32 v).2
    · refine .inr ⟨fy, fx, y0, x0, ?_⟩
      unfold nbrSel32
      rw [ite_eq_left hn]
      generalize κ * atan2R (F32.val y) (F32.val x) = F at *
      have k1 := abs_sub_abs_le_abs_sub F (val v)
      rw [abs_sub_comm] at k1
      have k2 := abs_sub_abs_le_abs_sub (val v) F
      have c1 : (64 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
      have k3 : 64 / 2 ^ 53 * |F| ≤ 1 / 100 * |F| := mul_le_mul_of_nonneg_right c1 (abs_nonneg _)
      have k4 : |F| ≤ 1.02 * |val v| := by linarith only [k1, k3, ev, abs_nonneg F]
      refine nbr_enclX32 (D := 2 ^ 32) (by decide) (by norm_num) (by norm_num) fv ?_ ?_
        (ε := 66 / 2 ^ 53) (ev.trans (by linarith only [k4, abs_nonneg F])) (by norm_num) hn
      · have : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 41 := by rw [zpow_neg]; norm_num
        have h2 : (1 : ℝ) / 2 ^ 41 = 1 / 2 ^ 40 / 2 := by norm_num
        refine this.trans ?_
        linarith only [h2, hF0, k4, abs_nonneg F]
      · have : (8 : ℝ) ≤ 3 * 2 ^ (126 : ℤ) := by norm_num
        linarith only [this, hF4, k2, k3, ev]
    · unfold nbrSel32
      rw [ite_eq_right hn]
      exact .inl rfl

end Mathri.Atan2.Row
