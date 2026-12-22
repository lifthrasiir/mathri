/-
A tier of the magic-constant cube roots from the words `ws` of its polynomial: the core `mgCore`
is within `ρ` of `∛x` (relative) in every rounding mode, with FMA (`fma`) or without, once the
certificates of `tierOK` check (the fit, the coefficients, and `ψ·0.34 + Es + 8·2^-52 ≤ ρ`).
-/
module

public import Mathri.Cbrt.Magic.Err
import Mathri.Cbrt.Magic.Fit

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.F64 Mathri.Real Mathri.Real.Cheb Mathri.IR FloatLib.Floats

/-- Every word is a finite coefficient of at most `100`. -/
def coefOK (ws : List ℕ) : Bool :=
  ws.all fun w => match cbQ w with
    | some q => decide (|q| ≤ 100)
    | none => false

theorem coefOK_spec {ws : List ℕ} (h : coefOK ws = true) :
    ∀ w ∈ ws, ∃ q, cbQ w = some q ∧ |q| ≤ 100 := by
  intro w hw
  simp only [coefOK, List.all_eq_true] at h
  have := h w hw
  cases hc : cbQ w with
  | none => simp [hc] at this
  | some q => exact ⟨q, rfl, by simpa [hc] using this⟩

/-- The checks of a tier. -/
def tierOK (fma : Bool) (ws : List ℕ) (phi : List ℚ) (psi rho : ℚ) : Bool :=
  certOK ws phi psi && coefOK ws && !ws.isEmpty && decide (0 ≤ psi) && decide (psi ≤ 1 / 100) &&
    decide (psi * (34 / 100) + Es fma (qsOf ws) + 8 / 2 ^ 52 ≤ rho)

/-- **The core of a tier, in every rounding mode.** -/
theorem core_tier (m : Mode) (fma : Bool) {ws : List ℕ} {phi : List ℚ} {psi rho : ℚ}
    (h : tierOK fma ws phi psi rho = true) {x : Binary64} (hx : Fin64 x)
    (h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52)
    (hv : val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)) :
    Fin64 (mgCore m fma ws x) ∧
      |val (mgCore m fma ws x) - cbrt (val x)| ≤ (rho : ℝ) * |cbrt (val x)| := by
  simp only [tierOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hc, hq⟩, hne⟩, hp0⟩, hp1⟩, hrho⟩ := h
  have hq' := coefOK_spec hq
  have hne' : ws ≠ [] := by
    intro e; simp [e] at hne
  have hall : ∀ x ∈ qsOf ws, |x| ≤ 100 := by
    intro q hq
    simp only [qsOf, List.mem_map] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨y, hy, hy100⟩ := hq' w hw
    simpa [hy] using hy100
  obtain ⟨e1, e2, hB0, hB1⟩ := Es_le fma (qsOf ws) hall
  have cl : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ (b : ℝ) := fun h => Rat.cast_le.2 h
  have hp1' : (psi : ℝ) ≤ 1 / 100 := by have := cl hp1; push_cast at this; exact this
  have hp0' : (0 : ℝ) ≤ psi := by have := cl hp0; push_cast at this; exact this
  have hE1 : ((Es fma (qsOf ws) : ℚ) : ℝ) ≤ 1 / 1000 := by
    have := cl e1
    refine this.trans ?_
    push_cast; norm_num
  have hE0 : (0 : ℝ) ≤ (Es fma (qsOf ws) : ℝ) := by have := cl e2; push_cast at this; exact this
  have hB107 : ((Bs (qsOf ws) : ℚ) : ℝ) ≤ 107 := by have := cl hB1; push_cast at this; exact this
  have hfit : ∀ d : ℝ, |d| ≤ 621 / 10000 →
      |pv (qsOf ws) d * cbrt ((midQ : ℝ) + d) ^ 2 - 1| ≤ (psi : ℝ) * (34 / 100) :=
    fun d hd => fit_cbrt hc hd hp1'
  have hhorn : ∀ d : Binary64, Fin64 d → |val d| ≤ 621 / 10000 →
      Fin64 (hornM m fma d ws) ∧
        |val (hornM m fma d ws) - pv (qsOf ws) (val d)| ≤ (Es fma (qsOf ws) : ℝ) ∧
        |pv (qsOf ws) (val d)| ≤ 107 := by
    intro d fd hd
    obtain ⟨f, e, b⟩ := hornM_spec m fma fd (hd.trans (by norm_num)) ws hne' hq'
    exact ⟨f, e, b.trans hB107⟩
  obtain ⟨f, e⟩ := core_err m fma ws (ψ := (psi : ℝ) * (34 / 100)) (E := Es fma (qsOf ws))
    hfit (by positivity) (by nlinarith only [hp1']) hhorn hE0 hE1 hx h1 h2 hv
  refine ⟨f, e.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := cl hrho
  push_cast at this
  linarith only [this]

end Mathri.Cbrt.Magic
