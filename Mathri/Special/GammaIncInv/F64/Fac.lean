/-
What a region of the residual owes (`Fac`): a factor `p + q` near `M` and the exponent near `W`, `P` or `Q` being `M·exp(-W)`, with errors that
`logRT_good` turns into `RGood`; and Temme's form (`tem_fac`, `temBig_fac`).
-/
module

public import Mathri.Special.GammaIncInv.F64.Good
public import Mathri.Special.GammaIncInv.SlopeR
public import Mathri.Special.GammaInc.Large
import Mathri.Special.GammaIncInv.TemAbs
import Mathri.Special.GammaInc.Top
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open FloatLib.Numerics Mathri.Real
open Mathri.Special.GammaInc.F64 (Tabs)

set_option exponentiation.threshold 2000

/-- The factor `p + q` and the exponent `E + El` at `x`; the last bound leaves `1/2^66` to the given value. -/
def Fac (c : Bool) (a x : ℝ) (E El p q : Binary64) : Prop :=
  Fin64 E ∧ Fin64 El ∧ Fin64 p ∧ Fin64 q ∧ |val q| ≤ |val p| ∧ |val p| ≤ 2 ^ 100 ∧ ∃ M W δ ε : ℝ, pqR c a x = M * Real.exp (-W) ∧ 1 / 2 ^ 479 ≤ M ∧ M ≤ 4 ∧ 0 ≤ W ∧ W ≤ 800 ∧
    |val p + val q - M| ≤ δ * M ∧ δ ≤ 1 / 2 ^ 49 ∧ |val E + val El - W| ≤ ε ∧ ε ≤ 1 / 2 ^ 50 ∧ |val El| ≤ 1 / 2 ^ 52 * W ∧
    (1001 / 1000 * δ + ε + 1 / 2 ^ 66 + 1 / 2 ^ 67 ≤ 286 / 100 / 2 ^ 53 * |slp c a x| ∨
      W ≤ 1 / 32 ∧ 1001 / 1000 * δ + ε + 1 / 2 ^ 66 + (11 / 10 / 2 ^ 62 * W ^ 2 + 1 / 2 ^ 95 * W + 1 / 2 ^ 97) ≤ 286 / 100 / 2 ^ 53 * |slp c a x|)

/-- The errors of Temme's form against the slope. -/
theorem tem_total {a W X U g η M cf : ℝ} (a1 : 1 ≤ a) (hη : η ≤ 5048 / 10000 ∨ η ≤ 5142 / 10000 ∧ 2 ≤ a) (hg : g = 1 / √a) (hc : 367 / 1000 * √a ≤ cf) (W0 : 0 ≤ W)
    (W1 : W ≤ 9 / 5 * a) (_X0 : 0 ≤ X) (X1 : X ≤ 1) (hX : √W * X ≤ 565 / 1000) (U0 : 0 ≤ U) (U1 : U ≤ 1784 / 10000) (_M0 : 0 ≤ M) (hM : M ≤ 1001 / 1000 * (X / 2 + U * g)) :
    1001 / 1000 * (107 / 100 * (X / 2) + (η + 1 / 10000) * g + 9 / 1000 * M) + (1 / 2 ^ 9 + 1 / 2 ^ 14 : ℝ) * W * M + (1 / 2 ^ 13 + 1 / 2 ^ 14) * M ≤ 286 / 100 * cf := by
  have a0 : 0 < a := by linarith only [a1]
  have r1 : 1 ≤ √a := Real.one_le_sqrt.2 a1
  have r0 : 0 < √a := by linarith only [r1]
  have g0 : 0 < g := by rw [hg]; positivity
  have ga : g * √a = 1 := by rw [hg]; field_simp
  have g1 : g ≤ 1 := by rw [hg, div_le_one r0]; exact r1
  have Ug : U * g ≤ 1784 / 10000 * g := mul_le_mul_of_nonneg_right U1 g0.le
  -- `W·M`
  have s1 : √W ≤ 1342 / 1000 * √a := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt a0.le]; linarith only [W1, a0]
  have w1 : W * X ≤ 565 / 1000 * (1342 / 1000 * √a) := by
    have k := mul_le_mul hX s1 (Real.sqrt_nonneg W) (by norm_num)
    have e : √W * X * √W = W * X := by rw [mul_right_comm, Real.mul_self_sqrt W0]
    rw [e] at k; exact k
  have w2 : W * (U * g) ≤ 9 / 5 * (1784 / 10000) * √a := by
    have k := mul_le_mul W1 Ug (mul_nonneg U0 g0.le) (by positivity)
    have e : a * g = √a := by rw [hg]; rw [mul_one_div, Real.div_sqrt]
    linarith only [k, e]
  have w3 : W * M ≤ 701 / 1000 * √a := by
    have k := mul_le_mul_of_nonneg_left hM W0
    linarith only [k, w1, w2, r0]
  rcases hη with h | ⟨h, a2⟩
  · have k1 := mul_le_mul_of_nonneg_right h g0.le
    linarith only [k1, w3, hM, Ug, X1, g1, r1, hc, g0]
  · have k1 := mul_le_mul_of_nonneg_right h g0.le
    have r2 : 14 / 10 ≤ √a := Real.le_sqrt_of_sq_le (by linarith only [a2])
    have g2 : g ≤ 10 / 14 := by
      by_contra hh
      have := mul_lt_mul (not_le.1 hh) r2 (by norm_num) g0.le
      linarith only [ga, this]
    linarith only [k1, w3, hM, Ug, X1, g2, r2, hc, g0]

/-- **Temme's form**, from the pairs of `S` and `1/√a`. -/
theorem tem_key (b : Bool) (c : Bool) {sg a ia x E El Sh Sl : Binary64} {U η : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (fs : Fin64 sg) (hs : val sg = if c then 1 else -1)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (W1 : val a * phi (val x / val a) ≤ 784)
    (W2 : phi (val x / val a) ≤ 9 / 5) (hS : PNear Sh Sl (-U) (η / 2 ^ 53)) (η0 : 0 ≤ η) (hη : η ≤ 5048 / 10000 ∨ η ≤ 5142 / 10000 ∧ 2 ≤ val a) (U1 : 87 / 1000 ≤ U)
    (U2 : U ≤ 1784 / 10000)
    (hT : |erfc √(val a * phi (val x / val a)) / 2 - val sg * (Real.exp (-(val a * phi (val x / val a))) * (U * (1 / √(val a)))) - pqR c (val a) (val x)| ≤
      1 / 2 ^ 60 * pqR c (val a) (val x))
    (hl : 1 / √(val a) ≤ 1165 / 100 * (Real.exp (val a * phi (val x / val a)) * pqR c (val a) (val x))) :
    let g := gPair b a ia (ExecFloat.Binary.sqrt a)
    let r := temSum b sg (rAll b E El).1 (rAll b E El).2 Sh Sl g.1 g.2
    Fac c (val a) (val x) E El r.1 r.2 := by
  intro g r
  have a0 : 0 < val a := by linarith only [a1]
  have W0 : 0 ≤ val a * phi (val x / val a) := mul_nonneg a0.le (phi_nonneg (div_pos x0 a0))
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have g1 : 1 / 2 ^ 250 ≤ 1 / √(val a) := one_div_le_one_div_of_le (by linarith only [r1]) (Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (by norm_num)⟩)
  have g2 : 1 / √(val a) ≤ 1 := by rw [div_le_one (by linarith only [r1])]; exact r1
  have hσ : val sg = 1 ∨ val sg = -1 := by rw [hs]; cases c <;> simp
  have η1 : η ≤ 5142 / 10000 := by rcases hη with h | h <;> linarith only [h]
  have P0 := pqR_pos c a0 x0
  have hc := slp_cof c a0 x0
  have cg := cof_ge a1
  obtain ⟨m1, m2, m3, m4, f1, f2, q1, q2, e⟩ := temPQ_abs b fs rfl hσ W0 W1 HE hW hS η0 (by linarith only [η1]) U1 (by linarith only [U2])
    (gPair_near b fa fi a1 a2 hi) g1 g2 P0 hT hl
  have T : ∀ {M : ℝ}, 0 ≤ M → M ≤ 1001 / 1000 * (erfcx √(val a * phi (val x / val a)) / 2 + U * (1 / √(val a))) → _ := fun {M} h1 h2 =>
    tem_total (M := M) a1 hη rfl cg W0 (by linarith only [mul_le_mul_of_nonneg_left W2 a0.le]) (erfcx_pos _).le (erfcx_le_one (Real.sqrt_nonneg _)) (by
      refine (mul_erfcx_le (Real.sqrt_nonneg _)).trans ?_
      have : (1770 : ℝ) / 1000 ≤ √Real.pi := Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d4])
      exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)) (by linarith only [U1]) U2 h1 h2
  have MM : Real.exp (val a * phi (val x / val a)) * pqR c (val a) (val x) * Real.exp (-(val a * phi (val x / val a))) = pqR c (val a) (val x) := by
    rw [mul_right_comm, ← Real.exp_add]; simp
  have Ug : 0 ≤ U * (1 / √(val a)) := mul_nonneg (by linarith only [U1]) ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 250).trans g1)
  have sU : -(val sg * (U * (1 / √(val a)))) ≤ U * (1 / √(val a)) ∧ val sg * (U * (1 / √(val a))) ≤ U * (1 / √(val a)) := by
    rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith only [Ug]
  have U3 : U * (1 / √(val a)) ≤ 1784 / 10000 * (1 / √(val a)) := mul_le_mul_of_nonneg_right U2 ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 250).trans g1)
  have ηg : (η + 1 / 10000) * (1 / √(val a)) ≤ 5143 / 10000 * (1 / √(val a)) :=
    mul_le_mul_of_nonneg_right (by linarith only [η1]) ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 250).trans g1)
  have er : temSum b sg (rAll b E El).1 (rAll b E El).2 Sh Sl (gPair b a ia (ExecFloat.Binary.sqrt a)).1 (gPair b a ia (ExecFloat.Binary.sqrt a)).2 = r := rfl
  rw [er] at f1 f2 q1 q2 e
  clear_value r
  have T := T (by linarith only [m1]) (m3.trans (by linarith only [sU.1]))
  have Eh := HE.sum
  have El' := HE.lo
  have X1 := erfcx_le_one (Real.sqrt_nonneg (val a * phi (val x / val a)))
  obtain ⟨fE, fl⟩ := And.intro HE.fE HE.fl
  have g0 : 0 < 1 / √(val a) := lt_of_lt_of_le (by positivity) g1
  clear hT hS HE hW W2 cg P0 hs hη a2 hi
  generalize Real.exp (val a * phi (val x / val a)) * pqR c (val a) (val x) = M at *
  generalize erfcx √(val a * phi (val x / val a)) = X at *
  generalize val a * phi (val x / val a) = W at *
  generalize 1 / √(val a) = y at *
  have M0 : 0 < M := by linarith only [m1]
  have hN : 107 / 100 * (X / 2) + (η + 1 / 10000) * y + 9 / 1000 * M ≤ 16 * M := by linarith only [m4, sU.2, U3, ηg, hl, M0]
  generalize 107 / 100 * (X / 2) + (η + 1 / 10000) * y + 9 / 1000 * M = N at *
  have dM : N / 2 ^ 53 / M * M = N / 2 ^ 53 := div_mul_cancel₀ _ M0.ne'
  refine ⟨fE, fl, f1, f2, q1, q2.trans (by norm_num), M, W, N / 2 ^ 53 / M, _, MM.symm, le_trans (by norm_num) m1, m2.trans (by norm_num), W0, W1.trans (by norm_num),
    by rw [dM]; exact e, ?_, Eh, ?_, ?_, .inl (le_of_mul_le_mul_right ?_ M0)⟩
  · rw [div_div, div_le_iff₀ (by positivity)]; linarith only [hN]
  · linarith only [W1]
  · linarith only [El', W0]
  · linarith only [T, dM, hc, M0]

end Mathri.Special.GammaIncInv.F64
