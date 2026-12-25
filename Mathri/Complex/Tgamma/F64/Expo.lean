/-
The exponent of Stirling's formula as computed (`expo_near`): `(w - 1/2)·log V - w + c + stirP V`, for a
`V` right of the imaginary axis with `|V| ≥ 12`. The error is `2^-53` times
`|w - 1/2|·(21.53·|log V| + 2.03) + 3.01·|w| + …`.
-/
module

public import Mathri.Complex.Tgamma.F64.Parts
public import Mathri.Complex.Log.Spec
import Mathri.Complex.Tgamma.Trans
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub CLogSpec64)

set_option exponentiation.threshold 2000

/-- The exact product and the product of the approximations. -/
private theorem mul_step {A a L l : ℂ} (hA : ‖A - a‖ ≤ 1 / 2 ^ 53 * ‖a‖)
    (hL : ‖L - l‖ ≤ 1 / 2 ^ 53 * (16 * ‖l‖ + 201 / 100)) (hl : ‖l‖ ≤ 64) :
    ‖A * L - a * l‖ ≤ 1 / 2 ^ 53 * (‖a‖ * (1701 / 100 * ‖l‖ + 202 / 100)) ∧
      ‖A‖ ≤ 10001 / 10000 * ‖a‖ ∧ ‖L‖ ≤ ‖l‖ + 1 / 10000 := by
  have a0 := norm_nonneg a
  have l0 := norm_nonneg l
  have nA := norm_sub_norm_le A a
  have nL := norm_sub_norm_le L l
  have A1 : ‖A‖ ≤ (1 + 1 / 2 ^ 50) * ‖a‖ := by norm_num at hA ⊢; linarith only [nA, hA, a0]
  have L1 : ‖L‖ ≤ ‖l‖ + 1 / 2 ^ 42 := by norm_num at hL ⊢; linarith only [nL, hL, hl]
  refine ⟨?_, by norm_num at A1 ⊢; linarith only [A1, a0], L1.trans (by norm_num)⟩
  have e : A * L - a * l = A * (L - l) + (A - a) * l := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have p1 := mul_le_mul A1 hL (norm_nonneg _) (by positivity)
  have p2 := mul_le_mul_of_nonneg_right hA l0
  have q := mul_nonneg a0 l0
  norm_num at p1 p2 ⊢
  linarith only [p1, p2, q, a0]

/-- The sums, `m ≈ p`, `W ≈ w`, `q ≈ d`. -/
private theorem sum_step {m W q : Binary64 × Binary64} {p w d : ℂ} {em eq : ℝ} (fm : Fin2 m)
    (fW : Fin2 W) (fq : Fin2 q) (hm : ‖c64 m - p‖ ≤ 1 / 2 ^ 53 * em)
    (hW : ‖c64 W - w‖ ≤ 1 / 2 ^ 53 * ‖w‖) (hq : ‖c64 q - d‖ ≤ 1 / 2 ^ 53 * eq)
    (h1 : em ≤ 2 ^ 55) (h2 : ‖w‖ ≤ 2 ^ 45) (h3 : eq ≤ 4) (h4 : ‖p‖ ≤ 2 ^ 52) (h5 : ‖d‖ ≤ 4) :
    Fin2 ((m.1 - W.1) + q.1, (m.2 - W.2) + q.2) ∧
      ‖c64 ((m.1 - W.1) + q.1, (m.2 - W.2) + q.2) - (p - w + d)‖ ≤
        1 / 2 ^ 53 * (em * (1 + 1 / 2 ^ 50) + 2001 / 1000 * ‖p‖ + 3001 / 1000 * ‖w‖ + (1 + 1 / 2 ^ 50) * eq + ‖d‖ + 1 / 100) := by
  have s := half_small.2.1
  have s0 := half_small.2.2
  have big : (2 : ℝ) ^ 60 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have a1 : ‖c64 m - c64 W - (p - w)‖ ≤ 1 / 2 ^ 53 * em + 1 / 2 ^ 53 * ‖w‖ := by
    have := norm_sub_le (c64 m - p) (c64 W - w)
    rw [show c64 m - p - (c64 W - w) = c64 m - c64 W - (p - w) by ring] at this
    linarith only [this, hm, hW]
  have a2 := norm_sub_norm_le (c64 m - c64 W) (p - w)
  have a3 := norm_sub_le p w
  have w0 := norm_nonneg w
  have b1 : ‖c64 m - c64 W‖ ≤ 2 ^ 54 := by
    norm_num at a1 h1 h2 h4 ⊢; linarith only [a1, a2, a3, h1, h2, h4]
  obtain ⟨f1, e1⟩ := csub_err fm fW (b1.trans (le_trans (by norm_num) big))
  generalize hD : (m.1 - W.1, m.2 - W.2) = D at f1 e1
  have a4 := norm_sub_norm_le (c64 D) (c64 m - c64 W)
  have a5 := norm_sub_norm_le (c64 q) d
  have a6 := norm_add_le (c64 D) (c64 q)
  have b2 : ‖c64 D + c64 q‖ ≤ 2 ^ 55 := by
    norm_num at a4 e1 b1 s hq h3 h5 ⊢; linarith only [a4, a5, a6, e1, b1, s, hq, h3, h5]
  obtain ⟨f2, e2⟩ := cadd_err f1 fq (b2.trans (le_trans (by norm_num) big))
  have hD' : ((m.1 - W.1) + q.1, (m.2 - W.2) + q.2) = (D.1 + q.1, D.2 + q.2) := by rw [← hD]
  rw [hD']
  refine ⟨f2, ?_⟩
  have a7 := norm_sub_le_norm_sub_add_norm_sub (c64 (D.1 + q.1, D.2 + q.2)) (c64 D + c64 q) (p - w + d)
  have a8 : ‖c64 D + c64 q - (p - w + d)‖ ≤
      ‖c64 D - (c64 m - c64 W)‖ + ‖c64 m - c64 W - (p - w)‖ + ‖c64 q - d‖ := by
    have x := norm_add_le (c64 D - (c64 m - c64 W) + (c64 m - c64 W - (p - w))) (c64 q - d)
    have y := norm_add_le (c64 D - (c64 m - c64 W)) (c64 m - c64 W - (p - w))
    rw [show c64 D - (c64 m - c64 W) + (c64 m - c64 W - (p - w)) + (c64 q - d) =
      c64 D + c64 q - (p - w + d) by ring] at x
    linarith only [x, y]
  -- the moduli of the rounded sums
  have c1 : ‖c64 m - c64 W‖ ≤ ‖p‖ + (1 + 1 / 2 ^ 53) * ‖w‖ + 1 / 2 ^ 53 * em := by
    linarith only [a1, a2, a3]
  have c2 : ‖c64 D + c64 q‖ ≤ (1 + 1 / 2 ^ 53) * (‖p‖ + (1 + 1 / 2 ^ 53) * ‖w‖ + 1 / 2 ^ 53 * em) +
      2 * halfSub + ‖d‖ + 1 / 2 ^ 53 * eq := by
    linarith only [a4, a5, a6, e1, c1, hq, mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)]
  have p0 := norm_nonneg p
  have d0 := norm_nonneg d
  have m0 : 0 ≤ em := by
    have := (norm_nonneg _).trans hm
    norm_num at this; linarith only [this]
  have q0 : 0 ≤ eq := by
    have := (norm_nonneg _).trans hq
    norm_num at this; linarith only [this]
  norm_num at a7 a8 e1 e2 a1 hq c1 c2 s h1 h2 h3 h4 h5 ⊢
  linarith only [a7, a8, e1, e2, a1, hq, c1, c2, s, s0, h1, h2, h3, h4, h5, w0, p0, d0, m0, q0]

theorem big60 : (2 : ℝ) ^ 60 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The logarithm. -/
private theorem log_part {lg : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    {v s : Binary64} {V : ℂ} (h0 : val v ≠ 0) (hV : Rl (s, v) V (2001 / 1000)) (h3 : 0 < V.re)
    (h4 : 0 < val s) (h5 : ‖Complex.log V‖ ≤ 64) :
    Fin2 (lg s v) ∧ ‖c64 (lg s v) - Complex.log V‖ ≤ 1 / 2 ^ 53 * (16 * ‖Complex.log V‖ + 201 / 100) := by
  have hs := half_small.2.1
  have p1 := log_pert (a := c64 (s, v)) (b := V) (η := 2001 / 1000 * (1 / 2 ^ 53)) h4 h3 (by norm_num) hV.2
  have p2 := norm_sub_norm_le (Complex.log (c64 (s, v))) (Complex.log V)
  have p3 : ‖Complex.log (c64 (s, v))‖ ≤ ‖Complex.log V‖ + 1 / 2 ^ 50 := by
    norm_num at p1 ⊢; linarith only [p1, p2]
  obtain ⟨fL, eL⟩ := log_near hl hV.1 h0 (by
    refine le_trans ?_ (le_trans (by norm_num : (65 : ℝ) ≤ 2 ^ 60) big60)
    norm_num at p3; linarith only [p3, h5])
  refine ⟨fL, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (c64 (lg s v)) (Complex.log (c64 (s, v))) (Complex.log V)
  change ‖c64 (lg s v) - Complex.log (c64 (s, v))‖ ≤ _ at eL
  norm_num at p1 p3 eL hs ⊢
  linarith only [this, p1, p3, eL, hs]

/-- The first factor. -/
private theorem fac_part {A u v : Binary64} {w : ℂ} (hw : Arg u v w)
    (hA : Fin64 A ∧ |val A - (w.re - 1 / 2)| ≤ 1 / 2 ^ 53 * |w.re - 1 / 2|) :
    Fin2 (A, v) ∧ ‖c64 (A, v) - (w - 1 / 2)‖ ≤ 1 / 2 ^ 53 * ‖w - 1 / 2‖ := by
  have ea : (w - 1 / 2).re = w.re - 1 / 2 ∧ (w - 1 / 2).im = w.im := by constructor <;> simp
  refine ⟨⟨hA.1, hw.fv⟩, (norm_le_of_sq (B := 1 / 2 ^ 53 * |w.re - 1 / 2|) (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left (by rw [← ea.1]; exact Complex.abs_re_le_norm _) (by positivity))⟩
  have i0 : (c64 (A, v) - (w - 1 / 2)).im = 0 := by
    rw [Complex.sub_im, ea.2]; exact sub_eq_zero.2 hw.im
  have r0 : (c64 (A, v) - (w - 1 / 2)).re = val A - (w.re - 1 / 2) := by
    rw [Complex.sub_re, ea.1]; rfl
  rw [i0, r0, mul_zero, add_zero, ← abs_mul_abs_self, ← pow_two]
  exact pow_le_pow_left₀ (abs_nonneg _) hA.2 2

/-- The product. -/
private theorem prod_part {P L : Binary64 × Binary64} {a l : ℂ} (hA : Fin2 P ∧ ‖c64 P - a‖ ≤ 1 / 2 ^ 53 * ‖a‖)
    (hL : Fin2 L ∧ ‖c64 L - l‖ ≤ 1 / 2 ^ 53 * (16 * ‖l‖ + 201 / 100)) (na : ‖a‖ ≤ 2 ^ 43) (h5 : ‖l‖ ≤ 64) :
    Fin2 (cmF P L) ∧ ‖c64 (cmF P L) - a * l‖ ≤
      1 / 2 ^ 53 * (‖a‖ * (19521 / 1000 * ‖l‖ + 2025 / 1000) + 1 / 1000) := by
  have hs := half_small.2.1
  obtain ⟨m1, m2, m3⟩ := mul_step hA.2 hL.2 h5
  have a0 := norm_nonneg a
  have l0 := norm_nonneg l
  have al0 := mul_nonneg a0 l0
  have al : ‖a‖ * ‖l‖ ≤ 2 ^ 49 := (mul_le_mul na h5 l0 (by positivity)).trans (by norm_num)
  have m4 := mul_le_mul m2 m3 (norm_nonneg _) (by positivity)
  have m5 : ‖c64 P‖ * ‖c64 L‖ ≤ 10001 / 10000 * (‖a‖ * ‖l‖) + 1 / 1000 * ‖a‖ := by
    linarith only [m4, a0]
  obtain ⟨fm, em⟩ := cm_err hA.1 hL.1 (by
    refine le_trans ?_ big60
    norm_num at m5 al na ⊢; linarith only [m5, al, na])
  refine ⟨fm, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub (c64 (cmF P L)) (c64 P * c64 L) (a * l)
  norm_num at em m1 m5 hs ⊢
  linarith only [this, em, m1, m5, hs, al0, a0]

/-- The constant and the series. -/
private theorem ser_part {s v c : Binary64} {V : ℂ} (hV : Rl (s, v) V (2001 / 1000)) (h1 : 12 ≤ ‖V‖)
    (h2 : ‖V‖ ≤ 2 ^ 45) (hc : Fin64 c ∧ |val c| ≤ 1) : Fin2 ((stirF s v).1 + c, (stirF s v).2) ∧
      ‖c64 ((stirF s v).1 + c, (stirF s v).2) - (val c + stirP V)‖ ≤ 1 / 2 ^ 53 * (|val c| + 12 / 100) ∧
      ‖val c + stirP V‖ ≤ |val c| + 1 / 100 := by
  have hs := half_small.2.1
  obtain ⟨ft, et, nt⟩ := stir_near hV h1 h2
  have q1 := norm_sub_norm_le (c64 (stirF s v)) (stirP V)
  have q2 : ‖c64 (stirF s v)‖ ≤ 11 / 1000 := by norm_num at et ⊢; linarith only [q1, et, nt]
  obtain ⟨fq, eq⟩ := addre_near ft hc.1 (q2.trans (by norm_num)) hc.2
  have q3 := norm_add_le (c64 (stirF s v)) (val c : ℂ)
  have q4 := norm_add_le (val c : ℂ) (stirP V)
  rw [Complex.norm_real, Real.norm_eq_abs] at q3 q4
  refine ⟨fq, ?_, by linarith only [q4, nt]⟩
  have := norm_sub_le_norm_sub_add_norm_sub (c64 ((stirF s v).1 + c, (stirF s v).2))
    (c64 (stirF s v) + (val c : ℂ)) (val c + stirP V)
  rw [show c64 (stirF s v) + (val c : ℂ) - (val c + stirP V) = c64 (stirF s v) - stirP V by ring] at this
  norm_num at eq et hs ⊢
  linarith only [this, eq, et, hs, q3, q2]

/-- **The exponent.** -/
theorem expo_near {lg : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    {A u v s c : Binary64} {w V : ℂ} (hw : Arg u v w) (hw' : ‖w‖ ≤ 2 ^ 42) (h0 : val v ≠ 0)
    (hA : Fin64 A ∧ |val A - (w.re - 1 / 2)| ≤ 1 / 2 ^ 53 * |w.re - 1 / 2|)
    (hV : Rl (s, v) V (2001 / 1000)) (h1 : 12 ≤ ‖V‖) (h2 : ‖V‖ ≤ 2 ^ 45) (h3 : 0 < V.re)
    (h4 : 0 < val s) (h5 : ‖Complex.log V‖ ≤ 64) (hc : Fin64 c ∧ |val c| ≤ 1) :
    Fin2 (expoF lg A u v s c) ∧
      ‖c64 (expoF lg A u v s c) - ((w - 1 / 2) * Complex.log V - w + (val c + stirP V))‖ ≤
        1 / 2 ^ 53 * (‖w - 1 / 2‖ * (2153 / 100 * ‖Complex.log V‖ + 203 / 100) + 3001 / 1000 * ‖w‖ +
          201 / 100 * |val c| + 2 / 10) := by
  have na : ‖w - 1 / 2‖ ≤ 2 ^ 43 := by
    have := norm_sub_le w (1 / 2)
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp] at this
    refine this.trans ?_
    norm_num at hw' ⊢; linarith only [hw']
  obtain ⟨fm, em⟩ := prod_part (fac_part hw hA) (log_part hl h0 hV h3 h4 h5) na h5
  obtain ⟨fq, eq, nq⟩ := ser_part hV h1 h2 hc
  have hW : ‖c64 (u, v) - w‖ ≤ 1 / 2 ^ 53 * ‖w‖ := by have := hw.rl.2; rwa [one_mul] at this
  have hx : expoF lg A u v s c =
      (((cmF (A, v) (lg s v)).1 - (u, v).1) + ((stirF s v).1 + c, (stirF s v).2).1,
        ((cmF (A, v) (lg s v)).2 - (u, v).2) + ((stirF s v).1 + c, (stirF s v).2).2) := rfl
  rw [hx]
  generalize cmF (A, v) (lg s v) = m at fm em ⊢
  generalize ((stirF s v).1 + c, (stirF s v).2) = q at fq eq ⊢
  generalize w - 1 / 2 = a at na em ⊢
  generalize Complex.log V = l at h5 em ⊢
  have a0 := norm_nonneg a
  have l0 := norm_nonneg l
  have al0 := mul_nonneg a0 l0
  have al : ‖a‖ * ‖l‖ ≤ 2 ^ 49 := (mul_le_mul na h5 l0 (by positivity)).trans (by norm_num)
  have hp : ‖a * l‖ = ‖a‖ * ‖l‖ := norm_mul _ _
  have c0 := abs_nonneg (val c)
  have hc2 := hc.2
  obtain ⟨F, E⟩ := sum_step (W := (u, v)) fm ⟨hw.fu, hw.fv⟩ fq em hW eq
    (by norm_num at al na ⊢; linarith only [al, na]) (hw'.trans (by norm_num))
    (by linarith only [hc2]) (by rw [hp]; exact al.trans (by norm_num)) (by linarith only [nq, hc2])
  refine ⟨F, E.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [hp]
  norm_num at al na ⊢
  linarith only [al0, a0, al, na, nq, c0, hc2]

end Mathri.Complex.Tgamma.F64
