/-
The binary64 `erfcx` below `26` (`Mathri.Special.Erfcx.mainM`, `Mathri.Special.Erfcx.smallM`), on any `exp` and
`erfc` within an ulp: with `x² = Xh + Xl + δ`,

    erfcx x = e^Xh · (e^(x² - Xh) · erfc x),

and the errors relative to it are, in units of `2^-52`, 1 for each function, 0.8 for the factor
`e^(x² - Xh)` (its last sum and the terms from `Xl⁴/24` on, `|Xl| < 2^-12.3`) and 1/2 for each of the
two products: below 3.9, so within `2^-50·erfcx x`.
-/
module

public import Mathri.Special.Erfcx.F64.Fn
public import Mathri.Exp.Spec
public import Mathri.Erfc.Spec
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F64.Range
import Mathri.Erfc.F64.Sq
import Mathri.Special.LogNdtr.F32.P0.Const
import Mathri.Erf.F32.Poly
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerR hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv)
open Mathri.Special.LogNdtr (ulp_rel)

set_option exponentiation.threshold 2000

/-! ## The factor `e^(x² - Xh)` -/

/-- Four terms of `e^t`. -/
private theorem exp4 {t : ℝ} (ht : |t| ≤ 1 / 5000) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)| ≤ 1 / 24 * (5 / 4) * |t| ^ 4 := by
  have h := Real.exp_bound (x := t) (ht.trans (by norm_num)) (n := 4) (by norm_num)
  have e : ∑ m ∈ Finset.range 4, t ^ m / (m.factorial : ℝ) = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]; ring

private theorem exp_near {d : ℝ} (hd : |d| ≤ 1 / 2) : |Real.exp d - 1| ≤ 2 * |d| :=
  Real.abs_exp_sub_one_le (hd.trans (by norm_num))

/-- The errors of the factor, on reals: `t = Xl`, `s = x² - Xh`. -/
private theorem factor_real {t s Q T P : ℝ} (ht : |t| ≤ 784 / 2 ^ 22) (hs : |s - t| ≤ 1024 / 2 ^ 72)
    (hQ : |Q - (1 + t * (1 / 2 + t * (6004799503160661 / 2 ^ 55)))| ≤ 11 / 10 / 2 ^ 52)
    (hT : |T - t * Q| ≤ u * |t * Q| + η) (hP : |P - (1 + T)| ≤ u * |1 + T| + η) :
    |P - Real.exp s| ≤ 4 / 5 / 2 ^ 52 * Real.exp s := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  rw [hu] at hT hP
  have h4 := exp4 (ht.trans (by norm_num))
  have hp4 : |t| ^ 4 ≤ (784 / 2 ^ 22) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ht 4
  have ht2 : |t ^ 2| ≤ (784 / 2 ^ 22) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have ht3 : |t ^ 3| ≤ (784 / 2 ^ 22) ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 3
  obtain ⟨a1, a2⟩ := abs_le.1 ht
  obtain ⟨b1, b2⟩ := abs_le.1 ht2
  obtain ⟨c1, c2⟩ := abs_le.1 ht3
  -- t·Q
  have q1 : |t * Q - (t + t ^ 2 / 2 + t ^ 3 * (6004799503160661 / 2 ^ 55))| ≤
      784 / 2 ^ 22 * (11 / 10 / 2 ^ 52) := by
    have e : t * Q - (t + t ^ 2 / 2 + t ^ 3 * (6004799503160661 / 2 ^ 55)) =
        t * (Q - (1 + t * (1 / 2 + t * (6004799503160661 / 2 ^ 55)))) := by ring
    rw [e, abs_mul]; exact mul_le_mul ht hQ (abs_nonneg _) (by positivity)
  obtain ⟨d1, d2⟩ := abs_le.1 q1
  norm_num at a1 a2 b1 b2 c1 c2 d1 d2 hp4
  have q2 : |t * Q| ≤ 1 / 5000 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2]
  have hT' : |T - t * Q| ≤ 1 / 2 ^ 65 := by
    refine hT.trans ?_
    have : (1 : ℝ) / 2 ^ 53 * (1 / 5000) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 65 := by norm_num
    linarith only [q2, hη, this]
  obtain ⟨e1, e2⟩ := abs_le.1 hT'
  obtain ⟨f1, f2⟩ := abs_le.1 q2
  have hT1 : |1 + T| ≤ 1 + 1 / 4000 := by
    rw [abs_le]; norm_num at e1 e2 ⊢; constructor <;> linarith only [e1, e2, f1, f2]
  have hP' : |P - (1 + T)| ≤ 1 / 2 ^ 53 * (1 + 1 / 4000) + 1 / 2 ^ 200 := by
    linarith only [hP, hT1, hη]
  -- e^s against e^t
  have hd := exp_near (d := s - t) (hs.trans (by norm_num))
  have hEt : Real.exp s = Real.exp t * Real.exp (s - t) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨g1, g2⟩ := abs_le.1 (h4.trans (mul_le_mul_of_nonneg_left hp4 (by norm_num)))
  have hEt1 : Real.exp t ≤ 1 + 1 / 4000 := by
    norm_num at g2 ⊢; linarith only [g2, a2, b2, c2]
  have hEt0 : 1 - 1 / 4000 ≤ Real.exp t := by
    norm_num at g1 ⊢; linarith only [g1, a1, b1, c1]
  have hst : |Real.exp s - Real.exp t| ≤ (1 + 1 / 4000) * (2 * (1024 / 2 ^ 72)) := by
    have e : Real.exp s - Real.exp t = Real.exp t * (Real.exp (s - t) - 1) := by rw [hEt]; ring
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hEt1 (hd.trans (by linarith only [hs])) (abs_nonneg _) (by positivity)
  obtain ⟨i1, i2⟩ := abs_le.1 hst
  obtain ⟨j1, j2⟩ := abs_le.1 hP'
  have hs0 : 999 / 1000 ≤ Real.exp s := by
    norm_num at i1 ⊢; linarith only [i1, hEt0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs0 (by positivity))
  rw [abs_le]
  norm_num at c1 c2 d1 d2 e1 e2 g1 g2 i1 i2 j1 j2 ⊢
  constructor <;> linarith only [c1, c2, d1, d2, e1, e2, g1, g2, i1, i2, j1, j2]

private theorem one_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

/-- The factor, in the program. -/
theorem factor_spec {t : Binary64} {s : ℝ} (ft : Fin64 t) (ht : |val t| ≤ 784 / 2 ^ 22)
    (hs : |s - val t| ≤ 1024 / 2 ^ 72) :
    let P := add64M .nearest (f64w wOne) (mul64M .nearest t (hornerM .nearest t expQ))
    Fin64 P ∧ |val P - Real.exp s| ≤ 4 / 5 / 2 ^ 52 * Real.exp s := by
  intro P
  have hR : |val t| ≤ ((1 / 5000 : ℚ) : ℝ) := ht.trans (by norm_num)
  obtain ⟨Qf, Qe⟩ := Erf.hornerM_HornerErr .nearest (R := 1 / 5000) (by norm_num) (by norm_num) ft hR
    (forall₂_dq (ws := expQ) (by decide +kernel)) (by decide +kernel) (by decide)
  have hE : hornerE (1 / 5000) (expQ.map dq) ≤ 11 / 10 / 2 ^ 52 := by decide +kernel
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  have e : hornerR (val t) (expQ.map dq) =
      1 + val t * (1 / 2 + val t * (6004799503160661 / 2 ^ 55)) := by
    have e1 : expQ.map dq = [1, 1 / 2, 6004799503160661 / 2 ^ 55] := by decide +kernel
    rw [e1]; simp only [hornerR]; push_cast; ring
  rw [e] at Qe
  have Qe := Qe.trans hE'
  set Q := hornerM .nearest t expQ
  have hQ2 : |val Q| ≤ 2 := by
    have h1 : |val t * (1 / 2 + val t * (6004799503160661 / 2 ^ 55))| ≤ 1 / 2 := by
      have t1 : |val t * (6004799503160661 / 2 ^ 55 : ℝ)| ≤ 784 / 2 ^ 22 * 1 := by
        rw [abs_mul]; exact mul_le_mul ht (by rw [abs_of_pos (by norm_num)]; norm_num)
          (abs_nonneg _) (by positivity)
      have t2 : |1 / 2 + val t * (6004799503160661 / 2 ^ 55 : ℝ)| ≤ 1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num at t1 ⊢; linarith only [t1]
      rw [abs_mul]
      exact (mul_le_mul ht t2 (abs_nonneg _) (by positivity)).trans (by norm_num)
    obtain ⟨p1, p2⟩ := abs_le.1 Qe
    obtain ⟨p3, p4⟩ := abs_le.1 h1
    rw [abs_le]; norm_num at p1 p2 p3 p4 ⊢; constructor <;> linarith only [p1, p2, p3, p4]
  have htQ : |val t * val Q| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul ht hQ2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨Tf, Te⟩ := mulN ft Qf (htQ.trans (le_trans (by norm_num) big_le_posMax))
  set T := ExecFloat.Binary.mul t Q .nearest
  obtain ⟨onf, ov⟩ := one_spec
  have hTb : |val T| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val T) (val t * val Q)
    have hu : u = 1 / 2 ^ 53 := by norm_num [u]
    rw [hu] at Te
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2) + 1 / 2 ^ 200 ≤ 1 / 2 := by norm_num
    linarith only [this, Te, htQ, hη, h3]
  obtain ⟨Pf, Pe⟩ := addN onf Tf (by
    rw [ov]; refine (abs_add_le _ _).trans ?_
    rw [abs_one]; exact le_trans (by linarith only [hTb]) (by norm_num : (2 : ℝ) ≤ 2 ^ (1023 : ℤ)))
  rw [ov] at Pe
  exact ⟨Pf, factor_real ht hs Qe Te Pe⟩

/-! ## The two paths -/

/-- The value of `exp` on a finite `X` in range. -/
private theorem exp_use {E : Binary64 → Binary64} (hE : Exp.ExpSpec64 E 0) {X : Binary64}
    (fX : Fin64 X) (h0 : 0 ≤ val X) (h1 : val X ≤ 1023 * Real.log 2 + 1 / 1000) :
    Fin64 (E X) ∧ |val (E X) - Real.exp (val X)| ≤ 1 / 2 ^ 52 * Real.exp (val X) := by
  have hl : 1 / 2 ≤ Real.log 2 := by
    have := (Rat.cast_le (K := ℝ)).2 (show (1 / 2 : ℚ) ≤ ln2Lo by unfold ln2Lo; norm_num)
    push_cast at this; linarith only [this, ln2_mem.1]
  obtain ⟨f, e⟩ := hE.1 X fX (by linarith only [h1, hl])
  refine ⟨f, ?_⟩
  have hp := Real.exp_pos (val X)
  have h := ulp_rel (v := Real.exp (val X)) (by
    rw [abs_of_pos hp]
    exact le_trans (by norm_num) (Real.one_le_exp h0))
  rw [abs_of_pos hp] at h
  rw [zpow_zero, one_mul] at e
  exact e.trans h

private theorem erfc_use {C : Binary64 → Binary64} (hC : Erfc.ErfcSpec64 C 0) {x : Binary64}
    (fx : Fin64 x) (h : val x ≤ 26) :
    Fin64 (C x) ∧ |val (C x) - erfc (val x)| ≤ 1 / 2 ^ 52 * erfc (val x) := by
  obtain ⟨f, e⟩ := hC.1 x fx
  refine ⟨f, ?_⟩
  have hp := erfc_pos (val x)
  have h2 := ulp_rel (v := erfc (val x)) (by
    rw [abs_of_pos hp]
    exact le_trans (by norm_num) (erfc_lb h))
  rw [abs_of_pos hp] at h2
  rw [zpow_zero, one_mul] at e
  exact e.trans h2

/-- The last product: in range because `erfcx x` is. -/
private theorem last_mul {A B : Binary64} {a b α β x : ℝ} (fA : Fin64 A) (fB : Fin64 B) (ha : 0 < a)
    (hb : 0 < b) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hα : α ≤ 1 / 2 ^ 49) (hβ : β ≤ 1 / 2 ^ 49)
    (h1 : |val A - a| ≤ α * a) (h2 : |val B - b| ≤ β * b) (hab : a * b = erfcx x)
    (hlo : -(7495322764862414 / 2 ^ 48) ≤ x) (hhi : x ≤ 26) (hmin : 1 / 2 ^ 1000 ≤ erfcx x) :
    Fin64 (mul64M .nearest A B) ∧ |val (mul64M .nearest A B) - erfcx x| ≤
      (α + β + 1 / 2 ^ 53 + 1 / 2 ^ 70) * erfcx x := by
  have hp := prod_near ha hb hα0 hβ0 hα hβ h1 h2
  have h3 := abs_sub_abs_le_abs_sub (val A * val B) (a * b)
  rw [abs_of_pos (mul_pos ha hb)] at h3
  have hc : (α + β + 1 / 2 ^ 98) * (a * b) ≤ 1 / 2 ^ 47 * (a * b) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos ha hb).le
    linarith only [hα, hβ, show (1 : ℝ) / 2 ^ 49 + 1 / 2 ^ 49 + 1 / 2 ^ 98 ≤ 1 / 2 ^ 47 by norm_num]
  have hr := erfcx_under64 hlo hhi
  rw [← hab] at hr
  obtain ⟨f, e⟩ := mulN fA fB (by linarith only [hp, h3, hc, hr])
  refine ⟨f, ?_⟩
  have := mul_rel ha hb hα0 hβ0 hα hβ h1 h2 e (hab ▸ hmin)
  rwa [hab] at this

private theorem erfcx_lb {x : ℝ} (hx : x ≤ 26) : 1 / 2 ^ 985 ≤ erfcx x :=
  (erfc_lb hx).trans (le_mul_of_one_le_left (erfc_pos x).le (Real.one_le_exp (sq_nonneg x)))

/-- **`7/16 ≤ |x|`, below `26` and in range.** -/
theorem mainM_spec {E C : Binary64 → Binary64} (hE : Exp.ExpSpec64 E 0) (hC : Erfc.ErfcSpec64 C 0)
    {x : Binary64} (fx : Fin64 x) (h0 : 7 / 16 ≤ |val x|)
    (hlo : -(7495322764862414 / 2 ^ 48) ≤ val x) (hhi : val x ≤ 26) :
    Fin64 (mainM E C x) ∧ |val (mainM E C x) - erfcx (val x)| ≤ 1 / 2 ^ 50 * erfcx (val x) := by
  have h28 : |val x| ≤ 28 := by
    rw [abs_le]; norm_num at hlo ⊢; constructor <;> linarith only [hlo, hhi]
  obtain ⟨f1, f2, g1, -, -, g2, g3⟩ := Erfc.c64Sq_spec .nearest fx h0 h28
  have hx2 : val x ^ 2 ≤ 784 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h28 2
    rw [sq_abs] at this; linarith only [this]
  have hrange := sq_le64 hlo hhi
  unfold mainM
  dsimp only
  set Xh := (Erfc.c64Sq .nearest x).1
  set Xl := (Erfc.c64Sq .nearest x).2
  have hXl : |val Xl| ≤ 784 / 2 ^ 22 := g3.trans (div_le_div_of_nonneg_right hx2 (by positivity))
  have hδ : |val x ^ 2 - val Xh - val Xl| ≤ 784 / 2 ^ 72 := by
    rw [show val x ^ 2 - val Xh - val Xl = -(val Xh + val Xl - val x ^ 2) by ring, abs_neg]
    exact g2.trans (div_le_div_of_nonneg_right hx2 (by positivity))
  obtain ⟨Pf, Pe⟩ := factor_spec f2 hXl (hδ.trans (by norm_num))
  obtain ⟨Ef, Ee⟩ := exp_use hE f1 (by linarith only [g1]) (by
    have := (abs_le.1 hXl).1
    have h3 := (abs_le.1 hδ).1
    norm_num at this h3 ⊢; linarith only [this, h3, hrange])
  obtain ⟨Cf, Ce⟩ := erfc_use hC fx hhi
  set p := Real.exp (val x ^ 2 - val Xh)
  set P := add64M .nearest (f64w wOne) (mul64M .nearest Xl (hornerM .nearest Xl expQ))
  have hp0 : 0 < p := Real.exp_pos _
  have hc0 := erfc_pos (val x)
  have hs2 : |val x ^ 2 - val Xh| ≤ 1 / 4 := by
    have := abs_add_le (val x ^ 2 - val Xh - val Xl) (val Xl)
    rw [sub_add_cancel] at this
    exact this.trans ((add_le_add hδ hXl).trans (by norm_num))
  have hp1 := exp_near (hs2.trans (by norm_num))
  obtain ⟨k1, k2⟩ := abs_le.1 hp1
  have hp2 : 1 / 2 ≤ p := by linarith only [k1, hs2]
  have hp3 : p ≤ 2 := by linarith only [k2, hs2]
  have hpc : 1 / 2 ^ 1000 ≤ p * erfc (val x) := by
    have := mul_le_mul hp2 (erfc_lb hhi) (by positivity) hp0.le
    exact le_trans (by norm_num) this
  have hPC := prod_near hp0 hc0 (by positivity) (by positivity) (by norm_num) (by norm_num) Pe Ce
  have hPC1 : |val P * val (C x)| ≤ 2 ^ (1023 : ℤ) := by
    have h3 := abs_sub_abs_le_abs_sub (val P * val (C x)) (p * erfc (val x))
    rw [abs_of_pos (mul_pos hp0 hc0)] at h3
    have h4 : p * erfc (val x) ≤ 2 * 2 := mul_le_mul hp3 (erfc_lt_two _).le hc0.le (by norm_num)
    have h5 : (4 / 5 / 2 ^ 52 + 1 / 2 ^ 52 + 1 / 2 ^ 98) * (p * erfc (val x)) ≤ 1 * (2 * 2) :=
      mul_le_mul (by norm_num) h4 (mul_pos hp0 hc0).le (by norm_num)
    exact le_trans (by linarith only [h3, h4, h5, hPC]) (by norm_num : (8 : ℝ) ≤ 2 ^ (1023 : ℤ))
  obtain ⟨Df, De⟩ := mulN Pf Cf (hPC1.trans big_le_posMax)
  have hD := mul_rel hp0 hc0 (by positivity) (by positivity) (by norm_num) (by norm_num) Pe Ce De hpc
  have hab : Real.exp (val Xh) * (p * erfc (val x)) = erfcx (val x) := by
    rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]; rfl
  obtain ⟨yf, ye⟩ := last_mul Ef Df (Real.exp_pos _) (mul_pos hp0 hc0) (by positivity)
    (by positivity) (by norm_num) (by norm_num) Ee hD hab hlo hhi
    (le_trans (by norm_num) (erfcx_lb hhi))
  exact ⟨yf, ye.trans (mul_le_mul_of_nonneg_right (by norm_num) (erfcx_pos _).le)⟩

/-- **`|x| < 7/16`.** -/
theorem smallM_spec {E C : Binary64 → Binary64} (hE : Exp.ExpSpec64 E 0) (hC : Erfc.ErfcSpec64 C 0)
    {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 7 / 16) :
    Fin64 (smallM E C x) ∧ |val (smallM E C x) - erfcx (val x)| ≤ 1 / 2 ^ 50 * erfcx (val x) := by
  obtain ⟨b1, b2⟩ := abs_le.1 h
  have hx2 : val x * val x ≤ 1 / 5 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at this; norm_num at this; linarith only [this]
  have hx0 : 0 ≤ val x * val x := mul_self_nonneg _
  have hb : |val x * val x| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_nonneg hx0]; exact hx2.trans (by norm_num)
  obtain ⟨sf, se⟩ := mulN fx fx (hb.trans big_le_posMax)
  have hs0 : 0 ≤ val (ExecFloat.Binary.mul x x .nearest) := by
    obtain ⟨-, v⟩ := mulM_spec .nearest fx fx hb
    rw [v, ← roundAtM_of_onGrid .nearest onGrid_zero]
    exact Formats.BinaryInterchange.Model.roundAt_mono fmt hx0 .nearest
  unfold smallM
  set s := ExecFloat.Binary.mul x x .nearest
  rw [abs_of_nonneg hx0] at se
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  rw [hu] at se
  have se' : |val s - val x ^ 2| ≤ 1 / 2 ^ 55 := by
    rw [pow_two]
    have : (1 : ℝ) / 2 ^ 53 * (1 / 5) + 1 / 2 ^ 200 ≤ 1 / 2 ^ 55 := by norm_num
    linarith only [se, hx2, hη, this]
  have hs1 : val s ≤ 1 := by
    have := (abs_le.1 se').2
    norm_num at this; linarith only [this, hx2]
  have hl : 1 / 2 ≤ Real.log 2 := by
    have := (Rat.cast_le (K := ℝ)).2 (show (1 / 2 : ℚ) ≤ ln2Lo by unfold ln2Lo; norm_num)
    push_cast at this; linarith only [this, ln2_mem.1]
  obtain ⟨Ef, Ee⟩ := exp_use hE sf hs0 (by linarith only [hs1, hl])
  obtain ⟨Cf, Ce⟩ := erfc_use hC fx (by linarith only [b2])
  have hp := Real.exp_pos (val x ^ 2)
  have hsx : |Real.exp (val s) - Real.exp (val x ^ 2)| ≤ 1 / 2 ^ 54 * Real.exp (val x ^ 2) := by
    have e : Real.exp (val s) - Real.exp (val x ^ 2) =
        Real.exp (val x ^ 2) * (Real.exp (val s - val x ^ 2) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    rw [e, abs_mul, abs_of_pos hp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    refine (exp_near (se'.trans (by norm_num))).trans ?_
    refine (mul_le_mul_of_nonneg_left se' (by norm_num)).trans (by norm_num)
  have hEx : |val (E s) - Real.exp (val x ^ 2)| ≤ 3 / 2 / 2 ^ 52 * Real.exp (val x ^ 2) := by
    have h1 := abs_sub_le (val (E s)) (Real.exp (val s)) (Real.exp (val x ^ 2))
    have h2 := (abs_le.1 hsx).2
    norm_num at Ee hsx h2 ⊢
    linarith only [h1, h2, Ee, hsx, hp]
  obtain ⟨yf, ye⟩ := last_mul (x := val x) Ef Cf hp (erfc_pos _) (by positivity) (by positivity)
    (by norm_num) (by norm_num) hEx Ce rfl (by norm_num at b1 ⊢; linarith only [b1])
    (by linarith only [b2]) (le_trans (by norm_num) (erfcx_lb (by linarith only [b2])))
  exact ⟨yf, ye.trans (mul_le_mul_of_nonneg_right (by norm_num) (erfcx_pos _).le)⟩

end Mathri.Special.Erfcx
