/-
The checks of the binary32 Fresnel integrals' program against the certified polynomials
(`Mathri.Special.Fresnel.F32.Poly`): `progOK` (the tables hold the cells, whose Horner schemes are within
`2^-46`, and `F² + G² ≤ 0.36²`), `tailOK` (the asymptotic series in `t = 1/x`, which joins the last
cell at `8`) and `smallProgOK` (the paths near `0`).
-/
module

public import Mathri.Special.Fresnel.F32.Poly
public import Mathri.Erf.F32.Fn
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Fresnel

open Mathri.Real Mathri.Erf Mathri.Special.Erfi Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerM_err hornerE)

/-- Horner's scheme on `ws` for `|t| ≤ R`: words, coefficients and error below `2^-46`. -/
def horOK (ws : List ℕ) (R : ℚ) : Bool :=
  ws.all isFinW && decide (ws ≠ []) && (ws.map dq).all (fun q => decide (|q| ≤ 8)) &&
    decide (hornerE R (ws.map dq) ≤ 1 / 2 ^ 46)

theorem horOK_spec {ws : List ℕ} {R : ℚ} (hok : horOK ws R = true) (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2)
    (m : IR.Mode) {t : Binary64} (ht : Fin64 t) (htR : |val t| ≤ R) :
    Fin64 (hornerM m t ws) ∧ |val (hornerM m t ws) - pv (ws.map dq) (val t)| ≤ 1 / 2 ^ 46 := by
  simp only [horOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hfin, hne⟩, h8⟩, hE⟩ := hok
  obtain ⟨hf, he⟩ := hornerM_err m hR hR2 ht htR (forall₂_dq hfin)
    (fun c hc => of_decide_eq_true (List.all_eq_true.1 h8 c hc)) (by simpa using hne)
  rw [hornerR_eq_pv] at he
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at hE'
  exact ⟨hf, he.trans hE'⟩

/-- The program's tables at the cell `i ≥ 7`. -/
def progOK (cells : List FCell) (wC : List (BitVec 64)) (wF wG : List (List (BitVec 64))) (i : ℕ) :
    Bool :=
  let k := BitVec.ofNat 32 (i - 7)
  let f := wF.map fun T => erfTab T k
  let g := wG.map fun T => erfTab T k
  let F := qs (cells.getD i ⟨[], []⟩).f
  let G := qs (cells.getD i ⟨[], []⟩).g
  decide (f.map dq = F) && decide (g.map dq = G) && horOK f (1 / 32) && horOK g (1 / 32) &&
    isFinW (erfTab wC k) && decide (dq (erfTab wC k) = ctr i) &&
    decide (pabs F (1 / 32) ^ 2 + pabs G (1 / 32) ^ 2 ≤ (36 / 100) ^ 2)

/-- `1/π`, nearly. -/
def rq : ℚ := 31830988618379067154 / 10 ^ 20

/-- The asymptotic series: near `1/(πx) - 3/(π³x⁵) + 105/(π⁵x⁹)` and `1/(π²x³) - 15/(π⁴x⁷)`. -/
def tailOK (cells : List FCell) (tf tg : List ℕ) : Bool :=
  let D := padd (tf.map dq) (psmul (-1) [0, rq, 0, 0, 0, -3 * rq ^ 3, 0, 0, 0, 105 * rq ^ 5])
  let D' := padd (tg.map dq) (psmul (-1) [0, 0, 0, rq ^ 2, 0, 0, 0, -15 * rq ^ 4])
  horOK tf (1 / 8) && horOK tg (1 / 8) && decide (pabs D (1 / 8) ≤ 1 / 2 ^ 50) &&
    decide (pabs D' (1 / 8) ≤ 1 / 2 ^ 50) && decide (pabs (pder (tf.map dq)) (1 / 8) ≤ 1) &&
    decide (pabs (pder (tg.map dq)) (1 / 8) ≤ 1) &&
    decide (|evq (tf.map dq) (1 / 8) - evq (qs (cells.getD 127 ⟨[], []⟩).f) (1 / 32)| ≤ 1 / 2 ^ 32) &&
    decide (|evq (tg.map dq) (1 / 8) - evq (qs (cells.getD 127 ⟨[], []⟩).g) (1 / 32)| ≤ 1 / 2 ^ 32)

private theorem rq_spec : |1 / Real.pi - rq| ≤ 1 / 2 ^ 62 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have a : 1 / Real.pi ≤ rq + 1 / 2 ^ 62 := by
    rw [div_le_iff₀ Real.pi_pos]
    have := mul_le_mul_of_nonneg_left h1.le
      (by unfold rq; norm_num : (0 : ℝ) ≤ (rq : ℝ) + 1 / 2 ^ 62)
    refine le_trans ?_ this
    unfold rq; norm_num
  have b : (rq : ℝ) - 1 / 2 ^ 62 ≤ 1 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have := mul_le_mul_of_nonneg_left h2.le
      (by unfold rq; norm_num : (0 : ℝ) ≤ (rq : ℝ) - 1 / 2 ^ 62)
    refine this.trans ?_
    unfold rq; norm_num
  rw [abs_le]; constructor <;> linarith only [a, b]

private theorem rq_pow (n : ℕ) (hn : n ≤ 5) : |(1 / Real.pi) ^ n - (rq : ℝ) ^ n| ≤ 1 / 2 ^ 59 := by
  have h := rq_spec
  have h0 : 0 ≤ 1 / Real.pi := by positivity
  have hq0 : 0 ≤ (rq : ℝ) := by unfold rq; norm_num
  have hq1 : (rq : ℝ) ≤ 1 / 2 := by unfold rq; norm_num
  have hp1 : 1 / Real.pi ≤ 1 := by
    have := (abs_le.1 h).2; have e : (1 : ℝ) / 2 ^ 62 ≤ 1 / 2 := by norm_num
    linarith only [this, e, hq1]
  have key : ∀ k : ℕ, |(1 / Real.pi) ^ k - (rq : ℝ) ^ k| ≤ k * (1 / 2 ^ 62) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (1 / Real.pi) ^ (k + 1) - (rq : ℝ) ^ (k + 1) =
          ((1 / Real.pi) ^ k - (rq : ℝ) ^ k) * (1 / Real.pi) + (rq : ℝ) ^ k * (1 / Real.pi - rq) := by
        ring
      rw [e]
      have a := mul_le_mul ih (by rwa [abs_of_nonneg h0] : |1 / Real.pi| ≤ 1) (abs_nonneg _)
        (by positivity)
      have b := mul_le_mul (by
        rw [abs_of_nonneg (pow_nonneg hq0 k)]
        exact pow_le_one₀ hq0 (hq1.trans (by norm_num)) : |(rq : ℝ) ^ k| ≤ 1) h (abs_nonneg _)
        (by norm_num)
      rw [← abs_mul] at a b
      have := abs_add_le (((1 / Real.pi) ^ k - (rq : ℝ) ^ k) * (1 / Real.pi))
        ((rq : ℝ) ^ k * (1 / Real.pi - rq))
      push_cast
      linarith only [a, b, this]
  refine (key n).trans ?_
  have : (n : ℝ) ≤ 5 := by exact_mod_cast hn
  linarith only [this]

/-- The series as the program's polynomials at `t = 1/x`. -/
theorem tailOK_spec {cells : List FCell} {tf tg : List ℕ} (hok : tailOK cells tf tg = true) {x : ℝ}
    (hx : 8 ≤ x) :
    |pv (tf.map dq) (1 / x) - tF x| ≤ 1 / 2 ^ 48 ∧ |pv (tg.map dq) (1 / x) - tG x| ≤ 1 / 2 ^ 48 := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, o1⟩, o2⟩, -⟩, -⟩, -⟩, -⟩ := hok
  have o1' := (Rat.cast_le (K := ℝ)).2 o1
  have o2' := (Rat.cast_le (K := ℝ)).2 o2
  push_cast at o1' o2'
  have hx0 : 0 < x := by linarith only [hx]
  set t := 1 / x with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hx
  have hta : |t| ≤ ((1 / 8 : ℚ) : ℝ) := by rw [abs_of_nonneg ht0]; push_cast; exact ht1
  have p1 := (abs_pv_le hta _).trans o1'
  have p2 := (abs_pv_le hta _).trans o2'
  simp only [pv_padd, pv_psmul, pv_cons, pv_nil] at p1 p2
  push_cast at p1 p2
  have hpw : ∀ n : ℕ, |t ^ n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (pow_nonneg ht0 n)]; exact pow_le_one₀ ht0 (by linarith only [ht1])
  have q : ∀ n k : ℕ, n ≤ 5 → |((1 / Real.pi) ^ n - (rq : ℝ) ^ n) * t ^ k| ≤ 1 / 2 ^ 59 := fun n k h => by
    rw [abs_mul]
    have := mul_le_mul (rq_pow n h) (hpw k) (abs_nonneg _) (by positivity)
    linarith only [this]
  have eF : tF x = (1 / Real.pi) ^ 1 * t ^ 1 - 3 * ((1 / Real.pi) ^ 3 * t ^ 5) +
      105 * ((1 / Real.pi) ^ 5 * t ^ 9) := by
    unfold tF; rw [ht]; have := Real.pi_pos.ne'; field_simp
  have eG : tG x = (1 / Real.pi) ^ 2 * t ^ 3 - 15 * ((1 / Real.pi) ^ 4 * t ^ 7) := by
    unfold tG; rw [ht]; have := Real.pi_pos.ne'; field_simp
  rw [eF, eG]
  constructor
  · have a := abs_le.1 (q 1 1 (by norm_num))
    have b := abs_le.1 (q 3 5 (by norm_num))
    have c := abs_le.1 (q 5 9 (by norm_num))
    obtain ⟨u, v⟩ := abs_le.1 p1
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, u, v]
  · have a := abs_le.1 (q 2 3 (by norm_num))
    have b := abs_le.1 (q 4 7 (by norm_num))
    obtain ⟨u, v⟩ := abs_le.1 p2
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, u, v]

/-- **From `8` on**, the asymptotic series give both integrals within `1.5·2^-28`. -/
theorem near_tail {cells : List FCell} {tf tg : List ℕ} (hok : tailOK cells tf tg = true)
    (hc : ((List.range 128).all (cellOK cells)) = true) {x : ℝ} (hx : 8 ≤ x) :
    Near tF tG (1 / 2 ^ 28 + 1 / 2 ^ 29) x := by
  obtain ⟨a1, a2⟩ := tailOK_spec hok (le_refl (8 : ℝ))
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, o3⟩, o4⟩ := hok
  have o3' := (Rat.cast_le (K := ℝ)).2 o3
  have o4' := (Rat.cast_le (K := ℝ)).2 o4
  push_cast [evq_eq] at o3' o4'
  have h := near hc 127 (by norm_num) 8 (by norm_num) (by norm_num)
  have e : (8 : ℝ) - ctr 127 = 1 / 32 := by unfold ctr; norm_num
  have h' := h.change (P := tF) (Q := tG) (e₁ := 1 / 2 ^ 32 + 1 / 2 ^ 48)
    (e₂ := 1 / 2 ^ 32 + 1 / 2 ^ 48)
    (by
      unfold cF; rw [e]
      have t := abs_sub_le (tF 8) (pv (tf.map dq) (1 / 8)) (pv (qs (cells.getD 127 ⟨[], []⟩).f) (1 / 32))
      rw [abs_sub_comm] at a1; linarith only [t, a1, o3'])
    (by
      unfold cG; rw [e]
      have t := abs_sub_le (tG 8) (pv (tg.map dq) (1 / 8)) (pv (qs (cells.getD 127 ⟨[], []⟩).g) (1 / 32))
      rw [abs_sub_comm] at a2; linarith only [t, a2, o4'])
  have h2 := h'.tail hx
  exact ⟨h2.1.trans (by norm_num), h2.2.trans (by norm_num)⟩

/-- The paths near `0`. -/
def smallProgOK (c : Bool) (ws : List ℕ) : Bool :=
  smallOK c (ws.map dq) && horOK ws (81 / 256) && decide (pabs (pder (ws.map dq)) (81 / 256) ≤ 1) &&
    decide (pabs (ws.map dq) (81 / 256) ≤ 2)

end Mathri.Special.Fresnel
