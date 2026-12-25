/-
The main path of `logaddexpf`: `R = M + log1p(exp(m - M))` is `s = log(e^M + e^m)` within
`2^-42·(|s| + |M|) + 2^-190`, and at least `M` (`fast_spec`), around a binary64 `exp` within 2 ulp
and a binary64 `log1p` within 1.
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Fn
public import Mathri.Exp.Spec
public import Mathri.Log1p.Spec
import Mathri.Special.Logaddexp.F32.P0.Real
import Mathri.Special.F64.UlpRel
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 Mathri.Exp Mathri.Log1p FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem t1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 250 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `m - M` from below. -/
private theorem lower_spec {d : Binary64} {D : ℝ} (fd : Fin64 d) (hD : D ≤ 0)
    (hd : |val d - D| ≤ 1 / 2 ^ 53 * |D| + 1 / 2 ^ 1000) :
    ∃ c : Binary64, c = (if decide (d < d64 wm200) then d64 wm200 else d) ∧ Fin64 c ∧
      -200 ≤ val c ∧ val c ≤ 1 / 2 ^ 250 ∧
      (|val c - D| ≤ 1 / 2 ^ 45 ∨ (val c ≤ -199 ∧ D ≤ -199)) := by
  obtain ⟨f2, v2⟩ := of_decodes (w := wm200) (q := -200) (by decide +kernel)
  push_cast at v2
  replace hd : |val d - D| ≤ 1 / 2 ^ 53 * |D| + 1 / 2 ^ 250 := hd.trans (by linarith only [t1000])
  have t : (0 : ℝ) < 1 / 2 ^ 250 := by positivity
  have t' : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [abs_of_nonpos hD] at hd
  generalize (1 : ℝ) / 2 ^ 250 = η' at *
  obtain ⟨g1, g2⟩ := abs_le.1 hd
  refine ⟨_, rfl, ?_⟩
  by_cases h2 : d < d64 wm200
  · have h2' := (lt_iff fd f2).1 h2
    rw [ite_eq_left (decide_eq_true h2)]
    rw [show val (d64 wm200) = -200 from v2] at h2' ⊢
    exact ⟨f2, by norm_num, by linarith only [t], .inr ⟨by norm_num, by linarith only [g1, h2', t']⟩⟩
  · have h2' : -200 ≤ val d := by
      have := not_lt.1 (fun h => h2 ((lt_iff fd f2).2 h))
      rwa [show val (d64 wm200) = -200 from v2] at this
    rw [ite_eq_right (fun h => h2 (of_decide_eq_true h))]
    exact ⟨fd, h2', by linarith only [g2, hD], .inl (hd.trans (by linarith only [g2, h2', t', hD]))⟩

private theorem log_lip {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| := by
  have k : ∀ a b : ℝ, 0 < a → 0 < b → Real.log (1 + a) - Real.log (1 + b) ≤ |a - b| := by
    intro a b ha hb
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    have h1 := le_abs_self (a - b)
    have h2 := mul_nonneg (abs_nonneg (a - b)) hb.le
    linarith only [h1, h2]
  rw [abs_le]
  have h1 := k a b ha hb
  have h2 := k b a hb ha
  rw [abs_sub_comm] at h2
  constructor <;> linarith only [h1, h2]

/-- `log1p(exp(c))` against `ℓ = log(1 + e^D)`. -/
private theorem soft_spec {e l : Binary64 → Binary64} (he : ExpSpec64 e 1) (hl : Log1pSpec64 l 0)
    {c : Binary64} {D : ℝ} (hD : D ≤ 0) (fc : Fin64 c) (c1 : -200 ≤ val c) (c2 : val c ≤ 1 / 2 ^ 250)
    (h : |val c - D| ≤ 1 / 2 ^ 45 ∨ (val c ≤ -199 ∧ D ≤ -199)) :
    Fin64 (l (e c)) ∧ 0 < val (l (e c)) ∧
      |val (l (e c)) - Real.log (1 + Real.exp D)| ≤
        Real.log (1 + Real.exp D) / 2 ^ 43 + 1 / 2 ^ 197 := by
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have t1 : (1 : ℝ) / 2 ^ 250 ≤ 1 / 2 := by
    rw [show (2 : ℝ) = 2 ^ 1 by norm_num, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have c3 : val c ≤ 1 / 2 := c2.trans t1
  obtain ⟨fe, ve⟩ := he.1 c fc (by linarith only [c3, hL])
  have pT := Real.exp_pos (val c)
  have pF := Real.exp_pos D
  have hT1 : Real.exp (val c) ≤ 2 := by
    have h1 := Real.abs_exp_sub_one_le (x := 1 / 2) (by norm_num [abs_le])
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    have h2 := Real.exp_le_exp.2 c3
    linarith only [h1, h2, le_abs_self (Real.exp (1 / 2) - 1)]
  have hTlo : (1 : ℝ) / 2 ^ 400 ≤ Real.exp (val c) := by
    have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
    have h : ∀ n : ℕ, 1 / 2 ^ (2 * n) ≤ Real.exp (-(n : ℝ)) := fun n => by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le h4 n
      rw [← Real.exp_nat_mul, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul] at this
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) this
    exact (h 200).trans (Real.exp_le_exp.2 c1)
  have m1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 400 / 4 := by
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; rfl,
      show (4 : ℝ) = 2 ^ 2 by norm_num, div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hF1 : Real.exp D ≤ 1 := Real.exp_le_one_iff.2 hD
  -- `e^c` against `e^D`
  have hTF : |Real.exp (val c) - Real.exp D| ≤ Real.exp D / 2 ^ 44 + 1 / 2 ^ 199 := by
    rcases h with h | ⟨h1, h2⟩
    · have k1 := Real.abs_exp_sub_one_le (h.trans (by norm_num))
      have e1 : Real.exp (val c) - Real.exp D = Real.exp D * (Real.exp (val c - D) - 1) := by
        rw [Real.exp_sub]; field_simp
      rw [e1, abs_mul, abs_of_pos pF]
      have k2 : |Real.exp (val c - D) - 1| ≤ 1 / 2 ^ 44 := by
        refine k1.trans ?_
        rw [show (1 : ℝ) / 2 ^ 44 = 2 * (1 / 2 ^ 45) by norm_num]; linarith only [h]
      have := mul_le_mul_of_nonneg_left k2 pF.le
      have t : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
      linarith only [this, t]
    · have k1 := (Real.exp_le_exp.2 h1).trans (exp_neg_nat_le 199)
      have k2 := (Real.exp_le_exp.2 h2).trans (exp_neg_nat_le 199)
      have : 0 < Real.exp D / 2 ^ 44 := by positivity
      rw [abs_le]; constructor <;> linarith only [k1, k2, pT, pF, this]
  have hu := ulp_le_rel_mul (v := Real.exp (val c)) (by
    rw [abs_of_pos pT]
    have : (0 : ℝ) < 1 / 2 ^ 400 := by positivity
    exact m1000.trans (by linarith only [hTlo, this]))
  rw [abs_of_pos pT] at hu
  rw [zpow_one] at ve
  generalize e c = E at fe ve ⊢
  set T := Real.exp (val c)
  set F := Real.exp D
  obtain ⟨a1, a2⟩ := abs_le.1 (ve.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
  have hE0 : T / 2 ≤ val E := by linarith only [a1, pT]
  have hE1 : val E ≤ 3 := by linarith only [a2, hT1, pT]
  have pE : 0 < val E := by linarith only [hE0, pT]
  obtain ⟨fl, vl⟩ := hl.1 E fe (by linarith only [pE])
  -- `log(1 + E)`
  have lo : ∀ x : ℝ, 0 < x → x ≤ 3 → x / 3 ≤ Real.log (1 + x) := fun x hx hx3 => by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx.le)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hx, hx3, mul_nonneg hx.le (sub_nonneg.2 hx3)]
  have hi : Real.log (1 + val E) ≤ val E := by
    have := Real.log_le_sub_one_of_pos (by linarith only [pE] : 0 < 1 + val E)
    linarith only [this]
  have g1 := lo _ pE hE1
  have pl : 0 < Real.log (1 + val E) := by linarith only [g1, pE]
  have hu2 := ulp_le_rel_mul (v := Real.log (1 + val E)) (by
    rw [abs_of_pos pl]
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 400 / 8 := by
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by rw [zpow_neg, one_div]; rfl,
        show (8 : ℝ) = 2 ^ 3 by norm_num, div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h0 : (0 : ℝ) < 1 / 2 ^ 400 := by positivity
    exact this.trans (by linarith only [hTlo, g1, hE0, h0]))
  rw [abs_of_pos pl] at hu2
  rw [zpow_zero, one_mul] at vl
  have vl' := vl.trans hu2
  obtain ⟨b1, b2⟩ := abs_le.1 vl'
  refine ⟨fl, by linarith only [b1, pl], ?_⟩
  have g2 := log_lip pE pF
  have g3 := lo F pF (by linarith only [hF1])
  have g3' : F * (2 / 3) ≤ Real.log (1 + F) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg pF.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [pF, hF1, mul_nonneg pF.le (sub_nonneg.2 hF1)]
  have g4 : |val E - F| ≤ F * (102 / 100) / 2 ^ 44 + 1 / 2 ^ 198 := by
    obtain ⟨k1, k2⟩ := abs_le.1 hTF
    have t : (1 : ℝ) / 2 ^ 198 = 2 * (1 / 2 ^ 199) := by norm_num
    have t' : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
    rw [t]
    generalize (1 : ℝ) / 2 ^ 199 = w at *
    rw [abs_le]; constructor <;> linarith only [a1, a2, k1, k2, pT, pF, t']
  obtain ⟨k1, k2⟩ := abs_le.1 g4
  have t : (1 : ℝ) / 2 ^ 197 = 2 * (1 / 2 ^ 198) := by norm_num
  have t' : (0 : ℝ) < 1 / 2 ^ 198 := by positivity
  have tri := abs_sub_le (val (l E)) (Real.log (1 + val E)) (Real.log (1 + F))
  rw [t]
  generalize (1 : ℝ) / 2 ^ 198 = w at *
  linarith only [tri, vl', g2, g4, hi, k2, g3', pF, t']

/-- **The main path.** -/
theorem fast_spec {e l : Binary64 → Binary64} (he : ExpSpec64 e 1) (hl : Log1pSpec64 l 0)
    {M m : Binary64} (fM : Fin64 M) (fm : Fin64 m) (bM : |val M| ≤ 2 ^ 128) (bm : |val m| ≤ 2 ^ 128)
    (hm : val m ≤ val M) :
    Fin64 (fast e l M m) ∧ val M ≤ val (fast e l M m) ∧
      |val (fast e l M m) - value (val M) (val m)| ≤
        (|value (val M) (val m)| + |val M|) / 2 ^ 42 + 1 / 2 ^ 190 := by
  have b129 : (2 : ℝ) ^ 128 + 2 ^ 128 ≤ 2 ^ 1000 := by
    rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fd, -, hd⟩ := op_sub fm fM (by
    have := abs_sub_le (val m) 0 (val M)
    rw [sub_zero, zero_sub, abs_neg] at this
    linarith only [this, bM, bm, b129])
  obtain ⟨c, hc, fc, c1, c2, hcD⟩ := lower_spec fd (sub_nonpos.2 hm) hd
  obtain ⟨fL, pL, hL⟩ := soft_spec he hl (sub_nonpos.2 hm) fc c1 c2 hcD
  have hs : value (val M) (val m) = val M + Real.log (1 + Real.exp (val m - val M)) := by
    unfold value
    have := Real.exp_pos (val M)
    rw [Real.exp_sub, show Real.exp (val M) + Real.exp (val m) =
      Real.exp (val M) * (1 + Real.exp (val m) / Real.exp (val M)) by field_simp,
      Real.log_mul this.ne' (by positivity), Real.log_exp]
  have hℓ1 : Real.log (1 + Real.exp (val m - val M)) ≤ 1 := by
    have h1 := Real.exp_le_one_iff.2 (sub_nonpos.2 hm)
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (val m - val M))
    linarith only [this, h1]
  have hℓ0 : 0 ≤ Real.log (1 + Real.exp (val m - val M)) :=
    Real.log_nonneg (by linarith only [Real.exp_pos (val m - val M)])
  rw [show fast e l M m = M + l (e c) by rw [hc]; rfl, hs]
  set ℓ := Real.log (1 + Real.exp (val m - val M))
  have t1 : (1 : ℝ) / 2 ^ 197 ≤ 1 / 2 ^ 190 / 100 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 190 / 100 := by
    refine t1000.trans (by norm_num)
  have t0 : (0 : ℝ) < 1 / 2 ^ 190 := by positivity
  have t3 : (1 : ℝ) / 2 ^ 190 ≤ 1 := by norm_num
  have hL1 : |val M + val (l (e c))| ≤ 2 ^ 1000 := by
    have h1 := abs_add_le (val M) (val (l (e c)))
    rw [abs_of_pos pL] at h1
    have h2 := (abs_le.1 hL).2
    have : (1 : ℝ) ≤ 2 ^ 126 := one_le_pow₀ (by norm_num)
    have e : (2 : ℝ) ^ 128 = 4 * 2 ^ 126 := by norm_num
    rw [e] at b129 bM
    linarith only [h1, h2, hℓ1, hℓ0, t1, t3, bM, b129, this]
  obtain ⟨fR, vR, hR⟩ := op_add fM fL hL1
  refine ⟨fR, ?_, ?_⟩
  · rw [vR]; exact rn_ge (onGrid_val fM) (by linarith only [pL])
  · generalize (1 : ℝ) / 2 ^ 1000 = η' at *
    generalize (1 : ℝ) / 2 ^ 197 = η'' at *
    generalize (1 : ℝ) / 2 ^ 190 = w at *
    obtain ⟨g1, g2⟩ := abs_le.1 hL
    have h1 : |val M + val (l (e c))| ≤ |val M + ℓ| + (ℓ / 2 ^ 43 + η'') := by
      have := abs_add_le (val M + ℓ) (val (l (e c)) - ℓ)
      rw [show val M + ℓ + (val (l (e c)) - ℓ) = val M + val (l (e c)) by ring] at this
      linarith only [this, hL]
    have h2 : ℓ ≤ |val M + ℓ| + |val M| := by
      linarith only [le_abs_self (val M + ℓ), neg_abs_le (val M)]
    have h3 := abs_nonneg (val M + ℓ)
    have h4 := abs_nonneg (val M)
    have tri := abs_sub_le (val (M + l (e c))) (val M + val (l (e c))) (val M + ℓ)
    rw [show val M + val (l (e c)) - (val M + ℓ) = val (l (e c)) - ℓ by ring] at tri
    linarith only [tri, hR, h1, h2, h3, h4, hL, t1, t2, t0]

end Mathri.Special.Logaddexp.F32
