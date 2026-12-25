/-
**`softmax2f` is faithful** (`sm2Fn_spec`), around any binary64 `exp` within 2 ulp.

With `D = y - x` the result is `s = 1/(1 + e^D)`. The program's `c` is `D` within `2^-44`, or both
are beyond `±199`, where `s` moves by less than `2^-199` (`sg_clamp`); `exp`, the sum and the
quotient add less than `2^-48` relative (`sm2_div`). So `|z - s| ≤ 2^-26·s + 2^-152`, and `rnd`
rounds within one ulp (`Mathri.F32.rnd_close`).
-/
module

public import Mathri.Special.Softmax2.F32.Fn
public import Mathri.Exp.Spec
import Mathri.Special.F32.RoundClose
import Mathri.F32.Bits
import Mathri.Special.F64.UlpRel
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Softmax2.F32

open Mathri.F64 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1/(1 + e^t)`. -/
private noncomputable def sg (t : ℝ) : ℝ := 1 / (1 + Real.exp t)

private theorem sg_eq (x y : ℝ) : value x y = sg (y - x) := by
  unfold value sg
  have := Real.exp_pos x
  have := Real.exp_pos y
  rw [Real.exp_sub]; field_simp

private theorem sg_pos (t : ℝ) : 0 < sg t := by unfold sg; positivity
private theorem sg_le (t : ℝ) : sg t ≤ 1 := by
  unfold sg
  rw [div_le_one (by positivity)]; linarith only [Real.exp_pos t]

private theorem exp_neg199 : Real.exp (-199) ≤ 1 / 2 ^ 199 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
  have h : ∀ n : ℕ, Real.exp (-(n : ℝ)) ≤ 1 / 2 ^ n := fun n => by
    have := pow_le_pow_left₀ (by norm_num) h2 n
    rw [← Real.exp_nat_mul, mul_one] at this
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) this
  exact h 199

private theorem exp_range {t : ℝ} (h : |t| ≤ 200) :
    (1 : ℝ) / 2 ^ 400 ≤ Real.exp t ∧ Real.exp t ≤ 2 ^ 400 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h4 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith only [this]
  have h3 : Real.exp 200 ≤ 2 ^ 400 := by
    have h : ∀ n : ℕ, Real.exp (n : ℝ) ≤ 2 ^ (2 * n) := fun n => by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le h4 n
      rw [← Real.exp_nat_mul, mul_one] at this
      rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact h 200
  refine ⟨?_, (Real.exp_le_exp.2 h2).trans h3⟩
  refine le_trans ?_ (Real.exp_le_exp.2 h1)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) h3

/-- `sg` at two near points, or at two points beyond the same clamp. -/
private theorem sg_clamp {c D : ℝ}
    (h : |c - D| ≤ 1 / 2 ^ 44 ∨ (199 ≤ c ∧ 199 ≤ D) ∨ (c ≤ -199 ∧ D ≤ -199)) :
    |sg c - sg D| ≤ 1 / 2 ^ 43 * sg D + 1 / 2 ^ 199 := by
  have pc := Real.exp_pos c
  have pD := Real.exp_pos D
  have sD := sg_pos D
  have sc := sg_pos c
  have b0 : (0 : ℝ) ≤ 1 / 2 ^ 199 := by positivity
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : sg c - sg D = (Real.exp (D - c) - 1) * (Real.exp c * sg c) * sg D := by
      unfold sg; rw [Real.exp_sub]; field_simp; ring
    have h' : |D - c| ≤ 1 / 2 ^ 44 := by rwa [abs_sub_comm] at h
    have k1 := Real.abs_exp_sub_one_le (x := D - c) (h'.trans (by norm_num))
    have k2 : |Real.exp (D - c) - 1| ≤ 1 / 2 ^ 43 := by
      refine k1.trans ?_
      rw [show (1 : ℝ) / 2 ^ 43 = 2 * (1 / 2 ^ 44) by norm_num]; linarith only [h']
    have k3 : Real.exp c * sg c ≤ 1 := by
      unfold sg; rw [mul_one_div, div_le_one (by positivity)]; linarith only [pc]
    have k4 : 0 ≤ Real.exp c * sg c := by positivity
    rw [e, abs_mul, abs_mul, abs_of_nonneg k4, abs_of_pos sD]
    have : |Real.exp (D - c) - 1| * (Real.exp c * sg c) ≤ 1 / 2 ^ 43 * 1 :=
      mul_le_mul k2 k3 k4 (by positivity)
    have := mul_le_mul_of_nonneg_right this sD.le
    linarith only [this, b0]
  · have k : ∀ t : ℝ, 199 ≤ t → sg t ≤ 1 / 2 ^ 199 := fun t ht => by
      refine le_trans ?_ exp_neg199
      have : sg t ≤ 1 / Real.exp t := by
        unfold sg; exact one_div_le_one_div_of_le (Real.exp_pos t) (by linarith only)
      refine this.trans ?_
      rw [one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith only [ht])
    have a := k c h1
    have b := k D h2
    have : 0 ≤ 1 / 2 ^ 43 * sg D := by positivity
    rw [abs_le]; constructor <;> linarith only [a, b, sc, sD, this]
  · have k : ∀ t : ℝ, t ≤ -199 → 1 - 1 / 2 ^ 199 ≤ sg t := fun t ht => by
      have h1 := (Real.exp_le_exp.2 ht).trans exp_neg199
      have h0 := Real.exp_pos t
      unfold sg
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [h1, h0, b0]
    have a := k c h1
    have b := k D h2
    have a1 := sg_le c
    have b1 := sg_le D
    have : 0 ≤ 1 / 2 ^ 43 * sg D := by positivity
    rw [abs_le]; constructor <;> linarith only [a, b, a1, b1, this]

/-- The clamp. -/
private theorem clamp_spec {d : Binary64} {D : ℝ} (fd : Fin64 d)
    (hd : |val d - D| ≤ 1 / 2 ^ 53 * |D| + 1 / 2 ^ 1000) :
    Fin64 (clamp d) ∧ |val (clamp d)| ≤ 200 ∧
      (|val (clamp d) - D| ≤ 1 / 2 ^ 44 ∨ (199 ≤ val (clamp d) ∧ 199 ≤ D) ∨
        (val (clamp d) ≤ -199 ∧ D ≤ -199)) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := w200) (q := 200) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wm200) (q := -200) (by decide +kernel)
  push_cast at v1 v2
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  replace hd : |val d - D| ≤ 1 / 2 ^ 53 * |D| + 1 / 2 ^ 60 := hd.trans (by linarith only [t])
  obtain ⟨g1, g2⟩ := abs_le.1 hd
  unfold clamp
  by_cases h1 : d64 w200 < d
  · have h1' := (lt_iff f1 fd).1 h1
    have v1' : val (d64 w200) = 200 := v1
    have h2 : ¬ d64 w200 < d64 wm200 := fun h => by
      have := (lt_iff f1 f2).1 h
      rw [v1', show val (d64 wm200) = -200 from v2] at this; norm_num at this
    simp only [h1, h2, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
    rw [v1'] at h1' ⊢
    refine ⟨f1, by norm_num, .inr (.inl ⟨by norm_num, ?_⟩)⟩
    rcases abs_cases D with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at g2 <;> linarith only [g2, h1']
  · have h1' : val d ≤ 200 := by
      have := not_lt.1 (fun h => h1 ((lt_iff f1 fd).2 h)); rwa [show val (d64 w200) = 200 from v1] at this
    simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    have v2' : val (d64 wm200) = -200 := v2
    by_cases h2 : d < d64 wm200
    · have h2' := (lt_iff fd f2).1 h2
      simp only [h2, decide_true, ite_true]
      rw [v2'] at h2' ⊢
      refine ⟨f2, by norm_num, .inr (.inr ⟨by norm_num, ?_⟩)⟩
      rcases abs_cases D with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at g1 <;> linarith only [g1, h2']
    · have h2' : -200 ≤ val d := by
        have := not_lt.1 (fun h => h2 ((lt_iff fd f2).2 h)); rwa [v2'] at this
      simp only [h2, decide_false, Bool.false_eq_true, ite_false]
      have hD : |D| ≤ 201 := by
        rw [abs_le]
        rcases abs_cases D with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] at g1 g2 <;>
          constructor <;> linarith only [g1, g2, h1', h2']
      refine ⟨fd, abs_le.2 ⟨h2', h1'⟩, .inl (hd.trans ?_)⟩
      have : (1 : ℝ) / 2 ^ 53 * 201 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 44 := by norm_num
      linarith only [this, hD]

/-- `exp`, the sum and the quotient. -/
private theorem sm2_div {e : Binary64 → Binary64} (he : ExpSpec64 e 1) {c : Binary64}
    (fc : Fin64 c) (hc : |val c| ≤ 200) :
    Fin64 (d64 wOne64 / (d64 wOne64 + e c)) ∧
      |val (d64 wOne64 / (d64 wOne64 + e c)) - sg (val c)| ≤ 1 / 2 ^ 48 * sg (val c) + 1 / 2 ^ 200 := by
  obtain ⟨r1, r2⟩ := exp_range hc
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  obtain ⟨fe, ve⟩ := he.1 c fc (by linarith only [(abs_le.1 hc).2, hL])
  have p := Real.exp_pos (val c)
  have hu := ulp_le_rel_mul (v := Real.exp (val c)) (by
    rw [abs_of_pos p]
    refine le_trans ?_ r1
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num [zpow_neg]]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [abs_of_pos p] at hu
  rw [zpow_one] at ve
  set E := val (e c)
  unfold sg
  set T := Real.exp (val c)
  have ve' : |E - T| ≤ 1 / 2 ^ 51 * T := by
    refine ve.trans ?_
    rw [show (1 : ℝ) / 2 ^ 51 = 2 * (1 / 2 ^ 52) by norm_num]; linarith only [hu]
  obtain ⟨a1, a2⟩ := abs_le.1 ve'
  have hE0 : 0 < E := by nlinarith only [a1, p]
  have hE1 : E ≤ 2 ^ 401 := by
    rw [show (2 : ℝ) ^ 401 = 2 * 2 ^ 400 by rw [pow_succ]; ring]; linarith only [a2, r2, p]
  have big : 1 + E ≤ 2 ^ 1000 := by
    have h1 : (2 : ℝ) ^ 402 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ 402 = 2 * 2 ^ 401 := by rw [pow_succ]; ring
    have h3 : (1 : ℝ) ≤ 2 ^ 401 := one_le_pow₀ (by norm_num)
    linarith only [h1, h2, h3, hE1]
  obtain ⟨fS, -, hS⟩ := op_add f1 fe (by rw [v1, abs_of_pos (by linarith only [hE0])]; exact big)
  rw [v1, abs_of_pos (by linarith only [hE0] : 0 < 1 + E)] at hS
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set s := d64 wOne64 + e c
  have hS' : |val s - (1 + T)| ≤ 1 / 2 ^ 50 * (1 + T) := by
    obtain ⟨b1, b2⟩ := abs_le.1 hS
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, t, p]
  obtain ⟨c1, c2⟩ := abs_le.1 hS'
  have hT : 0 < 1 + T := by linarith only [p]
  have hs2 : (1 + T) / 2 ≤ val s := by linarith only [c1, p]
  have hs0 : 0 < val s := by linarith only [hs2, p]
  have hs1 : 1 / 2 ≤ val s := by linarith only [hs2, p]
  have hq1 : 1 / val s ≤ 2 * (1 / (1 + T)) := by
    rw [mul_one_div, div_le_div_iff₀ hs0 hT]; linarith only [hs2]
  have hq0 : 0 < 1 / val s := by positivity
  have hT1 : 1 / (1 + T) ≤ 1 := by rw [div_le_one hT]; linarith only [p]
  have hbig : |val (d64 wOne64) / val s| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_pos hq0]
    refine le_trans (b := 2) (by linarith only [hq1, hT1]) ?_
    exact le_trans (by norm_num) two64_le
  have fz := div_fin f1 fS hs0.ne' hbig
  have vz := div_val fS fz
  refine ⟨fz, ?_⟩
  rw [vz, v1]
  have r := rn_err (1 / val s)
  rw [abs_of_pos hq0] at r
  have d : |1 / val s - 1 / (1 + T)| ≤ 1 / 2 ^ 49 * (1 / (1 + T)) := by
    have e : 1 / val s - 1 / (1 + T) = (1 + T - val s) * (1 / (1 + T)) * (1 / val s) := by
      field_simp
    have h0 : 0 < 1 / (1 + T) := by positivity
    rw [e, abs_mul, abs_mul, abs_of_pos hq0, abs_of_pos h0, abs_sub_comm]
    calc |val s - (1 + T)| * (1 / (1 + T)) * (1 / val s)
        ≤ 1 / 2 ^ 50 * (1 + T) * (1 / (1 + T)) * (1 / val s) := by gcongr
      _ = 1 / 2 ^ 50 * (1 / val s) := by field_simp
      _ ≤ 1 / 2 ^ 50 * (2 * (1 / (1 + T))) := by gcongr
      _ = 1 / 2 ^ 49 * (1 / (1 + T)) := by ring
  have tri := abs_sub_le (Model.roundAt fmt (1 / val s)) (1 / val s) (1 / (1 + T))
  have h0 : 0 < 1 / (1 + T) := by positivity
  generalize 1 / (1 + T) = q at *
  generalize 1 / val s = w at *
  generalize (1 : ℝ) / 2 ^ 200 = η' at *
  linarith only [tri, r, d, hq1, h0]

/-- **`softmax2f` is faithful**, around a binary64 `exp` within 2 ulp. -/
theorem sm2Fn_spec (sfx : String) (exp : IR.Fn1D) (he : ExpSpec64 exp.run 1) (name : String) :
    Softmax2Spec32 (sm2Fn sfx exp name).run 0 := by
  have hr : (sm2Fn sfx exp name).run = sm2Shell (fun x y => rndF (sm2Z exp.run x y)) :=
    funext₂ fun x y => sm2Fn_run sfx exp name x y
  rw [hr]
  refine ⟨fun x y fx fy => ?_, sm2Shell_ends _⟩
  rw [sm2Shell_fin _ fx fy]
  obtain ⟨gx, wx⟩ := ext_spec fx
  obtain ⟨gy, wy⟩ := ext_spec fy
  have bx := (F32.abs_val_lt x fx).le
  have by' := (F32.abs_val_lt y fy).le
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 from zpow_natCast 2 128] at bx by'
  obtain ⟨fd, -, hd⟩ := op_sub gy gx (by
    rw [wx, wy]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg]
    have : (2 : ℝ) ^ 128 + 2 ^ 128 ≤ 2 ^ 1000 := by
      rw [← two_mul, ← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [bx, by', this])
  rw [wx, wy] at hd
  obtain ⟨fc, hc, hcD⟩ := clamp_spec fd hd
  obtain ⟨fz, hz⟩ := sm2_div he fc hc
  have hcl := sg_clamp hcD
  rw [sg_eq]
  set D := F32.val y - F32.val x
  have sD := sg_pos D
  have sc := sg_pos (val (clamp (extF y - extF x)))
  have sc1 := sg_le (val (clamp (extF y - extF x)))
  have e1 : (1 : ℝ) / 2 ^ 199 + 1 / 2 ^ 199 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 152 := by norm_num
  have hz' : |val (sm2Z exp.run x y) - sg D| ≤ 1 / 2 ^ 26 * |sg D| + 1 / 2 ^ 152 := by
    unfold sm2Z
    rw [abs_of_pos sD]
    have tri := abs_sub_le (val (d64 wOne64 / (d64 wOne64 + exp.run (clamp (extF y - extF x)))))
      (sg (val (clamp (extF y - extF x)))) (sg D)
    have := (abs_le.1 hcl).2
    have ha : (0 : ℝ) ≤ 1 / 2 ^ 199 := by positivity
    generalize (1 : ℝ) / 2 ^ 199 = a at *
    generalize (1 : ℝ) / 2 ^ 200 = b at *
    generalize (1 : ℝ) / 2 ^ 152 = c at *
    linarith only [tri, hz, hcl, this, sD, e1, ha]
  refine F32.rnd_close fz ?_ hz'
  have h1 := sg_le D
  have := abs_le.1 hz'
  rw [abs_of_pos sD] at this
  have e2 : (1 : ℝ) / 2 ^ 152 ≤ 1 := by norm_num
  rw [show (2 : ℝ) ^ (127 : ℤ) = 170141183460469231731687303715884105728 by norm_num, abs_le]
  constructor <;> linarith only [this.1, this.2, h1, sD, e2]

end Mathri.Special.Softmax2.F32
