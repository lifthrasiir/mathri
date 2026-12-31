/-
**The last step** (`step_ok`): where the program's test `|u|·scale < 2^-12` passes, a residual within `ρ·2^-53 |g|` of the true one gives the root
within 4 ulp.
-/
module

public import Mathri.Special.GammaIncInv.F64.StepR
public import Mathri.Special.GammaIncInv.F64.StepF
import Mathri.F64.Exact
import Mathri.F64.Sqrt
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc.F64 (bnd)

theorem absD_val {x : Binary64} (h : Fin64 x) : Fin64 (absD x) ∧ val (absD x) = |val x| := by
  have e : absD x = ExecFloat.Binary.abs x := by
    have h1 := sp64_absW x
    unfold absW at h1
    unfold absD
    rw [h1, ← toNatBits_abs64, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]; exact ⟨abs_fin h, val_abs h⟩

/-- The program's step in the parts whose errors are known. -/
theorem stepT_eq (a x R g : Binary64) :
    let u := R / g
    let h := (a - x) - g
    let r3 := h * h + ((-x) - g * h)
    let r4 := ((d64 4611686018427387904 * h) * ((-x) - g * h) - x) + (h * r3 - g * r3)
    let m3 := if decide (absD g < absD h) = true then absD h else absD g
    let m4 := ExecFloat.Binary.sqrt (x + d64 4607182418800017408)
    stepT a x R g = (x + x * emT (polT u h r3 r4), absD u * (if decide (m3 < m4) = true then m4 else m3), ()) := rfl

theorem rnd_mono_le {z : ℝ} {c : ℝ} (hc : OnGrid c) (h : Model.roundAt fmt z < c) : z < c := by
  by_contra k
  have := Model.roundAt_mono fmt (not_lt.1 k)
  rw [roundAt_of_onGrid hc] at this
  exact absurd h (not_lt.2 this)

private theorem c12 : Fin64 (d64 4553139223271571456) ∧ val (d64 4553139223271571456) = 1 / 2 ^ 12 := by
  have := of_decodes (w := 4553139223271571456) (q := 1 / 2 ^ 12) (by decide +kernel); push_cast at this; exact this
private theorem c1 : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this

/-- The larger of two. -/
theorem max_val {p q : Binary64} (fp : Fin64 p) (fq : Fin64 q) :
    Fin64 (if decide (p < q) = true then q else p) ∧ val (if decide (p < q) = true then q else p) = max (val p) (val q) := by
  by_cases h : p < q
  · rw [ite_eq_left (decide_eq_true h)]; exact ⟨fq, (max_eq_right ((lt_iff fp fq).1 h).le).symm⟩
  · rw [ite_eq_right (by rwa [decide_eq_true_iff])]; exact ⟨fp, (max_eq_left (not_lt.1 fun k => h ((lt_iff fp fq).2 k))).symm⟩

/-- What the test says. -/
theorem scale_ok {a x R g : Binary64} {G : ℝ} (fx : Fin64 x) (fg : Fin64 g) (fu : Fin64 (R / g)) (x0 : 0 < val x) (S2 : scS (val a) (val x) G ≤ 2 ^ 100)
    (hu : |val (R / g)| ≤ 2 ^ 850) (eg : |val g - G| ≤ 1 / 2 ^ 46 * scS (val a) (val x) G)
    (wh : Wt (scS (val a) (val x) G) 1 (1 / 2 ^ 45) ((a - x) - g) (val a - val x - G))
    (hk : (stepT a x R g).2.1 < d64 4553139223271571456) : |val (R / g)| * scS (val a) (val x) G ≤ 1 / 4000 := by
  obtain ⟨S1, s1, s2, s3⟩ := scS_spec (a := val a) (G := G) x0
  rw [stepT_eq] at hk
  dsimp only at hk
  set S := scS (val a) (val x) G with hS
  have S0 : 0 < S := by linarith only [S1]
  obtain ⟨fg', vg⟩ := absD_val fg
  obtain ⟨fh', vh⟩ := absD_val wh.fin
  obtain ⟨fu', vu⟩ := absD_val fu
  obtain ⟨f3, v3⟩ := max_val fg' fh'
  generalize hm3 : (if decide (absD g < absD (a - x - g)) = true then absD (a - x - g) else absD g) = m3 at *
  have x2 : val x ≤ 2 ^ 200 := by
    have : S ^ 2 ≤ 2 ^ 200 := (pow_le_pow_left₀ S0.le S2 2).trans (le_of_eq (by rw [← pow_mul]))
    linarith only [this, s3]
  -- √(x + 1)
  have P : (2 : ℝ) ^ 200 + 1 ≤ 2 ^ 1000 := by
    have : (2 : ℝ) ^ 200 * 2 ≤ 2 ^ 1000 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have q : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
    linarith only [this, q]
  obtain ⟨fp, ep⟩ := addN fx c1.1 (ex := 0) (ey := 0) (X := val x) (Y := 1) (A := val x + 1) (by simp) (by rw [c1.2]; simp) (by rw [abs_of_pos (by linarith only [x0])])
    (by linarith only [P, x2])
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨f4, e4⟩ := sqrtN (X := val x + 1) (η := 1 / 2 ^ 52) fp (ep.trans (by linarith only [tiny, x0])) (by positivity) (by norm_num)
    (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (by linarith only [x0] : (1 : ℝ) ≤ val x + 1))
  set m4 := ExecFloat.Binary.sqrt (x + d64 4607182418800017408) with hm4
  obtain ⟨f5, v5⟩ := max_val f3 f4
  generalize hm : (if decide (m3 < m4) = true then m4 else m3) = m at *
  have q0 := Real.sqrt_nonneg (val x + 1)
  have qS : √(val x + 1) ≤ S := le_max_right _ _
  -- the computed scale against the true one
  have b1 : val m ≥ S * (1 - 1 / 2 ^ 44) := by
    have c1 : val m ≥ |val g| := by rw [v5, v3, vg]; exact (le_max_left _ _).trans (le_max_left _ _)
    have c2 : val m ≥ |val (a - x - g)| := by rw [v5, v3, vh]; exact (le_max_right _ _).trans (le_max_left _ _)
    have c3 : val m ≥ val m4 := by rw [v5]; exact le_max_right _ _
    have d1 := abs_sub_abs_le_abs_sub G (val g)
    have d2 := abs_sub_abs_le_abs_sub (val a - val x - G) (val (a - x - g))
    rw [abs_sub_comm G] at d1
    rw [abs_sub_comm (val a - val x - G)] at d2
    have d3 := (abs_le.1 e4).1
    have d4 := wh.err
    have k1 : |G| ≤ val m + 1 / 2 ^ 45 * S := by linarith only [c1, d1, eg, S0]
    have k2 : |val a - val x - G| ≤ val m + 1 / 2 ^ 45 * S := by linarith only [c2, d2, d4]
    have k3 : √(val x + 1) ≤ val m + 1 / 2 ^ 45 * S := by linarith only [c3, d3, qS, q0]
    have : S ≤ val m + 1 / 2 ^ 45 * S := max_le (max_le k1 k2) k3
    linarith only [this, S0]
  have b2 : val m ≤ 2 ^ 102 := by
    have d1 := abs_sub_abs_le_abs_sub (val g) G
    have d2 := abs_sub_abs_le_abs_sub (val (a - x - g)) (val a - val x - G)
    have d3 := (abs_le.1 e4).2
    have d4 := wh.err
    rw [v5, v3, vg, vh]
    refine max_le (max_le ?_ ?_) ?_
    · linarith only [d1, eg, s1, S2, S0]
    · linarith only [d2, d4, s2, S2, S0]
    · linarith only [d3, qS, S2, q0]
  have m0 : 0 ≤ val m := le_trans (mul_nonneg S0.le (by norm_num)) b1
  have fk : Fin64 (absD (R / g) * m) := mul_fin fu' f5 (by
    rw [vu, abs_mul, abs_abs, abs_of_nonneg m0]
    refine (mul_le_mul hu b2 m0 (by positivity)).trans ?_
    rw [← pow_add, show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have k := (lt_iff fk c12.1).1 hk
  rw [mul_val fk, c12.2, vu] at k
  have k' := rnd_mono_le (by have := onGrid_val c12.1; rwa [c12.2] at this) k
  have u0 := abs_nonneg (val (R / g))
  have := mul_le_mul_of_nonneg_left b1 u0
  by_contra h
  rw [not_le] at h
  have n := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 44)
  have n2 : (1 : ℝ) / 2 ^ 12 ≤ 1 / 4000 * (1 - 1 / 2 ^ 44) := by norm_num
  linarith only [this, k', n, n2]

/-- The last two operations. -/
private theorem last {x em : Binary64} {ET r ρ : ℝ} (fx : Fin64 x) (x1 : 1 / 2 ^ 1000 ≤ val x) (x2 : val x ≤ 2 ^ 200) (fe : Fin64 em) (eE : |val em - (ET - 1)| ≤ 14 / 10000 / 2 ^ 53)
    (sE : |val em| ≤ 1 / 3900) (h : |ET - Real.exp r| ≤ (10013 / 10000 * ((ρ + 1 / 28) / 2 ^ 53) + 73 / 1000 / 2 ^ 53) * Real.exp r) (r1 : |r| ≤ 1 / 3900)
    (hρ : ρ ≤ 288 / 100) : Close64 (x + x * em) (val x * Real.exp r) 2 := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) x1
  have X0 := Real.exp_pos r
  have Y0 : 0 < val x * Real.exp r := mul_pos x0 X0
  have big : (2 : ℝ) ^ 201 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pb : |val x * val em| ≤ 1 / 3900 * val x := by rw [abs_mul, abs_of_pos x0, mul_comm]; exact mul_le_mul_of_nonneg_right sE x0.le
  have fp : Fin64 (x * em) := mul_fin fx fe (pb.trans (by linarith only [big, x2, x0]))
  have pe := roundAt_err (val x * val em)
  rw [← mul_val fp, show (u : ℝ) = 1 / 2 ^ 53 from u_val] at pe
  have eta : (η : ℝ) ≤ 1 / 2 ^ 75 * val x := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left x1 (by positivity))
    rw [div_mul_div_comm, one_mul, ← pow_add, show (η : ℝ) = 2 ^ (-((1075 : ℕ) : ℤ)) from rfl, zpow_neg, zpow_natCast, one_div]
  have sb := abs_sub_abs_le_abs_sub (val (x * em)) (val x * val em)
  have fs : Fin64 (x + x * em) := add_fin fx fp (by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos x0]; linarith only [sb, pe, eta, pb, big, x2, x0])
  refine .inl ⟨fs, ?_⟩
  rw [add_val fs, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  refine round_close Y0 ?_
  have xY : val x ≤ 1001 / 1000 * (val x * Real.exp r) := by
    have h1 := Real.add_one_le_exp r
    have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 1001 / 1000 * Real.exp r by linarith only [h1, (abs_le.1 r1).1]) x0.le
    linarith only [h2]
  have e : val x + val (x * em) - val x * Real.exp r = (val (x * em) - val x * val em) + val x * (val em - (ET - 1)) + val x * (ET - Real.exp r) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul (val x), abs_mul (val x), abs_of_pos x0]
  have k1 := mul_le_mul_of_nonneg_left eE x0.le
  have k2 := mul_le_mul_of_nonneg_left h x0.le
  have k3 := mul_le_mul_of_nonneg_right (show 10013 / 10000 * ((ρ + 1 / 28) / 2 ^ 53) + 73 / 1000 / 2 ^ 53 ≤ 2993 / 1000 / 2 ^ 53 by linarith only [hρ]) Y0.le
  linarith only [k1, k2, k3, pe, eta, pb, xY, Y0]

/-- **The step.** -/
theorem step_ok {a x R g : Binary64} {f g' : ℝ → ℝ} {L r ρ : ℝ} (F : LFlow (val a) (val x) f g') (hr : f r = f 0 + L)
    (fa : Fin64 a) (fx : Fin64 x) (fR : Fin64 R) (fg : Fin64 g) (x1 : 1 / 2 ^ 1000 ≤ val x) (x2 : val x ≤ 2 ^ 200) (S2 : scS (val a) (val x) (g' 0) ≤ 2 ^ 100)
    (G1 : 1 / 2 ^ 800 ≤ |g' 0|) (hL : |L| ≤ 2 ^ 20) (hρ : ρ ≤ 288 / 100) (hR : |val R - L| ≤ ρ / 2 ^ 53 * |g' 0|)
    (hR2 : |val R - L| * scS (val a) (val x) (g' 0) ≤ 1 / 2 ^ 22 * |g' 0|) (eg : |val g - g' 0| ≤ 1 / 2 ^ 46 * |g' 0|)
    (hk : (stepT a x R g).2.1 < d64 4553139223271571456) : Close64 (stepT a x R g).1 (val x * Real.exp r) 2 := by
  have x0 := F.x0
  obtain ⟨S1, s1, s2, s3⟩ := scS_spec (a := val a) (G := g' 0) x0
  set S := scS (val a) (val x) (g' 0) with hS
  have S0 : 0 < S := by linarith only [S1]
  set G := g' 0 with hG
  have G0 : 0 < |G| := lt_of_lt_of_le (by positivity) G1
  have Gn : G ≠ 0 := abs_pos.1 G0
  have eg' : |val g - G| ≤ 1 / 2 ^ 46 * S := eg.trans (mul_le_mul_of_nonneg_left s1 (by positivity))
  have gl : (1 - 1 / 2 ^ 46) * |G| ≤ |val g| := by
    have := abs_sub_abs_le_abs_sub G (val g); rw [abs_sub_comm] at this; linarith only [this, eg]
  have g0 : 0 < |val g| := lt_of_lt_of_le (mul_pos (by norm_num) G0) gl
  have gn : val g ≠ 0 := abs_pos.1 g0
  have ig : 1 / |val g| ≤ (1 + 1 / 2 ^ 45) * (1 / |G|) := by
    rw [mul_one_div, div_le_div_iff₀ g0 G0, one_mul]
    have := mul_le_mul_of_nonneg_left gl (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 45)
    refine le_trans ?_ this
    rw [← mul_assoc]; exact le_mul_of_one_le_left G0.le (by norm_num)
  have RL : |val R - L| ≤ 1 / 2 ^ 22 := by
    by_contra h
    have h1 := mul_lt_mul_of_pos_right (not_le.1 h) S0
    linarith only [h1, hR2, s1]
  have rb : |val R| ≤ 2 ^ 21 := by
    have h1 := abs_sub_abs_le_abs_sub (val R) L
    linarith only [h1, RL, hL]
  have iG : 1 / |G| ≤ 2 ^ 800 := by
    have := one_div_le_one_div_of_le (by positivity) G1; rwa [one_div_one_div] at this
  have iG0 : 0 < 1 / |G| := by positivity
  have vb : |val R / val g| ≤ 2 ^ 823 := by
    rw [abs_div, div_eq_mul_one_div]
    calc |val R| * (1 / |val g|) ≤ 2 ^ 21 * (2 * 2 ^ 800) := by
          refine mul_le_mul rb (ig.trans ?_) (by positivity) (by positivity)
          exact mul_le_mul (by norm_num) iG iG0.le (by norm_num)
      _ = 2 ^ 822 := by rw [← pow_succ', ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have fu : Fin64 (R / g) := div_fin fR fg gn (vb.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have ue := roundAt_err (val R / val g)
  rw [← div_val fg fu] at ue
  have uu : (u : ℝ) = 1 / 2 ^ 53 := u_val
  have eta : (η : ℝ) ≤ 1 / 2 ^ 1000 := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; rfl]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [uu] at ue
  have ub : |val (R / g)| ≤ 2 ^ 850 := by
    have h1 := abs_sub_abs_le_abs_sub (val (R / g)) (val R / val g)
    have h2 : (2 : ℝ) ^ 823 * 2 ≤ 2 ^ 850 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h4 : (4 : ℝ) ≤ 2 ^ 823 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 823))
    linarith only [h1, h2, h3, h4, vb, ue, eta]
  obtain ⟨wh, w3, w4⟩ := coefs S1 S2 fa fx fg s1 s2 x0.le s3 eg'
  have hs := scale_ok fx fg fu x0 S2 ub eg' wh hk
  rw [← hS] at hs
  set U := val (R / g) with hU
  -- the quotient
  have w0 : |U - L / G| ≤ (ρ + 1 / 28) / 2 ^ 53 := by
    set v := val R / val g with hv
    have e1 : v - L / G = (val R - L) * (1 / val g) + L / G * ((G - val g) * (1 / val g)) := by rw [hv]; field_simp; ring
    have e2 : |v - L / G| ≤ (1 + 1 / 2 ^ 45) * (|val R - L| * (1 / |G|)) + |L / G| * ((1 + 1 / 2 ^ 45) / 2 ^ 46) := by
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_div, abs_one]
        exact (mul_le_mul_of_nonneg_left ig (abs_nonneg _)).trans (le_of_eq (by ring))
      · rw [abs_mul, abs_mul, abs_div 1, abs_one]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_sub_comm]
        calc _ ≤ 1 / 2 ^ 46 * |G| * ((1 + 1 / 2 ^ 45) * (1 / |G|)) := mul_le_mul eg ig (by positivity) (by positivity)
          _ = _ := by field_simp
    have e3 : |val R - L| * (1 / |G|) ≤ ρ / 2 ^ 53 := by rw [mul_one_div, div_le_iff₀ G0]; exact hR
    have u1 : |U| ≤ 1 / 4000 := by have := mul_le_mul_of_nonneg_left S1 (abs_nonneg U); linarith only [this, hs]
    have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h4 := abs_sub_abs_le_abs_sub v U
    have h5 := abs_sub_abs_le_abs_sub (L / G) v
    have h6 := abs_add_le (U - v) (v - L / G)
    rw [sub_add_sub_cancel] at h6
    rw [abs_sub_comm v] at h4
    rw [abs_sub_comm (L / G)] at h5
    have e4 : 0 ≤ |val R - L| * (1 / |G|) := by positivity
    have v1 : |v| ≤ 1 / 3990 := by linarith only [ue, eta, h3, h4, u1]
    have l1 : |L / G| ≤ 1 / 3980 := by linarith only [h5, e2, v1, e3, hρ, abs_nonneg (L / G)]
    linarith only [h6, ue, eta, h3, e2, e3, v1, l1, hρ]
  have w2 : |U - L / G| * S ≤ 1 / 2 ^ 20 := by
    have h1 : |U - L / G| ≤ 1 / 2 ^ 45 * |U| + 21 / 20 * (|val R - L| * (1 / |G|)) + 1 / 2 ^ 900 := by
      set v := val R / val g with hv
      have e1 : v - L / G = (val R - L) * (1 / G) + v * ((G - val g) * (1 / G)) := by rw [hv]; field_simp; ring
      have e2 : |v - L / G| ≤ |val R - L| * (1 / |G|) + |v| * (1 / 2 ^ 46) := by
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_div 1, abs_one]) ?_)
        rw [abs_mul, abs_mul, abs_div 1, abs_one, abs_sub_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [mul_one_div, div_le_iff₀ G0]; exact eg
      have h4 := abs_sub_abs_le_abs_sub v U
      have h6 := abs_add_le (U - v) (v - L / G)
      rw [sub_add_sub_cancel] at h6
      rw [abs_sub_comm v] at h4
      have h3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 900) := by
        rw [div_mul_div_comm, one_mul, ← pow_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have e4 : 0 ≤ |val R - L| * (1 / |G|) := by positivity
      have p9 : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
      linarith only [h4, h6, e2, ue, eta, h3, e4, p9, abs_nonneg v, abs_nonneg U]
    have h2 : |val R - L| * (1 / |G|) * S ≤ 1 / 2 ^ 22 := by
      rw [show |val R - L| * (1 / |G|) * S = |val R - L| * S / |G| by ring, div_le_iff₀ G0]; exact hR2
    have h3 : (1 : ℝ) / 2 ^ 900 * S ≤ 1 / 2 ^ 700 := by
      calc (1 : ℝ) / 2 ^ 900 * S ≤ 1 / 2 ^ 900 * 2 ^ 100 := mul_le_mul_of_nonneg_left S2 (by positivity)
        _ = 1 / 2 ^ 800 := by rw [show (900 : ℕ) = 800 + 100 by norm_num, pow_add]; field_simp
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h4 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 30 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h5 := mul_le_mul_of_nonneg_right h1 S0.le
    linarith only [h2, h3, h4, h5, hs]
  obtain ⟨t1, r1, t2⟩ := F.root_exp (U := U) (w := L / G) (r := r) hs le_rfl w2 (w0.trans (by
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith only [hρ])) (by rw [hr, div_mul_cancel₀ _ Gn])
  -- the polynomial and the exponential
  have q0 := polT_near (T := invS G (val a - val x - G) (val x) U) S1 S2 fu hs wh w3 w4 (invS_eq _ _ _ _)
  rw [← hU] at q0
  have u1 : |U| ≤ 1 / 4000 := by have := mul_le_mul_of_nonneg_left S1 (abs_nonneg U); linarith only [this, hs]
  have n9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 50 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have V1 : |U| + 1 / 2 ^ 900 ≤ 1 / 4000 + 1 / 2 ^ 50 := by linarith only [u1, n9]
  have q1 := emT_near ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) (le_add_of_nonneg_left (abs_nonneg U)),
    V1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))⟩ V1 q0
  have t2' := t2.trans (mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left w0 (by norm_num)) _) (Real.exp_pos r).le)
  rw [stepT_eq]
  dsimp only
  generalize polT (R / g) (a - x - g) ((a - x - g) * (a - x - g) + (-x - g * (a - x - g)))
    (d64 4611686018427387904 * (a - x - g) * (-x - g * (a - x - g)) - x + ((a - x - g) * ((a - x - g) * (a - x - g) + (-x - g * (a - x - g))) - g * ((a - x - g) * (a - x - g) + (-x - g * (a - x - g))))) = t at *
  generalize emT t = em at *
  generalize Real.exp (invS G (val a - val x - G) (val x) U) = ET at *
  have eE : |val em - (ET - 1)| ≤ 14 / 10000 / 2 ^ 53 := q1.err.trans (by linarith only [V1])
  have sE : |val em| ≤ 1 / 3900 := by
    have := q1.sz.trans (mul_le_mul_of_nonneg_left V1 (by norm_num))
    have h := abs_sub_abs_le_abs_sub (val em) (ET - 1)
    linarith only [this, h, eE]
  exact last fx x1 x2 q1.fin eE sE t2' r1 hρ

end Mathri.Special.GammaIncInv.F64
