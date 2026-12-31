/-
The factor for `a ≤ 1` and `x ≥ 1`: the fraction's rows with `a/x` (`frac_core`), `y = 1 - 11/3·(x - 1)/(x + 3/2)` for `x ≤ 4` (`y5_ok`).
-/
module

public import Mathri.Special.GammaIncInv.F64.ProdFac
public import Mathri.Special.GammaIncInv.F64.TieA
public import Mathri.Special.GammaInc.F64.Data
import Mathri.Special.GammaIncInv.F64.TemFac
import Mathri.Special.GammaIncInv.F64.Cert.SerS
import all Mathri.Special.GammaInc.SmallBox
import all Mathri.Special.GammaInc.F64.Cert.Rows
import Mathri.Special.GammaInc.SmallArg
import Mathri.Special.GammaInc.SmallK
import Mathri.Special.GammaInc.SmallR
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.SmallPQ
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

private theorem exp_split {a x : ℝ} (x0 : 0 < x) : Real.exp (-(x - a * Real.log x)) = x ^ a * Real.exp (-x) := by
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, mul_comm a (Real.log x), ← Real.rpow_def_of_pos x0]

private theorem rn_neg (v : ℝ) : Model.roundAt fmt (-v) = -Model.roundAt fmt v := Model.roundAt_neg fmt v

/-- `x·(the density)` for small `a`. -/
theorem xdens_sm {a x : ℝ} (a0 : 0 < a) (x0 : 0 < x) : x * dens a x = a / Real.Gamma (a + 1) * Real.exp (-(x - a * Real.log x)) := by
  have G := Real.Gamma_pos_of_pos (show 0 < a + 1 by linarith only [a0])
  rw [dens_small a0, exp_split x0, Real.rpow_sub_one x0.ne']
  field_simp

/-- **The product for `a ≤ 1`, `x ≥ 1`.** -/
theorem frac_core (b : Bool) {E El a x Sh Sl : Binary64} {W C h : ℝ} (HE : ENear E El W) (hE : val E ≤ 760) (fa : Fin64 a) (fx : Fin64 x) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (x1 : 1 ≤ val x)
    (hW : W = val x - val a * Real.log (val x)) (fS : Fin64 Sh) (fs : Fin64 Sl) (sS : |val Sl| ≤ 66 / 100 / 2 ^ 49) (hS : |val Sh + val Sl - C| ≤ h / 2 ^ 53) (C0 : 577 / 1024 ≤ C) (C1 : C ≤ 5 / 4)
    (h0 : 0 ≤ h) (h1 : h ≤ 38 / 10) (hh : 1001 / 1000 * h + 7 / 100 ≤ 285 / 100 * val x)
    (hQ : |val a * (val x ^ (val a - 1) * Real.exp (-val x) * C) - igammac (val a) (val x)| ≤ 1 / 2 ^ 58 * igammac (val a) (val x)) :
    Fac true (val a) (val x) E El (pMul b Sh Sl (quot b a x (one / x)).1 (quot b a x (one / x)).2).1 (pMul b Sh Sl (quot b a x (one / x)).1 (quot b a x (one / x)).2).2 := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val x := by linarith only [x1]
  have L0 := Real.log_nonneg x1
  have aL := mul_nonneg ap.le L0
  have W2 : val x / 2 ≤ W := by rw [hW]; exact half_le_W a1 x1
  have W0 : 0 ≤ W := by linarith only [W2, x1]
  have Wx : W ≤ val x := by rw [hW]; linarith only [aL]
  have W1 := W_le' HE hE
  have x2 : val x ≤ 1024 := by
    have l := Real.log_le_sub_one_of_pos (by positivity : 0 < val x / 128)
    rw [Real.log_div xp.ne' (by norm_num), show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow] at l
    push_cast at l
    have m := mul_le_mul_of_nonneg_right a1 L0
    by_contra k
    linarith only [l, m, W1, hW, not_le.1 k, Real.log_two_lt_d9]
  have Q0 : 0 < igammac (val a) (val x) := igammac_pos ap xp.le
  have gp : 0 < val a / val x := div_pos ap xp
  have g0 : 1 / 2 ^ 470 ≤ val a / val x := by
    rw [le_div_iff₀ xp]; exact (mul_le_mul_of_nonneg_left x2 (by positivity)).trans (le_trans (by norm_num) a0)
  have g1 : val a / val x ≤ 1 := (div_le_one xp).2 (a1.trans x1)
  obtain ⟨fi, hi⟩ := inv_ok fx x1
  obtain ⟨q1, q2, -, q3, q4⟩ := quot_near b fa fx fi x1 (x2.trans (by norm_num)) hi (by
      rw [abs_of_pos ap]; exact (mul_le_mul_of_nonneg_left x2 (by positivity)).trans (le_trans (by norm_num) a0)) (by
      rw [abs_of_pos ap]; exact a1.trans (by norm_num))
  have hg : PNear (quot b a x (one / x)).1 (quot b a x (one / x)).2 (val a / val x) (1 / 2 ^ 100 * (val a / val x)) := by
    rw [abs_of_pos gp] at q3 q4
    refine ⟨q1, q2, q4.trans ?_, ?_⟩
    · rw [abs_of_pos gp]; exact mul_le_mul_of_nonneg_right (by norm_num) gp.le
    · rw [show val (quot b a x (one / x)).1 + val (quot b a x (one / x)).2 - val a / val x = val (quot b a x (one / x)).2 - (val a / val x - val (quot b a x (one / x)).1) by ring]
      exact q3.trans (mul_le_mul_of_nonneg_right (by norm_num) gp.le)
  clear q1 q2 q3 q4
  generalize quot b a x (one / x) = g at *
  have Xp := Real.exp_pos (-W)
  have XX : Real.exp W * Real.exp (-W) = 1 := by rw [← Real.exp_add]; simp
  have Gp := Real.Gamma_pos_of_pos (show 0 < val a + 1 by linarith only [ap])
  have G1 := Gamma_le_one' ap.le a1
  -- the exact factor
  set Z := Real.exp W * igammac (val a) (val x) / (val a / val x) with hZ
  have Zp : 0 < Z := div_pos (mul_pos (Real.exp_pos _) Q0) gp
  have eZ : Z * (val a / val x) * Real.exp (-W) = igammac (val a) (val x) := by
    rw [hZ, div_mul_cancel₀ _ gp.ne']; linear_combination igammac (val a) (val x) * XX
  have eC : val a * (val x ^ (val a - 1) * Real.exp (-val x) * C) = C * (val a / val x) * Real.exp (-W) := by
    rw [hW, exp_split xp, Real.rpow_sub_one xp.ne']; ring
  have CZ : |C - Z| ≤ 1 / 2 ^ 58 * Z := by
    rw [eC, ← eZ, show C * (val a / val x) * Real.exp (-W) - Z * (val a / val x) * Real.exp (-W) = (C - Z) * (val a / val x * Real.exp (-W)) by ring, abs_mul, abs_of_pos (mul_pos gp Xp),
      show 1 / 2 ^ 58 * (Z * (val a / val x) * Real.exp (-W)) = 1 / 2 ^ 58 * Z * (val a / val x * Real.exp (-W)) by ring] at hQ
    exact le_of_mul_le_mul_right hQ (mul_pos gp Xp)
  have c2 := abs_le.1 CZ
  have Z1 : Z ≤ 126 / 100 := by norm_num at c2; linarith only [c2.1, C1]
  have Z0 : 563 / 1000 ≤ Z := by norm_num at c2; linarith only [c2.2, C0, Z1]
  have eG : |slp true (val a) (val x)| * Z * Real.Gamma (val a + 1) = val x := by
    rw [abs_slp true ap xp, xdens_sm ap xp, ← hW]
    change val a / Real.Gamma (val a + 1) * Real.exp (-W) / igammac (val a) (val x) * Z * _ = _
    rw [hZ]; field_simp; linear_combination XX
  have sZ : val x ≤ |slp true (val a) (val x)| * Z := by
    have k := mul_le_mul_of_nonneg_left G1 (mul_nonneg (abs_nonneg (slp true (val a) (val x))) Zp.le)
    linarith only [k, eG]
  have hη : |val Sh + val Sl - Z| ≤ (h + 4 / 100) / 2 ^ 53 := by
    have k := abs_add_le (val Sh + val Sl - C) (C - Z)
    rw [sub_add_sub_cancel] at k
    rw [add_div]; norm_num at *; linarith only [k, hS, CZ, Z1]
  have eρ : (h + 4 / 100) / Z * Z = h + 4 / 100 := div_mul_cancel₀ _ Zp.ne'
  refine prod_fac b (Z := Z) (g := val a / val x) (ρ := (h + 4 / 100) / Z) (pqR_pos true ap xp) HE.fE HE.fl W0 (W1.trans (by norm_num)) HE.sum
    ((mul_le_mul_of_nonneg_left W1 (by positivity)).trans (by norm_num)) (HE.lo.trans (mul_le_mul_of_nonneg_right (by norm_num) W0)) fS fs ?_ hη hg (by linarith only [Z0]) (by linarith only [Z1]) g0 g1 eρ.ge ?_ (by positivity) ?_ (.inl ?_)
  · rw [abs_of_pos Zp]; refine sS.trans ?_; norm_num; linarith only [Z0]
  · rw [div_le_iff₀ Zp]; linarith only [h1, Z0]
  · change |_ - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * igammac (val a) (val x)
    rw [eZ, sub_self, abs_zero]; positivity
  · generalize |slp true (val a) (val x)| = G at *
    refine le_of_mul_le_mul_right ?_ Zp
    have e1 : (1001 / 1000 * (((h + 4 / 100) / Z + 2 / 100) / 2 ^ 53) + (1 / 2 ^ 62 + 1 / 2 ^ 67) * W + 1 / 2 ^ 66 + 1 / 2 ^ 67) * Z =
        1001 / 1000 * ((h + 4 / 100) / Z * Z + 2 / 100 * Z) / 2 ^ 53 + (1 / 2 ^ 62 + 1 / 2 ^ 67) * (W * Z) + (1 / 2 ^ 66 + 1 / 2 ^ 67) * Z := by ring
    rw [e1, eρ]
    have WZ : W * Z ≤ val x * (126 / 100) := mul_le_mul Wx Z1 Zp.le xp.le
    norm_num at *; linarith only [WZ, Z1, sZ, hh, x1]

/-- The variable for `1 ≤ x ≤ 4`. -/
def y5 (x : Binary64) : Binary64 := one - (x - one) / (x + d64 4609434218613702656) * d64 4615439018116863317

private theorem c113 : Fin64 (d64 4615439018116863317) ∧ val (d64 4615439018116863317) = 8256599316845909 / 2251799813685248 := by
  have := of_decodes (w := 4615439018116863317) (q := 8256599316845909 / 2251799813685248) (by decide +kernel); push_cast at this; exact this
private theorem c32 : Fin64 (d64 4609434218613702656) ∧ val (d64 4609434218613702656) = 3 / 2 := by
  have := of_decodes (w := 4609434218613702656) (q := 3 / 2) (by decide +kernel); push_cast at this; exact this

theorem y5_ok {x : Binary64} (fx : Fin64 x) (x1 : 1 ≤ val x) (x4 : val x ≤ 4) :
    Fin64 (y5 x) ∧ (∃ k : ℤ, val (y5 x) * 2 ^ 200 = k) ∧ |val (y5 x) - (55 / (val x + 3 / 2) - 16) / 3 / 2| ≤ 7 / 2 ^ 53 ∧ (val x ≤ 11 / 8 → |val (y5 x) - (55 / (val x + 3 / 2) - 16) / 3 / 2| ≤ 9 / 4 / 2 ^ 53) := by
  obtain ⟨o1, o2⟩ := one_val
  obtain ⟨p1, p2⟩ := c113
  obtain ⟨q1, q2⟩ := c32
  have gx := onGrid_val fx
  -- `x - 1`
  have N : Fin64 (x - one) ∧ val (x - one) = val x - 1 := by
    obtain ⟨f, v, -⟩ := op_sub fx o1 (by rw [o2, abs_of_nonneg (by linarith only [x1])]; norm_num; linarith only [x4])
    refine ⟨f, ?_⟩
    rw [v, o2, show val x - 1 = val x - (4 : ℤ) / 4 by norm_num]
    rcases le_total (val x) 2 with h | h
    · exact sub_exact (E := 0) gx (by norm_num) (by norm_num) (by norm_num; exact x1) (abs_le.2 ⟨by push_cast; norm_num; linarith only [x1], by push_cast; norm_num; linarith only [h]⟩)
    · exact sub_exact (E := 1) gx (by norm_num) (by norm_num) (by norm_num; exact h) (abs_le.2 ⟨by push_cast; norm_num; linarith only [x1], by push_cast; norm_num; linarith only [x4]⟩)
  obtain ⟨fn, vn⟩ := N
  obtain ⟨fd, -, ed⟩ := op_add fx q1 (by rw [q2, abs_of_nonneg (by linarith only [x1])]; norm_num; linarith only [x4])
  rw [q2, abs_of_nonneg (by linarith only [x1] : 0 ≤ val x + 3 / 2)] at ed
  unfold y5
  generalize x + d64 4609434218613702656 = d at *
  generalize x - one = n at *
  have D0 : 0 < val x + 3 / 2 := by linarith only [x1]
  have ed' : |val d - (val x + 3 / 2)| ≤ 1001 / 1000 / 2 ^ 53 * (val x + 3 / 2) := ed.trans (by norm_num; linarith only [x1])
  have d0 : 2 ≤ val d := by have := (abs_le.1 ed').1; norm_num at this; linarith only [this, x1, x4]
  have d1 : 0 < val d := by linarith only [d0]
  set Q := (val x - 1) / (val x + 3 / 2) with hQ
  have Q0 : 0 ≤ Q := div_nonneg (by linarith only [x1]) D0.le
  have Q1 : Q ≤ 6 / 11 := by rw [hQ, div_le_div_iff₀ D0 (by norm_num)]; linarith only [x4]
  have eQ : Q * (val x + 3 / 2) = val x - 1 := div_mul_cancel₀ _ D0.ne'
  -- the quotient
  have k1 : |val n / val d - Q| ≤ 1002 / 1000 / 2 ^ 53 * Q := by
    rw [vn, ← eQ, show Q * (val x + 3 / 2) / val d - Q = Q * ((val x + 3 / 2) - val d) / val d by field_simp, abs_div, abs_mul, abs_of_nonneg Q0, abs_of_pos d1, div_le_iff₀ d1, abs_sub_comm]
    have a := mul_le_mul_of_nonneg_left ed' Q0
    have c := (abs_le.1 ed').1
    have e := mul_le_mul_of_nonneg_left (by norm_num at c ⊢; linarith only [c, D0] : (1 - 1 / 10000) * (val x + 3 / 2) ≤ val d) (by positivity : 0 ≤ 1002 / 1000 / 2 ^ 53 * Q)
    refine a.trans (le_trans ?_ e)
    have := mul_nonneg Q0 D0.le
    norm_num; linarith only [this]
  have q01 : |val n / val d| ≤ 1 := by
    have := abs_add_le (val n / val d - Q) Q; rw [sub_add_cancel, abs_of_nonneg Q0] at this; norm_num at k1; linarith only [this, k1, Q1, Q0]
  have fq := div_fin fn fd d1.ne' (q01.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact one_le_pow₀ (by norm_num)))
  have vq := div_val fd fq
  generalize n / d = q at *
  have nn : val n = 0 ∨ 1 / 2 ^ 56 ≤ Q := by
    rcases x1.lt_or_eq with h | h
    · right
      obtain ⟨m, hm⟩ := exists_int_of_le gx 0 (by norm_num; rw [abs_of_pos (by linarith only [x1])]; exact x1)
      have : (1 : ℝ) / 2 ^ 52 ≤ val x - 1 := by
        have e : (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 := by norm_num
        rw [e] at hm
        rw [hm] at h ⊢
        have h2 : (2 ^ 52 : ℤ) < m := by
          have : (2 : ℝ) ^ 52 < m := by rw [mul_one_div, lt_div_iff₀ (by positivity)] at h; linarith only [h]
          exact_mod_cast this
        have h3 : ((2 : ℝ) ^ 52 + 1) ≤ m := by exact_mod_cast h2
        rw [mul_one_div, le_sub_iff_add_le, div_add_one (by positivity), div_le_div_iff_of_pos_right (by positivity)]; linarith only [h3]
      have hd : val x + 3 / 2 ≤ 11 / 2 := by linarith only [x4]
      rcases le_total (val x) 2 with h2 | h2
      · rw [hQ, le_div_iff₀ D0]; norm_num at this ⊢; linarith only [this, h2, x1]
      · rw [hQ, le_div_iff₀ D0]; norm_num; linarith only [h2]
    · left; rw [vn, ← h, sub_self]
  have k2 : |val q - Q| ≤ 2003 / 1000 / 2 ^ 53 * Q := by
    rcases nn with h | h
    · have Qz : Q = 0 := by rw [hQ, ← vn, h, zero_div]
      rw [vq, h, zero_div, Qz, Model.roundAt_zero]; simp
    · have r := rerr (val n / val d)
      rw [← vq] at r
      have := abs_add_le (val q - val n / val d) (val n / val d - Q)
      rw [sub_add_sub_cancel] at this
      have t := abs_add_le (val n / val d - Q) Q
      rw [sub_add_cancel, abs_of_nonneg Q0] at t
      norm_num at *; linarith only [this, r, k1, t, h]
  have h53 : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  -- the product
  set P := 11 / 3 * Q with hP
  have P0 : 0 ≤ P := by positivity
  have k3 : |val q * val (d64 4615439018116863317) - P| ≤ 2367 / 1000 / 2 ^ 53 * P := by
    rw [p2, hP, show val q * (8256599316845909 / 2251799813685248) - 11 / 3 * Q = (val q - Q) * (8256599316845909 / 2251799813685248) + Q * (8256599316845909 / 2251799813685248 - 11 / 3) by ring]
    have a := abs_add_le ((val q - Q) * (8256599316845909 / 2251799813685248)) (Q * (8256599316845909 / 2251799813685248 - 11 / 3))
    rw [abs_mul, abs_mul, abs_of_nonneg Q0, abs_of_pos (by norm_num : (0 : ℝ) < 8256599316845909 / 2251799813685248)] at a
    have c := mul_le_mul_of_nonneg_right k2 (by norm_num : (0 : ℝ) ≤ 8256599316845909 / 2251799813685248)
    have d := mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> norm_num : |(8256599316845909 / 2251799813685248 - 11 / 3 : ℝ)| ≤ 1334 / 1000 / 2 ^ 53) Q0
    refine a.trans ((add_le_add c d).trans ?_)
    norm_num; linarith only [Q0]
  have t3 := abs_add_le (val q * val (d64 4615439018116863317) - P) P
  rw [sub_add_cancel, abs_of_nonneg P0] at t3
  have P2 : P ≤ 2 := by rw [hP]; linarith only [Q1]
  obtain ⟨fp, vp, ep⟩ := op_mul fq p1 (by norm_num at *; linarith only [t3, k3, P2, P0])
  have k4 : |val (q * d64 4615439018116863317) - P| ≤ 337 / 100 / 2 ^ 53 * P := by
    rcases nn with h | h
    · have Qz : Q = 0 := by rw [hQ, ← vn, h, zero_div]
      have qz : val q = 0 := by rw [vq, h, zero_div, Model.roundAt_zero]
      rw [vp, qz, zero_mul, Model.roundAt_zero, hP, Qz]; simp
    · have t := abs_add_le (val (q * d64 4615439018116863317) - val q * val (d64 4615439018116863317)) (val q * val (d64 4615439018116863317) - P)
      rw [sub_add_sub_cancel] at t
      have hh : 1 / 2 ^ 56 ≤ P := by rw [hP]; linarith only [h, Q0]
      norm_num at *; linarith only [t, ep, k3, t3, hh]
  generalize q * d64 4615439018116863317 = p at *
  have k5 := abs_le.1 k4
  have p0 : 0 ≤ val p := by norm_num at k5; linarith only [k5.1, P0]
  have p3 : val p ≤ 201 / 100 := by norm_num at k5; linarith only [k5.2, P2]
  have eY : (55 / (val x + 3 / 2) - 16) / 3 / 2 = 1 - P := by
    rw [hP, hQ]; field_simp; ring
  obtain ⟨fy, vy, ey⟩ := op_sub o1 fp (by rw [o2]; exact (abs_le.2 ⟨by linarith only [p3], by linarith only [p0]⟩ : |1 - val p| ≤ 2).trans (by norm_num))
  rw [o2] at vy ey
  have vy' : val (one - p) = -Model.roundAt fmt (val p - (4 : ℤ) / 4) := by
    rw [vy, ← rn_neg]; congr 1; push_cast; ring
  rw [eY]
  have G : |val (one - p) - (1 - P)| ≤ 337 / 100 / 2 ^ 53 * P + 1 / 2 ^ 53 * |1 - val p| + 1 / 2 ^ 1000 := by
    have t := abs_add_le (val (one - p) - (1 - val p)) (-(val p - P))
    rw [show val (one - p) - (1 - val p) + -(val p - P) = val (one - p) - (1 - P) by ring, abs_neg] at t
    linarith only [t, ey, k4]
  have G2 : P ≤ 51 / 100 → |val (one - p) - (1 - P)| ≤ (1001 / 1000 + 238 / 100 * P) / 2 ^ 53 := fun h => by
    have a : |1 - val p| ≤ 1 - P + 1 / 2 ^ 50 := by
      rw [abs_le]; norm_num at *; constructor <;> linarith only [k5.1, k5.2, h, P0]
    refine G.trans ?_
    norm_num at *; linarith only [a, P0]
  refine ⟨fy, ?_, ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := sub_grid (n := 4) (onGrid_val fp) p0 (by norm_num)
    exact ⟨-k, by rw [vy', neg_mul, hk]; push_cast; rfl⟩
  · rcases le_total P (51 / 100) with h | h
    · refine (G2 h).trans (div_le_div_of_nonneg_right (by linarith only [h]) (by positivity))
    · have ph : 1 / 2 ≤ val p := by norm_num at k5; linarith only [k5.1, h, P2]
      have ex : val (one - p) = 1 - val p := by
        rw [vy']
        rcases le_total (val p) 1 with h1 | h1
        · rw [sub_exact (E := -1) (onGrid_val fp) (by norm_num) (by norm_num) (by norm_num; linarith only [ph]) (abs_le.2 ⟨by push_cast; norm_num; linarith only [p0], by push_cast; norm_num; linarith only [h1]⟩)]; push_cast; ring
        · rw [sub_exact (E := 0) (onGrid_val fp) (by norm_num) (by norm_num) (by norm_num; exact h1) (abs_le.2 ⟨by push_cast; norm_num; linarith only [h1], by push_cast; norm_num; linarith only [p3]⟩)]; push_cast; ring
      rw [ex, show 1 - val p - (1 - P) = -(val p - P) by ring, abs_neg]
      refine k4.trans ?_
      norm_num; linarith only [P2]
  · have q2' : Q ≤ 3 / 23 := by rw [hQ, div_le_div_iff₀ D0 (by norm_num)]; linarith only [h]
    refine (G2 (by rw [hP]; linarith only [q2'])).trans (div_le_div_of_nonneg_right (by rw [hP]; linarith only [q2']) (by positivity))

/-- The fraction's factor for `a ≤ 1`: the row's polynomial at `s` and `y`, times `a/x`. -/
def fracS (b : Bool) (T : FProg) (y a x : Binary64) : Binary64 × Binary64 :=
  let r := SL.run (SL.flat (T.os b)) ([sArg b T.σ T.τ a, y] ++ T.co.map SL.word)
  let g := quot b a x (one / x)
  pMul b (r.getD (T.i b) (SL.word 0)) (r.getD (T.j b) (SL.word 0)) g.1 g.2

theorem fr4S_eq5 (f : Bool) (T : Tabs) (a sa x : Binary64) :
    fr4T f T a one one sa x 5#32 true = (let m := fracS f ((rowsOf T).C 5) (y5 x) a x; (m.1, m.2, d64 0, d64 0, ())) := by
  unfold fracS
  dsimp only
  rw [show (rowsOf T).C 5 = rowC T 5#32 from rfl, rowC_co]
  rfl

theorem fr4S_eq6 (f : Bool) (T : Tabs) (a sa x : Binary64) :
    fr4T f T a one one sa x 6#32 true = (let m := fracS f ((rowsOf T).C 6) (((rowsOf T).C 6).y f one x) a x; (m.1, m.2, d64 0, d64 0, ())) := by
  unfold fracS
  dsimp only
  rw [show (rowsOf T).C 6 = rowC T 6#32 from rfl, rowC_co]
  rfl

private theorem ta (a : ℝ) : (2 + (4 * a - 2)) / 4 = a := by ring

/-- **The factor for `a ≤ 1`, `x ≥ 1`.** -/
theorem frac_sm (b : Bool) {E El a x : Binary64} {W : ℝ} (HE : ENear E El W) (hE : val E ≤ 760) (fa : Fin64 a) (fx : Fin64 x) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (x1 : 1 ≤ val x) (x2 : val x ≤ 2 ^ 498)
    (hW : W = val x - val a * Real.log (val x)) :
    (val x ≤ 4 → Fac true (val a) (val x) E El (fracS b ((rowsOf GammaInc.F64.Data.T).C 5) (y5 x) a x).1 (fracS b ((rowsOf GammaInc.F64.Data.T).C 5) (y5 x) a x).2) ∧
    (4 ≤ val x → Fac true (val a) (val x) E El (fracS b ((rowsOf GammaInc.F64.Data.T).C 6) (((rowsOf GammaInc.F64.Data.T).C 6).y b one x) a x).1
      (fracS b ((rowsOf GammaInc.F64.Data.T).C 6) (((rowsOf GammaInc.F64.Data.T).C 6).y b one x) a x).2) := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have t0 : -2 < 4 * val a - 2 := by linarith only [ap]
  have t2 : 4 * val a - 2 ≤ 2 := by linarith only [a1]
  have ht : |4 * val a - 2| ≤ 2 := abs_le.2 ⟨t0.le, t2⟩
  rw [Cert.Rows.c5, Cert.Rows.c6]
  constructor
  · intro h
    have xs : 0 < val x + 3 / 2 := by linarith only [x1]
    have hz : |(55 / (val x + 3 / 2) - 16) / 3| ≤ 2 := by
      have u1 : 55 / (val x + 3 / 2) ≤ 22 := by rw [div_le_iff₀ xs]; linarith only [x1]
      have u2 : 10 ≤ 55 / (val x + 3 / 2) := by rw [le_div_iff₀ xs]; linarith only [h]
      exact abs_le.2 ⟨by linarith only [u2], by linarith only [u1]⟩
    obtain ⟨fy, gy, e7, e2⟩ := y5_ok fx x1 h
    obtain ⟨fs, es, gs⟩ := kS b (σ := Small.kprog.σ) (τ := Small.kprog.τ) rfl rfl fa ap a1
    have ea : ((kSb.A : ℝ) + kSb.B * (4 * val a - 2)) / kSb.E = 2 * val a - 1 := by simp only [kSb]; push_cast; ring
    have ex : ((kSb.a : ℝ) + kSb.b * ((55 / (val x + 3 / 2) - 16) / 3)) / kSb.D = (55 / (val x + 3 / 2) - 16) / 3 / 2 := by simp only [kSb]; push_cast; ring
    have Y1 : |(55 / (val x + 3 / 2) - 16) / 3 / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith only [hz]
    have s1 : |2 * val a - 1| * 2 ^ 256 ≤ (2 ^ 256 : ℕ) := by
      have := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith only [ap], by linarith only [a1]⟩ : |2 * val a - 1| ≤ 1) (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      push_cast; linarith only [this]
    have y1 : |(55 / (val x + 3 / 2) - 16) / 3 / 2| * 2 ^ 256 ≤ (2 ^ 256 : ℕ) := by
      have := mul_le_mul_of_nonneg_right Y1 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
      push_cast; linarith only [this]
    have r := ctrOK_spec Small.ctr4 ht hz
    have k := SC.Q4 Small.sc_ok t0 t2 x1 h
    rw [ta] at k
    unfold fracS
    have i6 : Small.kprog.i b = 6 := by cases b <;> rfl
    have j0 : Small.kprog.j b = 0 := by cases b <;> rfl
    rw [i6, j0]
    rcases le_total (val x) (11 / 8) with g | g
    · obtain ⟨f1, f2, -, -, l1, e⟩ := (Cert.SerS.cK0 b).near ht hz fs fy (by erw [ea]; exact s1) (by erw [ea]; exact es) gs (by erw [ex]; exact y1) (by erw [ex]; exact (e2 g).trans (by norm_num)) gy
      exact frac_core b (h := 26457 / 10000) HE hE fa fx a0 a1 x1 hW f1 f2 (l1.trans (by norm_num)) (e.trans (by norm_num)) (by have := r.1; norm_num at this ⊢; exact this) (r.2.trans (by norm_num)) (by norm_num) (by norm_num)
        (by linarith only [x1]) k
    · obtain ⟨f1, f2, -, -, l1, e⟩ := (Cert.SerS.cK1 b).near ht hz fs fy (by erw [ea]; exact s1) (by erw [ea]; exact es) gs (by erw [ex]; exact y1) (by erw [ex]; exact e7.trans (by norm_num)) gy
      exact frac_core b (h := 37151 / 10000) HE hE fa fx a0 a1 x1 hW f1 f2 (l1.trans (by norm_num)) (e.trans (by norm_num)) (by have := r.1; norm_num at this ⊢; exact this) (r.2.trans (by norm_num)) (by norm_num) (by norm_num)
        (by linarith only [g]) k
  · intro h
    obtain ⟨p1, p2⟩ := cst (w := 13830554455654793216) (r := -1) (by decide +kernel)
    obtain ⟨q1, q2⟩ := cst (w := 4622382067542392832) (r := 11) (by decide +kernel)
    obtain ⟨o1, o2⟩ := cst (w := 4607182418800017408) (r := 1) (by decide +kernel)
    obtain ⟨s1, s2⟩ := cst (w := 4613937818241073152) (r := 3) (by decide +kernel)
    push_cast at p2 q2 o2 s2
    have xs : 0 < val x + 3 := by linarith only [x1]
    have hz : |28 / (val x + 3) - 2| ≤ 2 := by
      have u1 : 28 / (val x + 3) ≤ 4 := by rw [div_le_iff₀ xs]; linarith only [h]
      have u2 : 0 < 28 / (val x + 3) := by positivity
      exact abs_le.2 ⟨by linarith only [u2], by linarith only [u1]⟩
    have S := kArg b (T := Small.mprog) rfl rfl one_val.1 one_val.2 fa fx ap a1 x1 x2 (Q0 := -1) (Q1 := 11) (Q3 := 3) (r0 := 0) (r1 := 0) (e0 := 0) (κ := 1 / 100)
      (z := 28 / (val x + 3) - 2) (n := 25) ⟨p1, by norm_num, by norm_num, by norm_num, by erw [p2]; norm_num, .inr ⟨rfl, .inr ⟨0, by norm_num, by erw [p2]; norm_num⟩⟩⟩
      ⟨q1, by norm_num [abs_le], by norm_num, by norm_num, by erw [q2]; norm_num, .inl rfl⟩ o1 o2 s1 s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by field_simp; ring) hz
      (by norm_num; linarith only [h]) (by norm_num) (by norm_num)
    have r := ctrOK_spec Small.ctr5 ht hz
    have k := SC.Q5 Small.sc_ok t0 t2 h
    rw [ta] at k
    unfold fracS
    obtain ⟨f1, f2, -, -, l1, e⟩ := (Small.mcert5 b).near ht hz S.fs S.fy S.s1 S.es S.gs S.y1 S.ey S.gy
    exact frac_core b (h := 29220 / 10000) HE hE fa fx a0 a1 x1 hW f1 f2 (l1.trans (by norm_num)) (e.trans (by norm_num)) (by have := r.1; norm_num at this ⊢; linarith only [this]) (r.2.trans (by norm_num)) (by norm_num) (by norm_num)
      (by linarith only [h]) k

end Mathri.Special.GammaIncInv.F64
