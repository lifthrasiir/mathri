/-
The parts of `lgL_spec` (`AccL`): the value `wsval` of a word and its fixed point (`wFix_spec`),
the zero cells' cover of the dropped cells of `p0`, Lipschitz and reflection facts of `lgam`, and
the bound of the cells.
-/
module

public import Mathri.Lgamma.F64.CR.AccLn
public import Mathri.Lgamma.F64.Cert.Low
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.AccG
import Mathri.Lgamma.F64.CR.AccStir
import Mathri.Lgamma.F64.CR.AccLow
import Mathri.Lgamma.F64.Convex

@[expose] public section

namespace Mathri.Lgamma

open Set
open Mathri.Erf (dq)

set_option exponentiation.threshold 2000

/-- The value of the binary64 word `w`. -/
noncomputable def wsval (w : ℕ) : ℝ := (if (wME w).1 then -1 else 1) * wval w

/-! ## The fixed point of a word -/

theorem wME_M_lt (w : ℕ) : (wME w).2.1 < 2 ^ 53 := by
  unfold wME
  dsimp only
  have : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  split_ifs <;> omega

theorem wval_nonneg (w : ℕ) : 0 ≤ wval w := by
  unfold wval
  positivity

theorem abs_wsval (w : ℕ) : |wsval w| = wval w := by
  unfold wsval
  split_ifs <;> simp [abs_of_nonneg (wval_nonneg w)]

private theorem ofME_abs (M : ℕ) (e : ℤ) :
    |((ofME false M e : ℤ) : ℝ) - 2 ^ 192 * (M * 2 ^ e)| ≤ 1 ∧
      (-192 ≤ e → ((ofME false M e : ℤ) : ℝ) = 2 ^ 192 * (M * 2 ^ e)) := by
  unfold ofME
  dsimp only
  simp only [Bool.false_eq_true, ite_false]
  by_cases h : 0 ≤ e + 192
  · rw [ite_eq_left h]
    have e1 : (((M * 2 ^ (e + 192).toNat : ℕ) : ℤ) : ℝ) = 2 ^ 192 * (M * 2 ^ e) := by
      have h2 : (2 : ℝ) ^ (e + 192).toNat = 2 ^ e * 2 ^ 192 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h, zpow_add₀ (by norm_num)]; norm_num
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2]
      ring
    rw [e1, sub_self, abs_zero]
    exact ⟨zero_le_one, fun _ => rfl⟩
  · rw [ite_eq_right h]
    refine ⟨?_, fun h' => absurd (by omega : 0 ≤ e + 192) h⟩
    set k := (-(e + 192)).toNat with hk
    have hkE : ((k : ℕ) : ℤ) = -(e + 192) := Int.toNat_of_nonneg (by omega)
    have e2 : 2 ^ 192 * ((M : ℝ) * 2 ^ e) = M / 2 ^ k := by
      have h2 : (2 : ℝ) ^ e = 1 / 2 ^ k / 2 ^ 192 := by
        have : e = -(k : ℤ) - 192 := by omega
        rw [this, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, one_div]; norm_num
      rw [h2]; field_simp
    rw [e2, Int.cast_natCast]
    have h1 : M / 2 ^ k * 2 ^ k ≤ M := Nat.div_mul_le_self _ _
    have h2 : M < M / 2 ^ k * 2 ^ k + 2 ^ k := Nat.lt_div_mul_add (by positivity)
    have c1 : ((M / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ M := by exact_mod_cast h1
    have c2 : (M : ℝ) < ((M / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k := by exact_mod_cast h2
    have d1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).2 c1
    have d2 : (M : ℝ) / 2 ^ k < ((M / 2 ^ k : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity), add_mul, one_mul]; exact c2
    rw [abs_le]; constructor <;> linarith only [d1, d2]

/-- The fixed point of a word is within one unit of its value, and exact from `2^-139` on. -/
theorem wFix_spec (w : ℕ) :
    |(wFix w : ℝ) - 2 ^ 192 * wsval w| ≤ 1 ∧
      ((1 : ℝ) / 2 ^ 139 ≤ |wsval w| → (wFix w : ℝ) = 2 ^ 192 * wsval w) := by
  have hM := wME_M_lt w
  have hw : wval w = (wME w).2.1 * 2 ^ (wME w).2.2 := rfl
  obtain ⟨h1, h2⟩ := ofME_abs (wME w).2.1 (wME w).2.2
  have hneg : ofME true (wME w).2.1 (wME w).2.2 = -ofME false (wME w).2.1 (wME w).2.2 := by
    unfold ofME; simp
  have hexp : (1 : ℝ) / 2 ^ 139 ≤ |wsval w| → -192 ≤ (wME w).2.2 := by
    intro h
    rw [abs_wsval, hw] at h
    by_contra hc
    have e1 : (2 : ℝ) ^ (wME w).2.2 ≤ 2 ^ (-193 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e2 : (((wME w).2.1 : ℕ) : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hM.le
    have e3 := mul_le_mul e2 e1 (by positivity) (by positivity)
    have e4 : (2 : ℝ) ^ 53 * 2 ^ (-193 : ℤ) < 1 / 2 ^ 139 := by norm_num
    exact absurd (h.trans e3) (not_le.2 e4)
  unfold wFix
  have hsv : wsval w = (if (wME w).1 then -1 else 1) * wval w := rfl
  cases hs : (wME w).1
  · rw [hs] at hsv
    simp only [Bool.false_eq_true, ite_false, one_mul] at hsv
    rw [hsv, hw]
    exact ⟨h1, fun h => h2 (hexp (by rw [hsv, hw]; exact h))⟩
  · rw [hs] at hsv
    simp only [ite_true] at hsv
    have e : 2 ^ 192 * wsval w = -(2 ^ 192 * ((wME w).2.1 * 2 ^ (wME w).2.2)) := by
      rw [hsv, hw]; ring
    rw [hneg, e, Int.cast_neg]
    refine ⟨?_, fun h => ?_⟩
    · rw [neg_sub_neg, abs_sub_comm]; exact h1
    · rw [h2 (hexp h)]

/-! ## The zero cells cover p0's -/

private theorem zc_cover_check :
    ((F64.Data.zc.drop 2).all fun z => F64.CR.AccData.zcells.any fun y =>
      decide (((y.getD 1 0 - y.getD 2 0 : ℤ) : ℚ) ≤
          (dq z.ch - dq z.rw) * 2 ^ (192 + (y.getD 0 0).toNat)) &&
        decide ((dq z.ch + dq z.rw) * 2 ^ (192 + (y.getD 0 0).toNat) ≤
          ((y.getD 1 0 + y.getD 2 0 : ℤ) : ℚ))) = true := by
  decide +kernel

/-- Missing every zero cell of the accurate path, `x` is outside p0's zero cells. -/
theorem zc_miss {x : ℝ} {xf : ℤ} (hx : (xf : ℝ) = 2 ^ 192 * x)
    (hm : ∀ y ∈ F64.CR.AccData.zcells, zEval y xf = none) :
    ∀ z ∈ F64.Data.zc.drop 2, (dq z.rw : ℝ) < |x - dq z.ch| := by
  intro z hz
  have h := zc_cover_check
  rw [List.all_eq_true] at h
  have h1 := h z hz
  rw [List.any_eq_true] at h1
  obtain ⟨y, hy, h2⟩ := h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨a, b⟩ := h2
  have a' := (Rat.cast_le (K := ℝ)).2 a
  have b' := (Rat.cast_le (K := ℝ)).2 b
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_add,
    Rat.cast_ofNat] at a' b'
  set s := (y.getD 0 0).toNat with hs
  have hn := hm y hy
  unfold zEval at hn
  dsimp only at hn
  rw [ite_eq_left_iff] at hn
  have hlt : y.getD 2 0 < |xf * 2 ^ s - y.getD 1 0| := by
    by_contra hc
    exact Option.some_ne_none _ (hn hc)
  by_contra hc
  rw [not_lt, abs_le] at hc
  obtain ⟨c1, c2⟩ := hc
  have hp : (0 : ℝ) < 2 ^ (192 + s) := by positivity
  have e : (2 : ℝ) ^ (192 + s) * x = xf * 2 ^ s := by
    rw [pow_add, hx]; ring
  have m1 := mul_le_mul_of_nonneg_right
    (show (dq z.ch : ℝ) - dq z.rw ≤ x by linarith only [c1]) hp.le
  have m2 := mul_le_mul_of_nonneg_right
    (show x ≤ (dq z.ch : ℝ) + dq z.rw by linarith only [c2]) hp.le
  rw [mul_comm x] at m1 m2
  rw [e] at m1 m2
  have k : |((xf * 2 ^ s - y.getD 1 0 : ℤ) : ℝ)| ≤ (y.getD 2 0 : ℝ) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, abs_le]
    push_cast at a' b'
    constructor <;> linarith only [a', b', m1, m2]
  have k' : |xf * 2 ^ s - y.getD 1 0| ≤ y.getD 2 0 := by exact_mod_cast k
  exact absurd hlt (not_lt.2 k')

/-! ## Facts about `log Γ` -/

theorem lgam_pos_eq {x : ℝ} (hx : 0 < x) : lgam x = Real.log (Real.Gamma x) := by
  rw [lgam, abs_of_pos (Real.Gamma_pos_of_pos hx)]

/-- The slopes of `log Γ` on `(0, ∞)` increase. -/
private theorem slope3 {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (lgam b - lgam a) * (c - b) ≤ (lgam c - lgam b) * (b - a) := by
  have h := lgam_convex_pos.slope_mono_adjacent (show a ∈ Ioi (0 : ℝ) from ha)
    (show c ∈ Ioi (0 : ℝ) from ha.trans (hab.trans hbc)) hab hbc
  exact (div_le_div_iff₀ (by linarith only [hab]) (by linarith only [hbc])).1 h

/-- `log Γ` on `(1/2, 3/2)` has slope at most `6`. -/
theorem lgam_lip {u v : ℝ} (hu : 1 / 2 < u) (huv : u ≤ v) (hv : v < 3 / 2) :
    |Real.log (Real.Gamma v) - Real.log (Real.Gamma u)| ≤ 6 * (v - u) := by
  have u0 : 0 < u := by linarith only [hu]
  have v0 : 0 < v := by linarith only [hu, huv]
  rw [← lgam_pos_eq u0, ← lgam_pos_eq v0]
  rcases eq_or_lt_of_le huv with h | h
  · rw [h, sub_self, sub_self, abs_zero, mul_zero]
  have l1 : lgam 1 = 0 := by rw [lgam_pos_eq one_pos, Real.Gamma_one, Real.log_one]
  have l2 : lgam 2 = 0 := by rw [lgam_pos_eq two_pos, Real.Gamma_two, Real.log_one]
  have l3 : lgam 3 = Real.log 2 := by
    rw [lgam_pos_eq (by norm_num), show (3 : ℝ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have lh : 0 ≤ lgam (1 / 2) := by
    rw [lgam_pos_eq (by norm_num), Real.Gamma_one_half_eq]
    refine Real.log_nonneg (Real.one_le_sqrt.2 ?_)
    linarith only [Real.pi_gt_three]
  have l54 : lgam (5 / 4) ≤ 0 := by
    have s := slope3 (a := 1) (b := 5 / 4) (c := 2) one_pos (by norm_num) (by norm_num)
    rw [l1, l2] at s
    linarith only [s]
  have lq : lgam (1 / 4) ≤ Real.log 4 := by
    have e : Real.Gamma (1 / 4) = 4 * Real.Gamma (5 / 4) := by
      have h1 := Real.Gamma_add_one (s := 1 / 4) (by norm_num)
      rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h1
      rw [h1]; ring
    have g0 : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    rw [lgam_pos_eq (by norm_num), e, Real.log_mul (by norm_num) g0.ne',
      ← lgam_pos_eq (show (0 : ℝ) < 5 / 4 by norm_num)]
    linarith only [l54]
  have log4 : Real.log 4 ≤ 3 / 2 := by
    have e : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith only [e, this]
  have log2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  have log20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have a1 := slope3 (a := 1 / 4) (b := 1 / 2) (c := u) (by norm_num) (by norm_num) hu
  have a2 := slope3 (a := 1 / 2) (b := u) (c := v) (by norm_num) hu h
  have b1 := slope3 (a := u) (b := v) (c := 2) u0 h (by linarith only [hv])
  have b2 := slope3 (a := v) (b := 2) (c := 3) v0 (by linarith only [hv]) (by norm_num)
  rw [l2] at b1 b2
  rw [l3, sub_zero] at b2
  have e32 : (3 : ℝ) - 2 = 1 := by norm_num
  rw [e32, mul_one] at b2
  -- the upper slope
  have up : lgam v - lgam u ≤ Real.log 2 * (v - u) := by
    have h1 : 0 - lgam v ≤ Real.log 2 * (2 - v) := by linarith only [b2]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h] : (0 : ℝ) ≤ v - u)
    have h3 : (lgam v - lgam u) * (2 - v) ≤ (Real.log 2 * (v - u)) * (2 - v) := by
      linarith only [b1, h2]
    exact le_of_mul_le_mul_right h3 (by linarith only [hv])
  -- the lower slope
  have low : -6 * (v - u) ≤ lgam v - lgam u := by
    have h1 : -(3 / 2) * 4 * (u - 1 / 2) ≤ lgam u - lgam (1 / 2) := by
      have h2 : -(3 / 2) * (u - 1 / 2) ≤ (lgam (1 / 2) - lgam (1 / 4)) * (u - 1 / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hu])
        linarith only [lh, lq, log4]
      have h3 : (lgam u - lgam (1 / 2)) * (1 / 2 - 1 / 4) = (lgam u - lgam (1 / 2)) / 4 := by ring
      linarith only [a1, h2, h3]
    have h4 := mul_le_mul_of_nonneg_right h1 (by linarith only [h] : (0 : ℝ) ≤ v - u)
    have h5 : (-6 * (v - u)) * (u - 1 / 2) ≤ (lgam v - lgam u) * (u - 1 / 2) := by
      linarith only [a2, h4]
    exact le_of_mul_le_mul_right h5 (by linarith only [hu])
  rw [abs_le]
  have h6 := mul_le_mul_of_nonneg_right log2 (by linarith only [h] : (0 : ℝ) ≤ v - u)
  have h7 := mul_nonneg log20 (by linarith only [h] : (0 : ℝ) ≤ v - u)
  constructor <;> linarith only [up, low, h6, h7]

/-- **The reflection** on `log |Γ|`: with `t = x - round x ≠ 0` and `x < 0`. -/
theorem lgam_refl {x t : ℝ} {n : ℤ} (hx : x < 0) (ht : x = t + n) (ht0 : t ≠ 0)
    (ht1 : |t| ≤ 1 / 2) :
    lgam x = Real.log (Real.Gamma (1 + t)) + Real.log (Real.Gamma (1 - t)) - Real.log |t| -
      Real.log (Real.Gamma (1 - x)) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht1
  have g1 : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by linarith only [t1])
  have g2 : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos (by linarith only [t2])
  have g3 : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith only [hx])
  have hrx := Real.Gamma_mul_Gamma_one_sub x
  have hrt := Real.Gamma_mul_Gamma_one_sub t
  have e1 : Real.Gamma (1 + t) = t * Real.Gamma t := by
    rw [add_comm]; exact Real.Gamma_add_one ht0
  have e2 : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * t)| := by
    have : Real.pi * x = Real.pi * t + n * Real.pi := by rw [ht]; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin : Real.sin (Real.pi * t) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    have hm' : (m : ℝ) = t := by
      have := mul_right_cancel₀ Real.pi_ne_zero (show (m : ℝ) * Real.pi = t * Real.pi by
        rw [hm]; ring)
      exact this
    have h1 : |(m : ℝ)| < 1 := by rw [hm']; linarith only [ht1]
    have h2 : |m| < 1 := by exact_mod_cast h1
    have h3 : m = 0 := Int.abs_lt_one_iff.1 h2
    exact ht0 (by rw [← hm', h3, Int.cast_zero])
  have hs : 0 < |Real.sin (Real.pi * t)| := abs_pos.2 hsin
  have a1 : |Real.Gamma x| * Real.Gamma (1 - x) = Real.pi / |Real.sin (Real.pi * t)| := by
    have := congrArg abs hrx
    rwa [abs_mul, abs_of_pos g3, abs_div, abs_of_pos Real.pi_pos, e2] at this
  have a2 : Real.Gamma (1 + t) * Real.Gamma (1 - t) =
      |t| * (Real.pi / |Real.sin (Real.pi * t)|) := by
    have := congrArg abs hrt
    rw [abs_mul, abs_of_pos g2, abs_div, abs_of_pos Real.pi_pos] at this
    rw [← abs_of_pos g1, e1, abs_mul, mul_assoc, this]
  have hGx : |Real.Gamma x| = Real.Gamma (1 + t) * Real.Gamma (1 - t) /
      (|t| * Real.Gamma (1 - x)) := by
    have ht' : 0 < |t| := abs_pos.2 ht0
    rw [eq_div_iff (mul_pos ht' g3).ne', a2, ← a1]; ring
  have ht' : 0 < |t| := abs_pos.2 ht0
  rw [lgam, hGx, Real.log_div (mul_pos g1 g2).ne' (mul_pos ht' g3).ne',
    Real.log_mul g1.ne' g2.ne', Real.log_mul ht'.ne' g3.ne']
  ring

/-! ## The paths -/

/-- The cell of an `a` near `1` or `2` is the cell at that center. -/
private theorem gIdx_near {a c : ℕ} (hc : c = 1 ∨ c = 2)
    (h1 : c * 2 ^ 192 - 2 ^ 187 ≤ a) (h2 : a ≤ c * 2 ^ 192 + 2 ^ 187) :
    ((gIdx a).1 = 8 ∨ (gIdx a).1 = 16) ∧ (gIdx a).2 = (a : ℤ) - (c * 2 ^ 192 : ℕ) := by
  have key : ∀ p q i e i' : ℕ, Nat.log2 a = p → a / 2 ^ (p - 4) = q → (q - 16 + 1) / 2 = i →
      (if i = 8 then p + 1 - 191 else p - 191) = e → (if i = 8 then 0 else i) = i' →
      gIdx a = (8 * e + i', (a : ℤ) - ((8 + i') * 2 ^ (e + 188) : ℕ)) := by
    intro p q i e i' hp hq hi he hi'
    unfold gIdx
    simp only [hp, hq, hi, he, hi']
  have ha : a ≠ 0 := by
    rcases hc with rfl | rfl <;> omega
  have hlog : ∀ p : ℕ, 2 ^ p ≤ a → a < 2 ^ (p + 1) → Nat.log2 a = p := fun p u v =>
    (Nat.log2_eq_iff ha).2 ⟨u, v⟩
  rcases hc with rfl | rfl
  · rcases Nat.lt_or_ge a (2 ^ 192) with h | h
    · have hp := hlog 191 (by omega) (by omega)
      have hq : a / 2 ^ (191 - 4) = 31 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [key 191 31 8 1 0 hp hq (by norm_num) (by norm_num) (by norm_num)]
      exact ⟨.inl rfl, by norm_num⟩
    · have hp := hlog 192 (by omega) (by omega)
      have hq : a / 2 ^ (192 - 4) = 16 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [key 192 16 0 1 0 hp hq (by norm_num) (by norm_num) (by norm_num)]
      exact ⟨.inl rfl, by norm_num⟩
  · rcases Nat.lt_or_ge a (2 ^ 193) with h | h
    · have hp := hlog 192 (by omega) (by omega)
      have hq : a / 2 ^ (192 - 4) = 31 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [key 192 31 8 2 0 hp hq (by norm_num) (by norm_num) (by norm_num)]
      exact ⟨.inr rfl, by norm_num⟩
    · have hp := hlog 193 (by omega) (by omega)
      have hq : a / 2 ^ (193 - 4) = 16 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [key 193 16 0 2 0 hp hq (by norm_num) (by norm_num) (by norm_num)]
      exact ⟨.inr rfl, by norm_num⟩

/-- The cell of `a`, relative near `1` and `2`. -/
theorem cell_bound {a : ℕ} {x : ℝ} (ha : (a : ℝ) = 2 ^ 192 * x) (h1 : 1 / 2 ≤ x)
    (h2 : x < 32) (hx1 : 1 / 2 ^ 53 ≤ |x - 1|) (hx2 : 1 / 2 ^ 53 ≤ |x - 2|) :
    |(gEval a : ℝ) / 2 ^ 192 - lgam x| ≤ |lgam x| / 2 ^ 124 := by
  have hp : (0 : ℝ) < 2 ^ 192 := by positivity
  have hxa : (a : ℝ) / 2 ^ 192 = x := by rw [ha]; field_simp
  have x0 : 0 < x := by linarith only [h1]
  have hL : lgam x = Real.log (Real.Gamma x) := lgam_pos_eq x0
  have hdiv : (gEval a : ℝ) / 2 ^ 192 - lgam x =
      ((gEval a : ℝ) - 2 ^ 192 * lgam x) / 2 ^ 192 := by field_simp
  rw [hdiv, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have r1 : 2 ^ 191 ≤ a := by
    have : (2 : ℝ) ^ 191 ≤ a := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left h1 hp.le
      rwa [show (2 : ℝ) ^ 192 * (1 / 2) = 2 ^ 191 by norm_num] at this
    exact_mod_cast this
  have r2 : a < 33 * 2 ^ 192 := by
    have : (a : ℝ) < 33 * 2 ^ 192 := by
      rw [ha, mul_comm]
      exact mul_lt_mul_of_pos_right (by linarith only [h2]) hp
    exact_mod_cast this
  have near : ∀ c : ℕ, c = 1 ∨ c = 2 → |x - c| ≤ 1 / 32 → 1 / 2 ^ 53 ≤ |x - c| →
      |(gEval a : ℝ) - 2 ^ 192 * lgam x| ≤ |lgam x| / 2 ^ 124 * 2 ^ 192 := by
    intro c hc hn hf
    have e192 : (2 : ℝ) ^ 192 * (1 / 32) = 2 ^ 187 := by norm_num
    obtain ⟨n1, n2⟩ := abs_le.1 hn
    have m1 := mul_le_mul_of_nonneg_left n1 hp.le
    have m2 := mul_le_mul_of_nonneg_left n2 hp.le
    have b1 : c * 2 ^ 192 - 2 ^ 187 ≤ a := by
      have : (c : ℝ) * 2 ^ 192 ≤ a + 2 ^ 187 := by
        rw [ha]; linarith only [m1, e192]
      have : c * 2 ^ 192 ≤ a + 2 ^ 187 := by exact_mod_cast this
      omega
    have b2 : a ≤ c * 2 ^ 192 + 2 ^ 187 := by
      have : (a : ℝ) ≤ c * 2 ^ 192 + 2 ^ 187 := by
        rw [ha]; linarith only [m2, e192]
      exact_mod_cast this
    obtain ⟨hk, hz⟩ := gIdx_near hc b1 b2
    obtain ⟨g1, g2⟩ := gEval_spec_rel r1 r2 hk
    rw [hxa, ← hL] at g1 g2
    have hzr : ((gIdx a).2 : ℝ) / 2 ^ 192 = x - c := by
      rw [hz, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat, ha]
      field_simp
    rw [hzr] at g2
    refine g1.trans ?_
    have low : 1 / 2 ^ 55 ≤ |lgam x| := by
      have : (1 : ℝ) / 2 ^ 55 = (1 / 2 ^ 53) / 4 := by norm_num
      rw [this]
      exact (div_le_div_of_nonneg_right hf (by norm_num)).trans g2
    have e1 : (1 : ℝ) / 2 ^ 140 * (2 ^ 192 * |lgam x|) = 2 ^ 52 * |lgam x| := by
      rw [← mul_assoc]; norm_num
    have e2 : |lgam x| / 2 ^ 124 * 2 ^ 192 = 2 ^ 68 * |lgam x| := by
      rw [show (2 : ℝ) ^ 192 = 2 ^ 68 * 2 ^ 124 by rw [← pow_add]]
      field_simp
    have h3 : (2 : ℝ) ≤ 2 ^ 67 * |lgam x| := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity : (0 : ℝ) ≤ 2 ^ 67))
      norm_num
    rw [e1, e2, show (2 : ℝ) ^ 68 = 2 ^ 67 + 2 ^ 67 by norm_num, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) h3
  by_cases n1 : |x - 1| ≤ 1 / 32
  · have h := near 1 (.inl rfl)
    rw [Nat.cast_one] at h
    exact h n1 hx1
  by_cases n2 : |x - 2| ≤ 1 / 32
  · have h := near 2 (.inr rfl)
    rw [Nat.cast_ofNat] at h
    exact h n2 hx2
  have low := lgam_cell_lb h1 (not_le.1 n1) (not_le.1 n2)
  have h := gEval_spec r1 r2
  rw [hxa, ← hL] at h
  refine h.trans ?_
  have h3 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right low (by positivity : (0 : ℝ) ≤ 2 ^ 124)) hp.le
  refine le_trans ?_ h3
  norm_num

/-- `gEval` at `1 + s` for `s` in fixed point within `[-1/2, 1/2]`. -/
theorem gEval_one {a : ℕ} {s : ℝ} (ha : (a : ℝ) / 2 ^ 192 = 1 + s)
    (h1 : -1 / 2 ≤ s) (h2 : s ≤ 1 / 2) :
    |(gEval a : ℝ) - 2 ^ 192 * Real.log (Real.Gamma (1 + s))| ≤ 2 ^ 43 := by
  have hp : (0 : ℝ) < 2 ^ 192 := by positivity
  have ha' : (a : ℝ) = 2 ^ 192 * (1 + s) := by
    rw [← ha]; field_simp
  have r1 : 2 ^ 191 ≤ a := by
    have : (2 : ℝ) ^ 191 ≤ a := by
      rw [ha']
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 + s by linarith only [h1]) hp.le
      rwa [show (2 : ℝ) ^ 192 * (1 / 2) = 2 ^ 191 by norm_num] at this
    exact_mod_cast this
  have r2 : a < 33 * 2 ^ 192 := by
    have : (a : ℝ) < 33 * 2 ^ 192 := by
      rw [ha', mul_comm (33 : ℝ)]
      exact mul_lt_mul_of_pos_left (by linarith only [h2]) hp
    exact_mod_cast this
  have h := gEval_spec r1 r2
  rwa [ha] at h

end Mathri.Lgamma
