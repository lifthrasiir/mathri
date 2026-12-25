/-
**The binary64 `comp_ellint_1` is within `32` ulp** (`kF_spec`), with no axiom: Gauss's theorem
(`Mathri.Real.ellK_eq`), the complementary modulus within `4.01·2^-53`, relative (`comp_near`), the
iteration on it (`Mathri.Special.Agm.it_ok`, `itK_ok`), and one division: within `23·2^-53`, relative, in all
(`kV_rel`).
-/
module

public import Mathri.Special.CompEllint1.F64.Fn
public import Mathri.Special.CompEllint1.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.Special.Asech.F64.Spec
import Mathri.Special.F32.Via64
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.CompEllint1

open Mathri.F64 Mathri.Special.Agm Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The bounds of the ratio after each step, from `2^28`. -/
noncomputable def chK : List ℝ :=
  [8193, 46, 7 / 2, 39 / 32, 2059 / 2048, 262145 / 262144, 4398046511113 / 4398046511104]

theorem chK_ok : Chain (1 / 2 ^ 60) chK (2 ^ 28) := by
  unfold chK
  simp only [Chain]
  norm_num

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem m900 {v : ℝ} (h : 1 / 2 ^ 60 ≤ v) : (2 : ℝ) ^ (-900 : ℤ) ≤ |v| := by
  refine (le_trans ?_ h).trans (le_abs_self v)
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- The complementary modulus. -/
theorem comp_near {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (compV x) ∧ NearU (4 + 1 / 2 ^ 9) (val (compV x)) (√(1 - val x ^ 2)) ∧
      1 / 2 ^ 27 ≤ √(1 - val x ^ 2) ∧ √(1 - val x ^ 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have l1 := Mathri.Special.Asech.lt_one_le (onGrid_val hx) h2
  have l2 : -val x ≤ 1 - 1 / 2 ^ 53 := by
    have := Mathri.Special.Asech.lt_one_le (onGrid_val (neg_fin hx)) (by rw [val_neg hx]; linarith only [h1])
    rwa [val_neg hx] at this
  have big : (2 : ℝ) ≤ 2 ^ 64 := by norm_num
  obtain ⟨f1, v1⟩ := sub_ok w1.1 hx (by
    rw [w1.2, abs_of_pos (by linarith only [h2])]; linarith only [h1, big])
  obtain ⟨f2, v2⟩ := add_ok w1.1 hx (by
    rw [w1.2, abs_of_pos (by linarith only [h1])]; linarith only [h2, big])
  rw [w1.2] at v1 v2
  have e60 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53 := by norm_num
  have n1 := near_rn (z := 1 - val x) (m900 (by linarith only [l1, e60]))
  have n2 := near_rn (z := 1 + val x) (m900 (by linarith only [l2, e60]))
  rw [← v1] at n1
  rw [← v2] at n2
  have n3 := n1.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2
  -- `t = (1 - v)(1 + v)`
  have ht : 1 / 2 ^ 53 ≤ (1 - val x) * (1 + val x) := by
    rcases le_total 0 (val x) with h0 | h0
    · have := mul_le_mul (show 1 / 2 ^ 53 ≤ 1 - val x by linarith only [l1])
        (show 1 ≤ 1 + val x by linarith only [h0]) (by norm_num) (by linarith only [h2])
      rwa [mul_one] at this
    · have := mul_le_mul (show 1 ≤ 1 - val x by linarith only [h0])
        (show 1 / 2 ^ 53 ≤ 1 + val x by linarith only [l2]) (by positivity) (by linarith only [h2])
      rwa [one_mul] at this
  have ht1 : (1 - val x) * (1 + val x) ≤ 1 := by
    have := sq_nonneg (val x); linarith only [this]
  have hp : 0 < (1 - val x) * (1 + val x) := lt_of_lt_of_le (by positivity) ht
  set p := val (d64 0x3ff0000000000000 - x) * val (d64 0x3ff0000000000000 + x)
  have b3 : (1 - val x) * (1 + val x) / 2 ≤ p ∧ p ≤ 2 := by
    unfold NearU at n3; rw [abs_of_pos hp] at n3
    have k := mul_le_mul_of_nonneg_right (show (1 + 1 / 2 ^ 40 + (1 + 1 / 2 ^ 40) + 1 / 2 ^ 40) / 2 ^ 53 ≤
      (1 / 2 : ℝ) by norm_num) hp.le
    obtain ⟨a1, a2⟩ := abs_le.1 n3
    constructor <;> linarith only [a1, a2, k, hp, ht1]
  have e54 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53 / 2 := by norm_num
  have hp0 : 1 / 2 ^ 60 ≤ p := by linarith only [b3.1, ht, e54]
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp0
  obtain ⟨f3, v3⟩ := mul_ok f1 f2 (show |p| ≤ 2 ^ 64 by
    rw [abs_of_pos pp]; exact b3.2.trans big)
  have n4 := near_rn (z := p) (m900 hp0)
  rw [← v3] at n4
  have n5 := n3.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4
  have q0 : 0 < val ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x)) ∧
      1 / 2 ^ 60 ≤ val ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x)) := by
    unfold NearU at n4; rw [abs_of_pos pp] at n4
    have k := mul_le_mul_of_nonneg_right (show (1 + 1 / 2 ^ 40) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) pp.le
    have a1 := (abs_le.1 n4).1
    have e : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 53 / 4 := by norm_num
    constructor <;> linarith only [a1, k, pp, b3.1, ht, e]
  have n6 := n5.sqrt (by norm_num) (by norm_num) hp.le
  have n7 := near_rn (z := √(val ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x)))) (m900 (by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ q0.2); norm_num))
  rw [← sqrt_val f3 q0.1.le] at n7
  rw [show 1 - val x ^ 2 = (1 - val x) * (1 + val x) by ring]
  refine ⟨sqrt_fin f3 q0.1.le,
    (n6.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7).mono (by norm_num), ?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) ht)
  · exact Real.sqrt_le_one.2 ht1

/-- The iteration from `1` and a complementary modulus. -/
theorem itK_ok {b : Binary64} {c : ℝ} (fb : Fin64 b) (n : NearU (4 + 1 / 2 ^ 9) (val b) c)
    (c0 : 1 / 2 ^ 27 ≤ c) (c1 : c ≤ 1) :
    Fin64 (itV false 7 (d64 0x3ff0000000000000) b) ∧
      |val (itV false 7 (d64 0x3ff0000000000000) b) - agmR 1 c| ≤ 21 / 2 ^ 53 * agmR 1 c := by
  have pc : 0 < c := lt_of_lt_of_le (by positivity) c0
  unfold NearU at n
  rw [abs_of_pos pc] at n
  have k := mul_le_mul_of_nonneg_right (show (4 + 1 / 2 ^ 9) / 2 ^ 53 ≤ (1 / 2 : ℝ) by norm_num) pc.le
  obtain ⟨a1, a2⟩ := abs_le.1 n
  have b0 : 1 / 2 ^ 28 ≤ val b := by linarith only [a1, k, c0]
  have b1 : val b ≤ 2 := by linarith only [a2, k, c1]
  have e1 : (2 : ℝ) ^ (-(28 : ℤ)) = 1 / 2 ^ 28 := by norm_num
  have hv := w1.2
  obtain ⟨f, h⟩ := it_ok (s := false) (τ := 1 / 2 ^ 60) (by positivity) (by norm_num) chK (2 ^ 28)
    28 1 (d64 0x3ff0000000000000) b (by simp [chK]) chK_ok (by simp [chK, Lim]) (by norm_num)
    (by norm_num) ⟨w1.1, by rw [hv, e1]; norm_num, by rw [hv]; norm_num⟩
    ⟨fb, by rw [e1]; exact b0, b1.trans (by norm_num)⟩
    (by rw [hv]; linarith only [b0]) (by rw [hv]; linarith only [b1])
  rw [show chK.length = 7 from rfl, hv] at h
  rw [show chK.length = 7 from rfl] at f
  refine ⟨f, ?_⟩
  have p := agmR_perturb (x := 1) (x' := 1) (δ := (4 + 1 / 2 ^ 9) / 2 ^ 53) (by positivity)
    (by norm_num) (by norm_num) n
  have hF : 0 ≤ agmR 1 c := NNReal.coe_nonneg _
  simp only [stepErr, Bool.false_eq_true, ite_false] at h
  push_cast at h
  have h1 := abs_sub_le (val (itV false 7 (d64 0x3ff0000000000000) b)) (agmR 1 (val b)) (agmR 1 c)
  have h2 := (abs_le.1 p).2
  linarith only [h, p, h1, h2, hF]

theorem half_pi : Fin64 (d64 0x3ff921fb54442d18) ∧
    |val (d64 0x3ff921fb54442d18) - Real.pi / 2| ≤ 1 / 2 ^ 53 * (Real.pi / 2) := by
  have h := of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312)
    (by decide +kernel)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  push_cast
  rw [abs_le]; constructor <;> linarith only [p1, p2]

/-- A quotient of nearby reals. -/
private theorem quot {C P m F : ℝ} (hP : 0 < P) (hF : 0 < F) (hC : |C - P| ≤ 1 / 2 ^ 53 * P)
    (hm : |m - F| ≤ 21 / 2 ^ 53 * F) : |C / m - P / F| ≤ (22 + 1 / 2 ^ 20) / 2 ^ 53 * (P / F) := by
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have pm : 0 < m := by linarith only [m1, hF]
  have hK : 0 < P / F := div_pos hP hF
  rw [show C / m - P / F = ((C - P) - P / F * (m - F)) / m by field_simp; ring, abs_div, abs_of_pos pm,
    div_le_iff₀ pm]
  have h1 := abs_sub (C - P) (P / F * (m - F))
  rw [abs_mul, abs_of_pos hK] at h1
  have h2 := mul_le_mul_of_nonneg_left hm hK.le
  have e : P / F * F = P := div_mul_cancel₀ _ hF.ne'
  have h3 := mul_le_mul_of_nonneg_left (show (1 - 21 / 2 ^ 53) * F ≤ m by linarith only [m1])
    (show 0 ≤ (22 + 1 / 2 ^ 20) / 2 ^ 53 * (P / F) by positivity)
  have e2 : P / F * (21 / 2 ^ 53 * F) = 21 / 2 ^ 53 * P := by
    rw [show P / F * (21 / 2 ^ 53 * F) = 21 / 2 ^ 53 * (P / F * F) by ring, e]
  have e3 : (22 + 1 / 2 ^ 20) / 2 ^ 53 * (P / F) * ((1 - 21 / 2 ^ 53) * F) =
      (22 + 1 / 2 ^ 20) / 2 ^ 53 * (1 - 21 / 2 ^ 53) * P := by
    rw [show (22 + 1 / 2 ^ 20) / 2 ^ 53 * (P / F) * ((1 - 21 / 2 ^ 53) * F) =
      (22 + 1 / 2 ^ 20) / 2 ^ 53 * (1 - 21 / 2 ^ 53) * (P / F * F) by ring, e]
  rw [e2] at h2
  rw [e3] at h3
  linarith only [h1, h2, h3, hC, hP]

/-- **The kernel**, relative; and the size of `K`. -/
theorem kV_rel {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) :
    Fin64 (kV x) ∧ |val (kV x) - ellK (val x)| ≤ 24 / 2 ^ 53 * ellK (val x) ∧
      1 ≤ ellK (val x) ∧ ellK (val x) ≤ 2 ^ 28 := by
  obtain ⟨fb, n, c0, c1⟩ := comp_near hx h
  obtain ⟨fm, hm⟩ := itK_ok fb n c0 c1
  obtain ⟨fC, hC⟩ := half_pi
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_lt_d2
  have pc : 0 < √(1 - val x ^ 2) := lt_of_lt_of_le (by positivity) c0
  have F1 : agmR 1 (√(1 - val x ^ 2)) ≤ 1 := by
    have := agmR_le_max zero_le_one pc.le; rwa [max_eq_left c1] at this
  have F0 : 1 / 2 ^ 27 ≤ agmR 1 (√(1 - val x ^ 2)) := by
    have := min_le_agmR zero_le_one pc.le; rw [min_eq_right c1] at this; exact c0.trans this
  rw [ellK_eq h, show Real.pi / (2 * agmR 1 (√(1 - val x ^ 2))) =
    Real.pi / 2 / agmR 1 (√(1 - val x ^ 2)) by rw [div_div]]
  unfold kV
  generalize agmR 1 (√(1 - val x ^ 2)) = F at hm F0 F1 ⊢
  generalize itV false 7 (d64 0x3ff0000000000000) (compV x) = m at fm hm ⊢
  have hF : 0 < F := lt_of_lt_of_le (by positivity) F0
  have hP : 0 < Real.pi / 2 := by linarith only [pi3]
  have q := quot hP hF hC hm
  have K1 : 1 ≤ Real.pi / 2 / F := by rw [le_div_iff₀ hF]; linarith only [F1, pi3]
  have K2 : Real.pi / 2 / F ≤ 2 ^ 28 := by rw [div_le_iff₀ hF]; linarith only [F0, pi4]
  have pm : 0 < val m := by linarith only [(abs_le.1 hm).1, hF]
  generalize Real.pi / 2 / F = K at q K1 K2 ⊢
  obtain ⟨q1, q2⟩ := abs_le.1 q
  have z0 : 0 < val (d64 0x3ff921fb54442d18) / val m := by linarith only [q1, K1]
  obtain ⟨f, v⟩ := div_ok fC fm pm.ne' (by
    rw [abs_of_pos z0]
    have : (2 : ℝ) ^ 28 * 2 ≤ 2 ^ 64 := by norm_num
    linarith only [q2, K1, K2, this])
  refine ⟨f, ?_, K1, K2⟩
  have r := near_rn (z := val (d64 0x3ff921fb54442d18) / val m) (m900 (by
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
    linarith only [q1, K1, this]))
  rw [← v] at r
  unfold NearU at r
  rw [abs_of_pos z0] at r
  have t := abs_sub_le (val (d64 0x3ff921fb54442d18 / m)) (val (d64 0x3ff921fb54442d18) / val m) K
  linarith only [t, r, q, q2, K1]

/-- Below `1` the program is its kernel. -/
theorem kF_lt {x : Binary64} (hx : Fin64 x) (h : |val x| < 1) : kF x = kV x := by
  obtain ⟨fa, va⟩ := absW_fin hx
  unfold kF
  rw [ite_eq_left ((lt_iff fa w1.1).2 (by rw [w1.2, va]; exact h))]

/-- **`comp_ellint_1`** is within `32` ulp. -/
theorem kF_spec : KSpec64 kF 5 := by
  have w2 : Fin64 (d64 0x3ff0000000000001) ∧ val (d64 0x3ff0000000000001) = 1 + 1 / 2 ^ 52 := by
    have := of_decodes (w := 0x3ff0000000000001) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_⟩
  · rw [kF_lt hx h]
    obtain ⟨f, k, k1, -⟩ := kV_rel hx h
    refine ⟨f, k.trans ?_⟩
    have u := ulp_ge (ellK (val x))
    rw [abs_of_pos (by linarith only [k1]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
    rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
    linarith only [u, k1]
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold kF
    rw [ite_eq_right (by rw [lt_iff fa w1.1, w1.2, va, h]; exact lt_irrefl _),
      ite_eq_left ((lt_iff fa w2.1).2 (by rw [w2.2, va, h]; norm_num))]
    rfl
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold kF
    rw [ite_eq_right (by rw [lt_iff fa w1.1, w1.2, va]; exact not_lt.2 h.le), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · rw [lt_iff fa w2.1, w2.2, not_lt]
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fa) 0 (by
        rw [va, zpow_zero, abs_abs]; exact h.le)
      rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hn
      rw [← va, hn] at h
      have a1 : (2 : ℝ) ^ 52 < n := by linarith only [h]
      have b1 : (2 : ℤ) ^ 52 < n := by exact_mod_cast a1
      have b2 : (2 : ℤ) ^ 52 + 1 ≤ n := b1
      have a2 : (2 : ℝ) ^ 52 + 1 ≤ n := by exact_mod_cast b2
      rw [hn]; linarith only [a2]
  · rcases cases64 x with h | rfl | rfl | h
    · exact absurd h hx
    · unfold kF; rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
      exact sp64_isNaN_nan
    · unfold kF; rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel)]
      exact sp64_isNaN_nan
    · have hn := absW_nan h
      unfold kF
      rw [ite_eq_right (ExecFloat.Binary.not_lt_of_isNaN (Or.inl hn)),
        ite_eq_right (ExecFloat.Binary.not_lt_of_isNaN (Or.inl hn))]
      exact sp64_isNaN_nan

end Mathri.Special.CompEllint1
