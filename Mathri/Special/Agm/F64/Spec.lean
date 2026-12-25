/-
**The binary64 `agm` is within `64` ulp** (`agmF_spec`), with no axiom: the first step is within
`5·2^-53`, relative, on arguments scaled so that nothing leaves the format (`first_ok`), the twelve
after it and the last mean within `51·2^-53` (`Mathri.Special.Agm.it_ok`, on the bounds `ch64` of the ratio
from `2^2098`), and one rounding scales back, where the result may be subnormal.
-/
module

public import Mathri.Special.Agm.F64.Fn
import Mathri.Special.F64.NearU
import Mathri.F64.Ovf
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Agm

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 3000

/-- The bounds of the ratio after each step but the first. -/
private noncomputable def ch64 : List ℝ :=
  [2 ^ 524, 2 ^ 262, 2 ^ 131, 2 ^ 65, 2 ^ 32, 32769, 91, 5, 11 / 8, 519 / 512, 524301 / 524288,
    137438953483 / 137438953472]

private theorem ch64_ok : Chain (1 / 2 ^ 60) ch64 (2 ^ 1049) := by
  unfold ch64
  simp only [Chain]
  norm_num

set_option exponentiation.threshold 5000 in
private theorem first_ratio : (1 + (2 : ℝ) ^ 2098) ^ 2 * (1 + 4 * (5 / 2 ^ 53)) ^ 2 ≤
    4 * 2 ^ 2098 * (2 ^ 1049) ^ 2 := by norm_num

/-- A power of two times a value, within the normal range, is exact. -/
private theorem scale_ok {x c : Binary64} {k : ℤ} (fx : Fin64 x) (fc : Fin64 c) (vc : val c = 2 ^ k)
    (hx : 0 < val x) (h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val x * 2 ^ k)
    (h2 : val x * 2 ^ k ≤ 2 ^ (1023 : ℤ)) : Fin64 (x * c) ∧ val (x * c) = val x * 2 ^ k := by
  have hp : 0 < val x * 2 ^ k := by positivity
  have f := mul_fin fx fc (by rw [vc, abs_of_pos hp]; exact h2)
  refine ⟨f, ?_⟩
  obtain ⟨m, e, hv, hm, -⟩ := onGrid_val fx
  have hw : val x * 2 ^ k = m * 2 ^ (e + k) := by rw [hv, zpow_add₀ (by norm_num)]; ring
  have hg : OnGrid (val x * 2 ^ k) := by
    refine ⟨m, e + k, hw, hm, ?_⟩
    by_contra hc
    have hm' : (m : ℝ) < 2 ^ (53 : ℤ) := by exact_mod_cast (le_abs_self m).trans_lt hm
    rw [hw] at h1
    have h3 := h1.trans_lt (mul_lt_mul_of_pos_right hm' (by positivity : (0 : ℝ) < 2 ^ (e + k)))
    rw [← zpow_add₀ (by norm_num), zpow_lt_zpow_iff_right₀ (by norm_num)] at h3
    omega
  rw [mul_val f, vc, roundAt_of_onGrid hg]

private theorem sqrt_near {x : Binary64} (fx : Fin64 x) (h : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x) :
    Fin64 (ExecFloat.Binary.sqrt x) ∧
      NearU (1 + 1 / 2 ^ 40) (val (ExecFloat.Binary.sqrt x)) (Real.sqrt (val x)) ∧
      (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt (val x) := by
  have p : 0 < val x := lt_of_lt_of_le (by positivity) h
  have l : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt (val x) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← zpow_natCast, ← zpow_mul]; exact h
  refine ⟨sqrt_fin fx p.le, ?_, l⟩
  rw [sqrt_val fx p.le]
  exact near_rn (by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans l)

/-- Half a real above a power of two. -/
private theorem half_le {a b : ℤ} {v : ℝ} (h : a ≤ b - 1) (hv : (2 : ℝ) ^ b ≤ v) :
    (2 : ℝ) ^ a ≤ v / 2 := by
  have h1 : (2 : ℝ) ^ a ≤ 2 ^ (b - 1) := zpow_le_zpow_right₀ (by norm_num) h
  rw [zpow_sub_one₀ (by norm_num)] at h1
  generalize (2 : ℝ) ^ a = p at h1 ⊢
  generalize (2 : ℝ) ^ b = q at h1 hv
  linarith only [h1, hv]

private theorem near2 {k y z : ℝ} (hk : k ≤ 16) (hz : 0 < z) (h : NearU k y z) :
    z / 2 ≤ y ∧ y ≤ 2 * z := by
  unfold NearU at h
  rw [abs_of_pos hz] at h
  have : k / 2 ^ 53 * z ≤ 1 / 2 * z :=
    mul_le_mul_of_nonneg_right (by linarith only [hk]) hz.le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith only [h1, h2, this, hz]

/-- The product step of the first geometric mean. -/
private theorem gm_first {x y S : Binary64} {k : ℤ} (fx : Fin64 x) (fy : Fin64 y) (fS : Fin64 S)
    (vS : val S = 2 ^ k) (hk : -20 ≤ k ∧ k ≤ 580) (lx : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x)
    (ly : (2 : ℝ) ^ (-1074 : ℤ) ≤ val y) (ux : val x * 2 ^ k ≤ 2 ^ (1004 : ℤ))
    (hg : (2 : ℝ) ^ (-807 : ℤ) ≤ 2 ^ k * Real.sqrt (val x * val y))
    (hG : 2 ^ k * Real.sqrt (val x * val y) ≤ 2 ^ (1004 : ℤ)) :
    Fin64 (ExecFloat.Binary.sqrt x * S * ExecFloat.Binary.sqrt y) ∧
      NearU 5 (val (ExecFloat.Binary.sqrt x * S * ExecFloat.Binary.sqrt y))
        (2 ^ k * Real.sqrt (val x * val y)) := by
  obtain ⟨f1, n1, l1⟩ := sqrt_near fx lx
  obtain ⟨f2, n2, l2⟩ := sqrt_near fy ly
  have px : 0 < val x := lt_of_lt_of_le (by positivity) lx
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have p1 : 0 < Real.sqrt (val x) := lt_of_lt_of_le (by positivity) l1
  -- `√x·S`
  have b1 := near2 (by norm_num) p1 n1
  have u1 : Real.sqrt (val x) * 2 ^ k ≤ 2 ^ (792 : ℤ) := by
    rw [← Real.sqrt_sq pk.le, ← Real.sqrt_mul px.le]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ (580 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk.2
    calc val x * (2 ^ k) ^ 2 = val x * 2 ^ k * 2 ^ k := by ring
      _ ≤ 2 ^ (1004 : ℤ) * 2 ^ (580 : ℤ) := mul_le_mul ux h1 pk.le (by positivity)
      _ = (2 ^ (792 : ℤ)) ^ 2 := by
        rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_mul]; norm_num
  have q1 : 0 < val (ExecFloat.Binary.sqrt x) * 2 ^ k :=
    mul_pos (by linarith only [b1.1, p1]) pk
  have q2 := mul_le_mul_of_nonneg_right b1.2 pk.le
  have q3 := mul_le_mul_of_nonneg_right b1.1 pk.le
  have f3 := mul_fin f1 fS (by
    rw [vS, abs_of_pos q1]
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (792 : ℤ) * 2 ^ (231 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have h2 : (2 : ℝ) ≤ 2 ^ (231 : ℤ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ (792 : ℤ) by positivity)
    rw [this]; linarith only [q2, u1, h3])
  have n3 : NearU (1 + 1 / 2 ^ 40) (val (ExecFloat.Binary.sqrt x * S))
      (val (ExecFloat.Binary.sqrt x) * 2 ^ k) := by
    rw [mul_val f3, vS]
    refine near_rn ?_
    rw [abs_of_pos q1]
    have h1 : (2 : ℝ) ^ (-20 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk.1
    have h2 := mul_le_mul l1 h1 (by positivity) p1.le
    rw [← zpow_add₀ (by norm_num)] at h2
    exact (half_le (by norm_num) h2).trans (by linarith only [q3])
  have n4 := (n1.mul (by norm_num) le_rfl (by norm_num) (by norm_num) (NearU.refl ((2 : ℝ) ^ k))).trans
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3
  have n5 := n4.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2
  have e : Real.sqrt (val x) * 2 ^ k * Real.sqrt (val y) = 2 ^ k * Real.sqrt (val x * val y) := by
    rw [Real.sqrt_mul px.le]; ring
  rw [e] at n5
  have p0 : 0 < 2 ^ k * Real.sqrt (val x * val y) := lt_of_lt_of_le (by positivity) hg
  obtain ⟨b5, b6⟩ := near2 (by norm_num) p0 n5
  have q : 0 < val (ExecFloat.Binary.sqrt x * S) * val (ExecFloat.Binary.sqrt y) := by
    linarith only [b5, p0]
  have f := mul_fin f3 f2 (by
    rw [abs_of_pos q]
    refine b6.trans ?_
    have : (2 : ℝ) ^ (1004 : ℤ) ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    linarith only [this, hG])
  refine ⟨f, ?_⟩
  have n6 : NearU (1 + 1 / 2 ^ 40) (val (ExecFloat.Binary.sqrt x * S * ExecFloat.Binary.sqrt y))
      (val (ExecFloat.Binary.sqrt x * S) * val (ExecFloat.Binary.sqrt y)) := by
    rw [mul_val f]
    refine near_rn ?_
    rw [abs_of_pos q]
    exact (half_le (by norm_num) hg).trans b5
  exact (n5.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6).mono (by norm_num)

/-- The first arithmetic mean, on halves that may be rounded in the subnormal range. -/
private theorem am_first {x y H : Binary64} {k : ℤ} (fx : Fin64 x) (fy : Fin64 y) (fH : Fin64 H)
    (vH : val H = 2 ^ k / 2) (px : 0 < val x) (py : 0 < val y)
    (ux : val x * 2 ^ k ≤ 2 ^ (1004 : ℤ)) (uy : val y * 2 ^ k ≤ 2 ^ (1004 : ℤ))
    (hA : (2 : ℝ) ^ (-540 : ℤ) ≤ 2 ^ k * ((val x + val y) / 2)) :
    Fin64 (x * H + y * H) ∧
      NearU 5 (val (x * H + y * H)) (2 ^ k * ((val x + val y) / 2)) := by
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have big : (2 : ℝ) ^ (1004 : ℤ) ≤ 2 ^ (1020 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have big2 : (2 : ℝ) ^ (1023 : ℤ) = 8 * 2 ^ (1020 : ℤ) := by
    rw [show (1023 : ℤ) = 3 + 1020 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have qx := mul_pos px pk
  have qy := mul_pos py pk
  have one : ∀ {z : Binary64}, Fin64 z → 0 < val z → val z * 2 ^ k ≤ 2 ^ (1004 : ℤ) →
      Fin64 (z * H) ∧ |val (z * H) - val z * 2 ^ k / 2| ≤ u * (val z * 2 ^ k / 2) + η := by
    intro z fz pz uz
    have q := mul_pos pz pk
    have e : val z * val H = val z * 2 ^ k / 2 := by rw [vH]; ring
    have f := mul_fin fz fH (by
      rw [e, abs_of_pos (by linarith only [q]), big2]; linarith only [uz, big, q])
    refine ⟨f, ?_⟩
    have h := roundAt_err (val z * val H)
    rw [← mul_val f, e, abs_of_pos (by linarith only [q] : 0 < val z * 2 ^ k / 2)] at h
    exact h
  obtain ⟨f1, h1⟩ := one fx px ux
  obtain ⟨f2, h2⟩ := one fy py uy
  set M : ℝ := 2 ^ k * ((val x + val y) / 2) with hM
  have eM : val x * 2 ^ k / 2 + val y * 2 ^ k / 2 = M := by rw [hM]; ring
  have pM : 0 < M := lt_of_lt_of_le (by positivity) hA
  have uM : M ≤ 2 ^ (1020 : ℤ) := by rw [← eM]; linarith only [ux, uy, big]
  have hη : η ≤ 1 / 2 ^ 93 * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (by positivity))
    rw [show (1 : ℝ) / 2 ^ 93 = 2 ^ (-93 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 := abs_add_le (val (x * H) - val x * 2 ^ k / 2) (val (y * H) - val y * 2 ^ k / 2)
  rw [show val (x * H) - val x * 2 ^ k / 2 + (val (y * H) - val y * 2 ^ k / 2) =
    val (x * H) + val (y * H) - M by rw [← eM]; ring] at h3
  rw [show u = 1 / 2 ^ 53 by norm_num] at h1 h2
  have n1 : NearU 2 (val (x * H) + val (y * H)) M := by
    unfold NearU; rw [abs_of_pos pM]
    generalize η = t at h1 h2 hη
    linarith only [h1, h2, h3, hη, eM, pM]
  obtain ⟨b1, b2⟩ := near2 (by norm_num) pM n1
  have pz : 0 < val (x * H) + val (y * H) := by linarith only [b1, pM]
  have f := add_fin f1 f2 (by rw [abs_of_pos pz, big2]; linarith only [b2, uM, pM])
  refine ⟨f, ?_⟩
  have n2 : NearU (1 + 1 / 2 ^ 40) (val (x * H + y * H)) (val (x * H) + val (y * H)) := by
    rw [add_val f]
    refine near_rn ?_
    rw [abs_of_pos pz]
    exact (half_le (by norm_num) hA).trans b1
  exact (n1.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2).mono (by norm_num)

/-- The errors of the first step and of the others. -/
private theorem sum_err {r G F : ℝ}
    (h : |r - G| ≤ (((stepErr true + 1 / 2 ^ 10) * ((12 : ℕ) : ℝ) + 2) / 2 ^ 53 + 1 / 2 ^ 60) * G)
    (p : |G - F| ≤ 5 / 2 ^ 53 * F) (hF : 0 ≤ F) : |r - F| ≤ 56 / 2 ^ 53 * F := by
  simp only [stepErr, ite_true] at h
  push_cast at h
  have h1 := abs_sub_le r G F
  have h2 := (abs_le.1 p).2
  linarith only [h, h1, h2, p, hF]

/-- The scaling back: one rounding, perhaps in the subnormal range. -/
private theorem last_ok {q D : Binary64} {k : ℤ} {F M m : ℝ} (fD : Fin64 D) (vD : val D = 2 ^ (-k))
    (fq : Fin64 q) (hq : val q ≤ m) (hm : m = M * 2 ^ k) (_hM : 0 < M)
    (hM' : M ≤ (Model.posMaxFinite fmt).toReal) (hF : 0 ≤ F)
    (h : |val q - 2 ^ k * F| ≤ 56 / 2 ^ 53 * (2 ^ k * F)) :
    Fin64 (q * D) ∧ |val (q * D) - F| ≤ 64 * ulp F := by
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have pk' : (0 : ℝ) < 2 ^ (-k) := by positivity
  have e : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have q0 : 0 ≤ val q := by
    have h1 := (abs_le.1 h).1
    have h2 := mul_nonneg pk.le hF
    linarith only [h1, h2]
  have h1 := mul_le_mul_of_nonneg_right hq pk'.le
  rw [hm, mul_assoc, e, mul_one] at h1
  have f := mul_fin_max fq fD (by
    rw [vD, abs_of_nonneg (mul_nonneg q0 pk'.le)]; exact h1.trans hM')
  refine ⟨f, ?_⟩
  have h2 := mul_le_mul_of_nonneg_right h pk'.le
  rw [← abs_of_pos pk', ← abs_mul, abs_of_pos pk', sub_mul,
    show (2 : ℝ) ^ k * F * 2 ^ (-k) = 2 ^ k * 2 ^ (-k) * F by ring, e, one_mul, mul_assoc,
    show (2 : ℝ) ^ k * F * 2 ^ (-k) = 2 ^ k * 2 ^ (-k) * F by ring, e, one_mul] at h2
  have h3 := roundAt_err (val q * 2 ^ (-k))
  rw [← vD, ← mul_val f, vD] at h3
  have h4 := ulp_ge F
  have h5 := ulp64_ge_min F
  rw [show η = 2 ^ (-1074 : ℤ) / 2 by
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring,
    show u = 1 / 2 ^ 53 by norm_num] at h3
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_nonneg hF] at h4
  have h6 := abs_sub_abs_le_abs_sub (val q * 2 ^ (-k)) F
  rw [abs_of_nonneg hF] at h6
  have h7 := abs_sub_le (val (q * D)) (val q * 2 ^ (-k)) F
  generalize |val q * 2 ^ (-k)| = a at h3 h6
  generalize |val q * 2 ^ (-k) - F| = b at h2 h6 h7
  generalize (2 : ℝ) ^ (-1074 : ℤ) = t at h3 h5
  linarith only [h2, h3, h4, h5, h6, h7, hF]

/-- **The kernel**, with a scale that keeps the first step in the format. -/
private theorem kerW_ok {S H D x y : Binary64} {k : ℤ} (fS : Fin64 S) (vS : val S = 2 ^ k)
    (fH : Fin64 H) (vH : val H = 2 ^ k / 2) (fD : Fin64 D) (vD : val D = 2 ^ (-k))
    (hk : -20 ≤ k ∧ k ≤ 580) (fx : Fin64 x) (fy : Fin64 y)
    (lx : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x) (ly : (2 : ℝ) ^ (-1074 : ℤ) ≤ val y)
    (ux : val x * 2 ^ k ≤ 2 ^ (1004 : ℤ)) (uy : val y * 2 ^ k ≤ 2 ^ (1004 : ℤ))
    (hA : (2 : ℝ) ^ (-520 : ℤ) ≤ max (val x) (val y) * 2 ^ k) :
    Fin64 (ker64W S H D x y) ∧ |val (ker64W S H D x y) - agmR (val x) (val y)| ≤
      64 * ulp (agmR (val x) (val y)) := by
  have px : 0 < val x := lt_of_lt_of_le (by positivity) lx
  have py : 0 < val y := lt_of_lt_of_le (by positivity) ly
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨fm, vm⟩ := max_ok fx fy
  have um : max (val x) (val y) * 2 ^ k ≤ 2 ^ (1004 : ℤ) := by
    rcases max_choice (val x) (val y) with h | h <;> rw [h] <;> assumption
  have pm : 0 < max (val x) (val y) := lt_max_of_lt_left px
  obtain ⟨fs, vs⟩ := scale_ok fm fS vS (by rw [vm]; exact pm)
    (by rw [vm]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hA)
    (by rw [vm]; exact um.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [vm] at vs
  -- the product of the scaled arguments
  have lk : (2 : ℝ) ^ (-20 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk.1
  have hP : (2 : ℝ) ^ (-1614 : ℤ) ≤ val x * 2 ^ k * (val y * 2 ^ k) := by
    have l : ∀ {z : ℝ}, (2 : ℝ) ^ (-1074 : ℤ) ≤ z → (2 : ℝ) ^ (-1094 : ℤ) ≤ z * 2 ^ k := fun h => by
      rw [show (-1094 : ℤ) = -1074 + -20 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul h lk (by positivity) (le_trans (by positivity) h)
    rw [show (-1614 : ℤ) = -520 + -1094 by norm_num, zpow_add₀ (by norm_num)]
    rcases max_choice (val x) (val y) with h | h <;> rw [h] at hA
    · exact mul_le_mul hA (l ly) (by positivity) (mul_pos px pk).le
    · rw [mul_comm (val x * _)]
      exact mul_le_mul hA (l lx) (by positivity) (mul_pos py pk).le
  have eg : 2 ^ k * Real.sqrt (val x * val y) = Real.sqrt (val x * 2 ^ k * (val y * 2 ^ k)) := by
    rw [show val x * 2 ^ k * (val y * 2 ^ k) = (2 ^ k) ^ 2 * (val x * val y) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pk.le]
  have em : 2 ^ k * ((val x + val y) / 2) = (val x * 2 ^ k + val y * 2 ^ k) / 2 := by ring
  have hr : ∀ {u v : ℝ}, u * 2 ^ k ≤ 2 ^ (1004 : ℤ) → (2 : ℝ) ^ (-1074 : ℤ) ≤ v →
      u * 2 ^ k ≤ 2 ^ 2098 * (v * 2 ^ k) := by
    intro u v hu hv
    have h1 := mul_le_mul hv lk (by positivity) (le_trans (by positivity) hv)
    rw [← zpow_add₀ (by norm_num)] at h1
    refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity)))
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have eF : agmR (val x * 2 ^ k) (val y * 2 ^ k) = 2 ^ k * agmR (val x) (val y) := by
    rw [mul_comm (val x), mul_comm (val y), agmR_mul pk.le]
  have hxy : 2 ^ k * Real.sqrt (val x * val y) ≤ 2 ^ (1004 : ℤ) := by
    rw [eg]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [sq]; exact mul_le_mul ux uy (mul_pos py pk).le (by positivity)
  have hg : (2 : ℝ) ^ (-807 : ℤ) ≤ 2 ^ k * Real.sqrt (val x * val y) := by
    rw [eg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← zpow_natCast, ← zpow_mul]; exact hP
  have hA' : (2 : ℝ) ^ (-521 : ℤ) ≤ 2 ^ k * ((val x + val y) / 2) := by
    have h1 : max (val x) (val y) * 2 ^ k ≤ (val x + val y) * 2 ^ k :=
      mul_le_mul_of_nonneg_right (max_le (by linarith only [py]) (by linarith only [px])) pk.le
    exact (half_le (by norm_num) hA).trans (by linarith only [h1])
  obtain ⟨fa, na⟩ := am_first fx fy fH vH px py ux uy
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hA')
  obtain ⟨fb, nb⟩ := gm_first fx fy fS vS hk lx ly ux hg hxy
  have hm1 : 2 ^ k * ((val x + val y) / 2) ≤ 2 ^ (1004 : ℤ) := by rw [em]; linarith only [ux, uy]
  have rng : ∀ {r : Binary64} {z : ℝ}, Fin64 r → NearU 5 (val r) z → (2 : ℝ) ^ (-807 : ℤ) ≤ z →
      z ≤ 2 ^ (1004 : ℤ) → Rng 808 1005 r := by
    intro r z f n h1 h2
    obtain ⟨b1, b2⟩ := near2 (by norm_num) (lt_of_lt_of_le (by positivity) h1) n
    refine ⟨f, ?_, ?_⟩
    · exact (half_le (by norm_num) h1).trans b1
    · rw [show (1005 : ℤ) = 1004 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
      linarith only [b2, h2]
  have ra := rng fa na ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hA') hm1
  have rb := rng fb nb hg hxy
  have pa := mul_pos px pk
  have pb := mul_pos py pk
  unfold NearU at na nb
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) hA'), em] at na
  rw [abs_of_pos (lt_of_lt_of_le (by positivity) hg), eg] at nb
  obtain ⟨r1, r2⟩ := ratio_step (R := 2 ^ 2098) (R' := 2 ^ 1049) pa pb (one_le_pow₀ (by norm_num))
    (hr ux ly) (hr uy lx) (by positivity) (by norm_num) na nb (one_le_pow₀ (by norm_num))
    first_ratio (le_trans (by norm_num : _ ≤ (2 : ℝ) ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have p := agmR_perturb (by positivity) (by norm_num) na nb
  rw [agmR_step pa.le pb.le] at p
  obtain ⟨f, h⟩ := it_ok (s := true) (τ := 1 / 2 ^ 60) (by positivity) (by norm_num) ch64 (2 ^ 1049)
    808 1005 _ _ (by simp [ch64]) ch64_ok (by simp [ch64, Lim]) (by norm_num) (by norm_num) ra rb r1 r2
  rw [show ch64.length = 12 from rfl] at f h
  have hF' : agmR (val x * 2 ^ k) (val y * 2 ^ k) ≤ val (maxV x y * S) := by
    rw [vs, eF, mul_comm]
    exact mul_le_mul_of_nonneg_right (agmR_le_max px.le py.le) pk.le
  obtain ⟨g1, g2, g3⟩ := min_ok f fs hF'
  have hF0 : 0 ≤ agmR (val x) (val y) := NNReal.coe_nonneg _
  have hE := g2.trans (sum_err h p (NNReal.coe_nonneg _))
  rw [eF] at hE
  exact last_ok fD vD g1 g3 vs pm (by rw [← vm]; exact (le_abs_self _).trans (abs_val_le_max fm))
    hF0 hE

private theorem pw {w : Nat} {q : ℚ} {k : ℤ} (h : decodes w q = true) (hq : (q : ℝ) = 2 ^ k) :
    Fin64 (d64 w) ∧ val (d64 w) = 2 ^ k := by
  have := of_decodes h; exact ⟨this.1, this.2.trans hq⟩

/-- **`agm`** is within `64` ulp. -/
theorem agmF_spec : AgmSpec64 agmF 6 := by
  refine ⟨fun x y fx fy hx hy => ?_, shell_ends ker64⟩
  rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num]
  unfold agmF
  rw [shell_pos _ fx fy hx hy]
  have low : ∀ {z : Binary64}, Fin64 z → 0 < val z → (2 : ℝ) ^ (-1074 : ℤ) ≤ val z := by
    intro z fz hz
    obtain ⟨m, e, hv, -, he⟩ := onGrid_val fz
    have pe : (0 : ℝ) < 2 ^ e := by positivity
    have hm : (0 : ℝ) < m := by rw [hv] at hz; exact (mul_pos_iff_of_pos_right pe).1 hz
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Int.cast_pos.1 hm : 0 < m)
    have h1 := mul_le_mul_of_nonneg_right hm1 pe.le
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    rw [hv]; linarith only [h1, h2]
  have high : ∀ {z : Binary64}, Fin64 z → val z ≤ 2 ^ (1024 : ℤ) := fun {z} fz => by
    refine ((le_abs_self _).trans (abs_val_le_max fz)).trans ?_
    rw [posMax_eq, show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨fT, vT⟩ := pw (w := 0x20b0000000000000) (q := 1 / 2 ^ 500) (k := -500) (by decide +kernel)
    (by rw [zpow_neg]; push_cast; rw [one_div]; rfl)
  have hs : small64 x y = true ↔ val x < 2 ^ (-500 : ℤ) ∧ val y < 2 ^ (-500 : ℤ) := by
    unfold small64
    split_ifs with h
    · rw [decide_eq_true_eq, lt_iff fy fT, vT]
      rw [lt_iff fx fT, vT] at h; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · rw [lt_iff fx fT, vT] at h; exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h'.1 h⟩
  unfold ker64
  have lx := low fx hx
  have ly := low fy hy
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hs.1 h
    obtain ⟨fS, vS⟩ := pw (w := 0x6430000000000000) (q := 2 ^ 580) (k := 580) (by decide +kernel)
      (by push_cast; rfl)
    obtain ⟨fH, vH⟩ := pw (w := 0x6420000000000000) (q := 2 ^ 579) (k := 579) (by decide +kernel)
      (by push_cast; rfl)
    obtain ⟨fD, vD⟩ := pw (w := 0x1bb0000000000000) (q := 1 / 2 ^ 580) (k := -580) (by decide +kernel)
      (by rw [zpow_neg]; push_cast; rw [one_div]; rfl)
    have up : ∀ {z : ℝ}, z < 2 ^ (-500 : ℤ) → z * 2 ^ (580 : ℤ) ≤ 2 ^ (1004 : ℤ) := fun hz => by
      refine (mul_le_mul_of_nonneg_right hz.le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine kerW_ok (k := 580) fS vS fH (by
      rw [vH, show (580 : ℤ) = 579 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring) fD vD
      (by norm_num) fx fy lx ly (up h1) (up h2) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (lx.trans (le_max_left _ _)) (by positivity))
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · have hb : (2 : ℝ) ^ (-500 : ℤ) ≤ max (val x) (val y) := by
      by_contra hc
      rw [not_le, max_lt_iff] at hc
      exact h (hs.2 hc)
    obtain ⟨fS, vS⟩ := pw (w := 0x3eb0000000000000) (q := 1 / 2 ^ 20) (k := -20) (by decide +kernel)
      (by norm_num)
    obtain ⟨fH, vH⟩ := pw (w := 0x3ea0000000000000) (q := 1 / 2 ^ 21) (k := -21) (by decide +kernel)
      (by norm_num)
    obtain ⟨fD, vD⟩ := pw (w := 0x4130000000000000) (q := 2 ^ 20) (k := 20) (by decide +kernel)
      (by norm_num)
    have up : ∀ {z : Binary64}, Fin64 z → val z * 2 ^ (-20 : ℤ) ≤ 2 ^ (1004 : ℤ) := fun fz => by
      refine (mul_le_mul_of_nonneg_right (high fz) (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine kerW_ok (k := -20) fS vS fH (by rw [vH]; norm_num) fD vD
      (by norm_num) fx fy lx ly (up fx) (up fy) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Special.Agm
