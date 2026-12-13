/-
The tiny path of the binary64 `exp_in` (`Mathri.Exp.tinyF`) encloses `e^x` for
`2^-56 ≤ |x| < 2^-38`, wherever no binary64 lies within `2^-161` of `e^x` (`tiny_encl`): the strict
axiom gives that from `2^-53` up, and `tiny_far` below, where `e^x` stays `2^-114` away from the
binary64 numbers around `1`.

`c = RN(1 + x)` is a nearest binary64 to `1 + x`, within `x² ≤ 2^-76` of `e^x`, and the binary64
numbers around `c` are `2^-54` apart, so none lies between `c` and `e^x` (`gap_tiny`). The word `e`
has the sign of `e^x - c` by the bounds of `Mathri.Exp.F64.IN.TinyErr`.
-/
module

public import Mathri.Exp.F64.IN.Fn
import Mathri.Exp.F64.IN.TinyErr
import Mathri.Exp2.F64.IN.Fast
public import Mathri.F64.Ends
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem wC3t_spec : Fin64 (d64 wC3t) ∧ |val (d64 wC3t) - 1 / 6| ≤ 1 / 2 ^ 56 := by
  have := of_decodes (w := wC3t) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2, abs_le]; constructor <;> norm_num

private theorem wC4t_spec : Fin64 (d64 wC4t) ∧ |val (d64 wC4t) - 1 / 24| ≤ 1 / 2 ^ 58 := by
  have := of_decodes (w := wC4t) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2, abs_le]; constructor <;> norm_num

private theorem wHalf_spec : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## Rounding -/

/-- The error of a rounding, relative. -/
private theorem rn_err {r : Binary64} {z : ℝ} (h : val r = Model.roundAt fmt z) :
    |val r - z| ≤ |z| / 2 ^ 53 + η := by
  rw [h]
  have := roundAt_err z
  rw [u_val] at this
  linarith only [this]

/-- A rounding at most doubles a bound from `1` up. -/
private theorem rn_abs {r : Binary64} {z B : ℝ} (h : val r = Model.roundAt fmt z) (hz : |z| ≤ B)
    (hB : 1 ≤ B) : |val r| ≤ 2 * B := by
  have e := rn_err h
  have d := abs_sub_abs_le_abs_sub (val r) z
  have hη := η_le
  linarith only [e, d, hz, hB, hη]

private theorem mul_le_one_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb0 zero_le_one).trans_eq (one_mul 1)

private theorem big {v : ℝ} (h : |v| ≤ 2 ^ 100) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))

set_option maxRecDepth 8000 in
/-- `v/2` is a grid point with `v`, from `2^-1021` up. -/
private theorem onGrid_half {v : ℝ} (h : OnGrid v) (hv : (2 : ℝ) ^ (-1021 : ℤ) ≤ |v|) : OnGrid (v * (1 / 2)) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  rcases eq_or_lt_of_le he with he' | he'
  · exfalso
    subst he'
    rw [abs_mul, abs_of_pos (two_zpow_pos _)] at hv
    have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm
    have e1 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e1] at hv
    have := two_zpow_pos (-1074)
    nlinarith only [hv, hm', this]
  · refine ⟨m, e - 1, ?_, hm, by omega⟩
    rw [zpow_sub₀ (by norm_num), zpow_one]; ring

/-! ## The binary64 numbers around `1` -/

/-- A binary64 at least `1/4` is a multiple of `2^-54`. -/
private theorem grid54 {z : Binary64} (hz : Fin64 z) (h : 1 / 4 ≤ val z) : ∃ n : ℤ, val z = n / 2 ^ 54 := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hz) (-2)
    (by rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  refine ⟨n, ?_⟩
  rw [hn, show (2 : ℝ) ^ ((-2 : ℤ) - 52) = 1 / 2 ^ 54 by norm_num]; ring

/-- Two binary64 numbers from `1/4` up, `n` and `m` units of `2^-54`. -/
private theorem step54 {n m : ℤ} (h : (n : ℝ) / 2 ^ 54 < m / 2 ^ 54) : (n : ℝ) / 2 ^ 54 + 1 / 2 ^ 54 ≤ m / 2 ^ 54 := by
  have h' : (n : ℝ) < m := by
    have := (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2 ^ 54)).1 h; exact this
  have : n + 1 ≤ m := by exact_mod_cast h'
  have : (n : ℝ) + 1 ≤ m := by exact_mod_cast this
  rw [← add_div]
  exact div_le_div_of_nonneg_right this (by norm_num)

/-- **No binary64 between `c` and `h`**, for a nearest binary64 `c ≥ 1/2` to `v` and `h` within
`2^-60` of `v`: the binary64 numbers around `c` are `2^-54` apart. -/
private theorem gap_tiny {c : Binary64} {v h : ℝ} (fc : Fin64 c) (hc : 1 / 2 ≤ val c) (hn : Nearest c v)
    (hv : |h - v| ≤ 1 / 2 ^ 60) : Gap c h := by
  obtain ⟨nc, hnc⟩ := grid54 fc (by linarith only [hc])
  have up : ∀ z : Binary64, Fin64 z → val c < val z → val c + 1 / 2 ^ 54 ≤ val z := by
    intro z hz hcz
    obtain ⟨nz, hnz⟩ := grid54 hz (by linarith only [hc, hcz])
    rw [hnc, hnz] at hcz ⊢
    exact step54 hcz
  have dn : ∀ z : Binary64, Fin64 z → val z < val c → val z ≤ val c - 1 / 2 ^ 54 := by
    intro z hz hzc
    by_cases h4 : 1 / 4 ≤ val z
    · obtain ⟨nz, hnz⟩ := grid54 hz h4
      rw [hnc, hnz] at hzc ⊢
      have := step54 hzc
      linarith only [this]
    · linarith only [h4, hc]
  have hv' := abs_le.1 hv
  intro z hz
  have hnz := hn z hz
  have l1 := le_abs_self (v - val c)
  have l2 := neg_le_abs (v - val c)
  refine ⟨fun hcz => le_of_not_gt fun hzh => ?_, fun hzc => le_of_not_gt fun hhz => ?_⟩
  · have := up z hz hcz
    rcases le_or_gt (val z) v with hzv | hzv
    · rw [abs_of_nonneg (by linarith only [hzv, hcz] : 0 ≤ v - val c),
        abs_of_nonneg (by linarith only [hzv] : 0 ≤ v - val z)] at hnz
      linarith only [hnz, hcz]
    · rw [abs_of_neg (by linarith only [hzv] : v - val z < 0)] at hnz
      linarith only [hnz, l1, hv'.1, hv'.2, hzh, this]
  · have := dn z hz hzc
    rcases le_or_gt v (val z) with hzv | hzv
    · rw [abs_of_nonpos (by linarith only [hzv, hzc] : v - val c ≤ 0),
        abs_of_nonpos (by linarith only [hzv] : v - val z ≤ 0)] at hnz
      linarith only [hnz, hzc]
    · rw [abs_of_pos (by linarith only [hzv] : 0 < v - val z)] at hnz
      linarith only [hnz, l2, hv'.1, hv'.2, hhz, this]

/-- A binary64 below `1`, from `1/2` up, is at most `1 - 2^-53`. -/
theorem below_one {z : Binary64} (hz : Fin64 z) (h1 : 1 / 2 ≤ val z) (h2 : val z < 1) :
    val z ≤ 1 - 1 / 2 ^ 53 := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hz) (-1)
    (by rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [hn, show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at h2 ⊢
  have : (n : ℝ) < 2 ^ 53 := by
    have := (mul_lt_mul_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2 ^ 53)).1
      (h2.trans_eq (by norm_num : (1 : ℝ) = 2 ^ 53 * (1 / 2 ^ 53)))
    exact this
  have : n ≤ 2 ^ 53 - 1 := by
    have : n < 2 ^ 53 := by exact_mod_cast this
    omega
  have : (n : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast this
  calc (n : ℝ) * (1 / 2 ^ 53) ≤ (2 ^ 53 - 1) * (1 / 2 ^ 53) :=
        mul_le_mul_of_nonneg_right this (by norm_num)
    _ = 1 - 1 / 2 ^ 53 := by norm_num

/-- A binary64 above `1` is at least `1 + 2^-52`. -/
private theorem above_one {z : Binary64} (hz : Fin64 z) (h : 1 < val z) : 1 + 1 / 2 ^ 52 ≤ val z := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hz) 0
    (by rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  rw [hn, show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at h ⊢
  have : (2 : ℝ) ^ 52 < n := by
    have := (mul_lt_mul_iff_of_pos_right (by norm_num : (0 : ℝ) < 1 / 2 ^ 52)).1
      ((by norm_num : (2 : ℝ) ^ 52 * (1 / 2 ^ 52) = 1).trans_lt h)
    exact this
  have : 2 ^ 52 + 1 ≤ n := by
    have : 2 ^ 52 < n := by exact_mod_cast this
    omega
  have : (2 : ℝ) ^ 52 + 1 ≤ n := by exact_mod_cast this
  calc (1 : ℝ) + 1 / 2 ^ 52 = (2 ^ 52 + 1) * (1 / (2 : ℝ) ^ 52) := by norm_num
    _ ≤ (n : ℝ) * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_right this (by norm_num)

/-- **Below `2^-53`, `e^x` stays `2^-114` away from every binary64**, from `2^-56` up. -/
theorem tiny_far {X : ℝ} (h1 : 1 / 2 ^ 56 ≤ |X|) (h2 : |X| < 1 / 2 ^ 53) (z : Binary64)
    (hz : Fin64 z) : 1 / 2 ^ 114 ≤ |val z - Real.exp X| := by
  set s := |X| with hsd
  have hs0 : 0 ≤ s := abs_nonneg X
  have hX2 : X ^ 2 = s ^ 2 := (sq_abs X).symm
  have hs2 : 1 / 2 ^ 112 ≤ s ^ 2 := by
    calc (1 : ℝ) / 2 ^ 112 = (1 / 2 ^ 56) ^ 2 := by norm_num
      _ ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hs2' : s ^ 2 ≤ s * (1 / 2 ^ 53) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h2.le hs0
  have hs3 : s ^ 3 ≤ s ^ 2 * (1 / 2 ^ 53) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left h2.le (sq_nonneg s)
  have hs4 : s ^ 4 ≤ s ^ 3 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs0 3) (by linarith only [h2])
  have hs5 : s ^ 5 ≤ s ^ 4 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hs0 4) (by linarith only [h2])
  have hT := exp_taylor4 (x := X) (by linarith only [h2])
  rw [← hsd] at hT
  have hT' := abs_le.1 hT
  have a3 : -(s ^ 3) ≤ X ^ 3 := by
    have := neg_abs_le (X ^ 3); rwa [abs_pow, ← hsd] at this
  have a4 : 0 ≤ X ^ 4 := by positivity
  have a3' : X ^ 3 ≤ s ^ 3 := by
    have := le_abs_self (X ^ 3); rwa [abs_pow, ← hsd] at this
  have hE := Real.abs_exp_sub_one_sub_id_le (x := X) (by linarith only [h2])
  have hE' := abs_le.1 hE
  have hs5' : 0 ≤ s ^ 5 := pow_nonneg hs0 5
  rcases le_or_gt 0 X with hp | hn
  · rw [abs_of_nonneg hp] at hsd
    rcases le_or_gt (val z) 1 with hz1 | hz1
    · have : 1 / 2 ^ 57 ≤ Real.exp X - val z := by
        linarith only [hE'.1, hz1, hsd, h1, hs2, hs2', hX2]
      rw [abs_sub_comm, abs_of_pos (by linarith only [this])]
      linarith only [this]
    · have := above_one hz hz1
      have : 1 / 2 ^ 54 ≤ val z - Real.exp X := by
        linarith only [hE'.2, this, hsd, h2, hs2', hX2]
      rw [abs_of_pos (by linarith only [this])]
      linarith only [this]
  · rw [abs_of_neg hn] at hsd
    rcases le_or_gt 1 (val z) with hz1 | hz1
    · have : 1 / 2 ^ 57 ≤ val z - Real.exp X := by
        linarith only [hE'.2, hz1, hsd, h1, h2, hs2', hX2]
      rw [abs_of_pos (by linarith only [this])]
      linarith only [this]
    · have hlow : 1 + X + X ^ 2 / 4 ≤ Real.exp X := by
        linarith only [hT'.1, a3, a4, hs3, hs4, hs5, hs5', hX2, hs2]
      rcases lt_or_ge (val z) (1 / 2) with hz2 | hz2
      · have : 1 / 4 ≤ Real.exp X - val z := by
          linarith only [hlow, hz2, hsd, h2, hX2, hs2]
        rw [abs_sub_comm, abs_of_pos (by linarith only [this])]
        linarith only [this]
      · have := below_one hz hz2 hz1
        have : 1 / 2 ^ 114 ≤ Real.exp X - val z := by
          linarith only [hlow, this, hsd, h2, hX2, hs2]
        rw [abs_sub_comm, abs_of_pos (by linarith only [this])]
        exact this

/-! ## The tiny path -/

set_option maxRecDepth 8000 in
/-- `a² - a·a` is exact, by FMA or by Dekker's square, for `2^-57 ≤ a ≤ 1`. -/
private theorem sqErr_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 57 ≤ val a)
    (h2 : val a ≤ 1) :
    Fin64 (a * a) ∧ val (a * a) = Model.roundAt fmt (val a ^ 2) ∧
      Fin64 (sqErrF nf a (a * a)) ∧ val (sqErrF nf a (a * a)) = val a ^ 2 - val (a * a) := by
  have h0 : 0 < val a := by linarith only [h1]
  have haa : |val a * val a| ≤ 1 := by
    rw [abs_mul, abs_of_pos h0]; exact mul_le_one_le h2 h0.le h2
  have fp : Fin64 (a * a) := mul_fin fa fa (big (by linarith only [haa]))
  have vp : val (a * a) = Model.roundAt fmt (val a ^ 2) := by rw [mul_val fp, sq]
  refine ⟨fp, vp, ?_⟩
  cases nf
  · have fn := neg_fin fp
    have hpa := rn_abs (mul_val fp) haa le_rfl
    have hg : OnGrid (val a * val a + val (-(a * a))) := by
      have hE : (2 : ℝ) ^ (-57 : ℤ) ≤ |val a| := by
        rw [abs_of_pos h0, show (2 : ℝ) ^ (-57 : ℤ) = 1 / 2 ^ 57 by norm_num]; exact h1
      have := onGrid_neg (mul_err_onGrid (onGrid_val fa) (onGrid_val fa) hE hE (by norm_num))
      rw [val_neg fp, mul_val fp]
      convert this using 1; ring
    have ff : Fin64 (ExecFloat.Binary.fma a a (-(a * a))) := fma_fin fa fa fn (big (by
      rw [val_neg fp]
      have := abs_sub (val a * val a) (val (a * a))
      rw [← sub_eq_add_neg]
      linarith only [this, haa, hpa]))
    refine ⟨ff, ?_⟩
    show val (ExecFloat.Binary.fma a a (-(a * a))) = _
    rw [fma_exact ff hg, val_neg fp]; ring
  · have l : (2 : ℝ) ^ (-484 : ℤ) ≤ val a := by
      have : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (-57 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (2 : ℝ) ^ (-57 : ℤ) = 1 / 2 ^ 57 by norm_num] at this
      linarith only [h1, this]
    have u : val a ≤ 2 ^ (500 : ℤ) := by
      exact h2.trans (one_le_zpow₀ (by norm_num) (by norm_num))
    obtain ⟨-, fd, -, vd⟩ := dk_spec fa l u
    exact ⟨fd, vd⟩

set_option maxRecDepth 100000 in
/-- **The tiny path encloses `e^x`**, for `2^-56 ≤ |x| < 2^-38`, wherever every binary64 lies
farther than `2^-161` from `e^x`. -/
theorem tiny_encl (nf : Bool) {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 56 ≤ |val x|)
    (h2 : |val x| < 1 / 2 ^ 38)
    (hV : ∀ z : Binary64, Fin64 z → 1 / 2 ^ 161 < |val z - Real.exp (val x)|) :
    Encl (endsF (tinyF nf x).1 (tinyF nf x).2).1 (endsF (tinyF nf x).1 (tinyF nf x).2).2
      (Real.exp (val x)) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fC3, hC3⟩ := wC3t_spec
  obtain ⟨fC4, hC4⟩ := wC4t_spec
  obtain ⟨fH, vH⟩ := wHalf_spec
  obtain ⟨fa, va⟩ := absF_spec hx
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hV' := hV
  set X := val x with hXd
  have hs0 : 0 ≤ |X| := abs_nonneg X
  have hX2 : X ^ 2 = |X| ^ 2 := (sq_abs X).symm
  have hX2a : 1 / 2 ^ 112 ≤ X ^ 2 := by
    rw [hX2]
    calc (1 : ℝ) / 2 ^ 112 = (1 / 2 ^ 56) ^ 2 := by norm_num
      _ ≤ |X| ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hX2b : X ^ 2 ≤ 1 / 2 ^ 76 := by
    rw [hX2]
    calc |X| ^ 2 ≤ (1 / 2 ^ 38) ^ 2 := pow_le_pow_left₀ hs0 h2.le 2
      _ = 1 / 2 ^ 76 := by norm_num
  have hX1 := abs_le.1 h2.le
  have hXa : |X| ≤ 1 := by linarith only [h2]
  have hC3a : |val (d64 wC3t)| ≤ 1 := by
    have := abs_le.1 hC3; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have hC4a : |val (d64 wC4t)| ≤ 1 := by
    have := abs_le.1 hC4; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  -- `c = RN(1 + x)`, `D = 1 + x - c`
  have fc : Fin64 (d64 wOne64 + x) := add_fin f1 hx (big (by
    rw [v1, abs_le]; constructor <;> linarith only [hX1.1, hX1.2]))
  have vc : val (d64 wOne64 + x) = Model.roundAt fmt (1 + X) := by rw [add_val fc, v1]
  set c := d64 wOne64 + x with hcd
  have ec := abs_le.1 (rn_err vc)
  have h1X : |1 + X| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hX1.1, hX1.2]
  have hc1 : 1 / 2 ≤ val c := by linarith only [ec.1, h1X, hX1.1, hη]
  have hc2 : val c ≤ 2 := by linarith only [ec.2, h1X, hX1.2, hη]
  have fcm : Fin64 (c - d64 wOne64) := sub_fin fc f1 (big (by
    rw [v1, abs_le]; constructor <;> linarith only [hc1, hc2]))
  have vcm : val (c - d64 wOne64) = val c - 1 := by
    rw [sub_val fcm, v1]
    have g1 := onGrid_val f1
    rw [v1] at g1
    exact sterbenz (onGrid_val fc) g1 (by linarith only [hc2]) (by linarith only [hc1])
  have fD : Fin64 (x - (c - d64 wOne64)) := sub_fin hx fcm (big (by
    rw [vcm, abs_le]; constructor <;> linarith only [hX1.1, hX1.2, hc1, hc2]))
  have vD : val (x - (c - d64 wOne64)) = 1 + X - val c := by
    rw [sub_val fD, vcm]
    have g := add_err_onGrid (onGrid_val f1) (onGrid_val hx)
    rw [v1, ← vc] at g
    rw [show X - (val c - 1) = 1 + X - val c by ring]
    exact roundAt_of_onGrid g
  set D := x - (c - d64 wOne64) with hDd
  have hDb : |val D| ≤ 1 := by
    rw [vD, abs_le]; constructor <;> linarith only [ec.1, ec.2, h1X, hη, hX1.1, hX1.2]
  -- `p = RN(x²)`, `pl = x² - p`
  have ha1 : 1 / 2 ^ 57 ≤ val (absF x) := by rw [va]; linarith only [h1]
  have ha2 : val (absF x) ≤ 1 := by rw [va]; exact hXa
  obtain ⟨fp, vp, fpl, vpl⟩ := sqErr_spec nf fa ha1 ha2
  rw [va, sq_abs] at vp vpl
  set p := absF x * absF x with hpd
  set pl := sqErrF nf (absF x) p with hpld
  have ep := rn_err vp
  rw [abs_of_nonneg (sq_nonneg X)] at ep
  have ep' := abs_le.1 ep
  have hpl : |val pl| ≤ X ^ 2 / 2 ^ 52 := by
    rw [vpl, abs_sub_comm]; linarith only [ep, hη, hX2a]
  have hP1 : X ^ 2 / 2 ≤ val p := by linarith only [ep'.1, hη, hX2a]
  have hPb : |val p| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [ep'.1, ep'.2, hη, hX2a, hX2b]
  have hplb : |val pl| ≤ 1 := by linarith only [hpl, hX2b]
  -- the polynomial
  have hy0 : |X * val (d64 wC4t)| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one_le hXa (abs_nonneg _) hC4a
  have fy : Fin64 (x * d64 wC4t) := mul_fin hx fC4 (big (by linarith only [hy0]))
  have vy := mul_val fy
  have hyb := rn_abs vy hy0 le_rfl
  set y := x * d64 wC4t with hyd
  have hu0 : |val (d64 wC3t) + val y| ≤ 3 := by
    have := abs_add_le (val (d64 wC3t)) (val y); linarith only [this, hC3a, hyb]
  have fu : Fin64 (d64 wC3t + y) := add_fin fC3 fy (big (by linarith only [hu0]))
  have vu := add_val fu
  have hub := rn_abs vu hu0 (by norm_num)
  set u := d64 wC3t + y with hud
  have hw0 : |val p * val u| ≤ 6 := by
    rw [abs_mul]
    calc |val p| * |val u| ≤ 1 * 6 := mul_le_mul hPb (by linarith only [hub]) (abs_nonneg _) (by norm_num)
      _ = 6 := by norm_num
  have fw : Fin64 (p * u) := mul_fin fp fu (big (by linarith only [hw0]))
  have vw := mul_val fw
  have hwb := rn_abs vw hw0 (by norm_num)
  set w := p * u with hwd
  have hm0 : |X * val w| ≤ 12 := by
    rw [abs_mul]
    calc |X| * |val w| ≤ 1 * 12 := mul_le_mul hXa (by linarith only [hwb]) (abs_nonneg _) (by norm_num)
      _ = 12 := by norm_num
  have fm : Fin64 (x * w) := mul_fin hx fw (big (by linarith only [hm0]))
  have vm := mul_val fm
  have hmb := rn_abs vm hm0 (by norm_num)
  set m := x * w with hmd
  have hq0 : |val pl * val (d64 wHalf)| ≤ 1 := by
    rw [vH, abs_mul]; norm_num; linarith only [hplb]
  have fq : Fin64 (pl * d64 wHalf) := mul_fin fpl fH (big (by linarith only [hq0]))
  have vq := mul_val fq
  have hqb := rn_abs vq hq0 le_rfl
  set q := pl * d64 wHalf with hqd
  have ht0 : |val q + val m| ≤ 26 := by
    have := abs_add_le (val q) (val m); linarith only [this, hqb, hmb]
  have ft : Fin64 (q + m) := add_fin fq fm (big (by linarith only [ht0]))
  have vt := add_val ft
  set t := q + m with htd
  have em := tiny_m_err hη0 hη h2.le (by rw [vpl]; ring) hpl hC3 hC4 (rn_err vy) (rn_err vu)
    (rn_err vw) (rn_err vm)
  have eq := rn_err vq
  rw [vH, mul_one_div] at eq
  have et := tiny_t_err hη h2.le hpl em eq (rn_err vt)
  -- `a = RN(D + p/2)`
  have fh : Fin64 (p * d64 wHalf) := mul_fin fp fH (big (by
    rw [vH, abs_mul]; norm_num; linarith only [hPb]))
  have gP : OnGrid (val p * (1 / 2)) := onGrid_half (onGrid_val fp) (by
    rw [abs_of_pos (by linarith only [hP1, hX2a])]
    have : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-114 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-114 : ℤ) = 1 / 2 ^ 114 by norm_num] at this
    linarith only [hP1, hX2a, this])
  have vh : val (p * d64 wHalf) = val p / 2 := by
    rw [mul_exact fh (by rw [vH]; exact gP), vH, mul_one_div]
  rw [mul_one_div] at gP
  have fa' : Fin64 (D + p * d64 wHalf) := add_fin fD fh (big (by
    rw [vh]; have := abs_add_le (val D) (val p / 2)
    rw [abs_div, abs_two] at this; linarith only [this, hDb, hPb]))
  have va' : val (D + p * d64 wHalf) = Model.roundAt fmt (val D + val p / 2) := by
    rw [add_val fa', vh]
  set a := D + p * d64 wHalf with had
  have ha : val a = val D + val p / 2 ∨ (val p / 4 ≤ |val D + val p / 2| ∧
      |val a - (val D + val p / 2)| ≤ |val D + val p / 2| / 2 ^ 53 + η) := by
    by_cases hs : val p / 4 ≤ -val D ∧ -val D ≤ val p
    · left
      rw [va', show val D + val p / 2 = val p / 2 - -val D by ring]
      exact sterbenz gP (onGrid_neg (onGrid_val fD)) (by linarith only [hs.1])
        (by linarith only [hs.2])
    · right
      refine ⟨?_, rn_err va'⟩
      rcases not_and_or.1 hs with h | h
      · have := le_abs_self (val D + val p / 2)
        linarith only [this, not_le.1 h]
      · have := neg_le_abs (val D + val p / 2)
        linarith only [this, not_le.1 h, hP1, hX2a]
  -- the sign of `e^x - c`
  have hS := tiny_sign (V := Real.exp X - val c) hη hX2a hP1 hpl (tiny_g_le h2.le)
    (by rw [vD, vpl]; ring) (by rw [abs_sub_comm]; exact hV' c fc) et ha
  have hVb : 1 / 2 ^ 161 < |Real.exp X - val c| := by rw [abs_sub_comm]; exact hV' c fc
  have fe : Fin64 (a + t) := add_fin fa' ft (big (by
    have := abs_add_le (val a) (val t)
    have hab := rn_abs va' (z := val D + val p / 2) (B := 2) (by
      have := abs_add_le (val D) (val p / 2)
      rw [abs_div, abs_two] at this; linarith only [this, hDb, hPb]) (by norm_num)
    have htb := rn_abs vt ht0 (by norm_num)
    linarith only [this, hab, htb]))
  have ve := add_val fe
  have g162 : OnGrid ((2 : ℝ) ^ (-162 : ℤ)) := by
    simpa using onGrid_of_int 1 (-162) (by norm_num) (by norm_num)
  have e162 : (2 : ℝ) ^ (-162 : ℤ) = 1 / 2 ^ 162 := by norm_num
  have hSa := abs_le.1 hS
  have se : SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a + t))) (Real.exp X - val c) := by
    rcases lt_or_gt_of_ne (show Real.exp X - val c ≠ 0 by
        intro h0; rw [h0, abs_zero] at hVb; linarith only [hVb]) with hn | hp
    · rw [abs_of_neg hn] at hSa hVb
      have hl : val (a + t) ≤ -(2 : ℝ) ^ (-162 : ℤ) := by
        rw [ve, ← roundAt_of_onGrid (onGrid_neg g162)]
        exact Model.roundAt_mono fmt (by rw [e162]; linarith only [hSa.2, hVb])
      have : val (a + t) < 0 := by
        have := two_zpow_pos (-162); linarith only [hl, this]
      exact signW_bits fe (fun h => by rw [h] at this; exact absurd this (lt_irrefl 0))
        (fun h => absurd h (not_lt.2 this.le)) (fun _ => hn)
    · rw [abs_of_pos hp] at hSa hVb
      have hl : (2 : ℝ) ^ (-162 : ℤ) ≤ val (a + t) := by
        rw [ve, ← roundAt_of_onGrid g162]
        exact Model.roundAt_mono fmt (by rw [e162]; linarith only [hSa.1, hVb])
      have : 0 < val (a + t) := by
        have := two_zpow_pos (-162); linarith only [hl, this]
      exact signW_bits fe (fun h => by rw [h] at this; exact absurd this (lt_irrefl 0))
        (fun _ => hp) (fun h => absurd h (not_lt.2 this.le))
  -- no binary64 between `c` and `e^x`
  have gap : Gap c (Real.exp X) := gap_tiny fc hc1 (nearest_of_rn vc) (by
    have := Real.abs_exp_sub_one_sub_id_le hXa
    rw [show Real.exp X - (1 + X) = Real.exp X - 1 - X by ring]
    linarith only [this, hX2b])
  have c0 : 0 < val c := by linarith only [hc1]
  exact ends_encl_gap fc c0 se gap

end Mathri.Exp
