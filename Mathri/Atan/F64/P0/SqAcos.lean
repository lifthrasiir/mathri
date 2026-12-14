/-
**The binary64 `acos_p0` on the square-root reduction is faithful** (`acosSqF_faithful`), with no
axiom. For `2^-55 ≤ a = |x| < 1`, before the last rounding, with `w`, `zh`, `q` as in `asin`:

* `a < 1/2`: `π/2 ∓ (a + a·w·P(w))`, within `3·2^-57`, under `2^-53 ≤ ulp/2` (`arccos x ≥ 1`);
* `x ≥ 1/2`: `2zh + (w - zh²)·zh·q + 2zh·w·P(w)` (`arccos x = 2·arcsin √w`), within
  `10·2^-57·√w`, under `2^-54·arccos x`;
* `x ≤ -1/2`: `π - (…)`, within `5·2^-57`, under `2^-52 ≤ ulp/2` (`arccos x ≥ 2`).

The shell (NaN, `±1`, tiny inputs) is that of `Mathri.Atan.F64.P0.SpecAcos`.
-/
module

public import Mathri.Atan.F64.P0.SqAsin
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sinh
  Mathri.Atan.F64.P0.SqData

set_option exponentiation.threshold 2000

/-- `PIh ± 1` are binary64 values. -/
theorem sq_PIh_grid : OnGrid (val (d64 wPIh) - 1) ∧ OnGrid (val (d64 wPIh) + 1) := by
  rw [sp64_PIh.2]
  constructor
  · have := sq_onGrid_q (884279719003555 - 2 ^ 48) 48 (by norm_num) (by norm_num)
    convert this using 1; push_cast; ring
  · have := sq_onGrid_q (884279719003555 + 2 ^ 48) 48 (by norm_num) (by norm_num)
    convert this using 1; push_cast; ring

/-- Below `1/2`: `π/2 - σ·arcsin a`, `ku = -σ·a`. -/
private theorem sq_acosA {a k : Binary64} (fa : Fin64 a) (fk : Fin64 k) {σ : ℝ} (hσ : |σ| = 1)
    (hk : val k = -σ * val a) (ha0 : 1 / 2 ^ 55 ≤ val a) (hl : val a < 1 / 2) :
    Fin64 (sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) k (d64 wPI2h) (d64 wPI2l)
      (d64 wZero64)) ∧
    |val (sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) k (d64 wPI2h) (d64 wPI2l)
      (d64 wZero64)) - (Real.pi / 2 - σ * Real.arcsin (val a))| ≤
      ulp (Real.pi / 2 - σ * Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  obtain ⟨fw, hw0, hw1, ew, fzh, hzh⟩ := sq_wA fa hA.le hl
  have hka : |val k| = val a := by rw [hk, abs_mul, abs_neg, hσ, one_mul, abs_of_pos hA]
  have hku : |val k| ≤ 1 := by rw [hka]; linarith only [hl]
  have hsub := sq_sub1 f2h fk (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
    sq_PI2h_grid.2 hku
  obtain ⟨fy, v, hv, hvb⟩ := sqTail_err fw fzh fk f2h f2l fz hw0 hw1 hku
    (by rw [v2h]; norm_num) (by rw [v2l]; norm_num) hsub hzh
    (by rw [vz]; norm_num) (by rw [vz]; norm_num) (by rw [vz]; norm_num)
  rw [vz] at hvb
  simp only [mul_zero, add_zero] at hvb
  have hc := sqA_core hA.le hl.le hw0 hw1 ew
  have hp := sp64_pi2.1
  have hθ0 := Real.arcsin_nonneg.2 hA.le
  have hθ1 := sq_asin_le hA.le hl.le
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hsθ : |σ * Real.arcsin (val a)| ≤ 53 / 100 := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg hθ0]; exact hθ1
  have hf1 : 1 ≤ Real.pi / 2 - σ * Real.arcsin (val a) := by
    linarith only [hpi, (abs_le.1 hsθ).2]
  refine ⟨fy, sq_final hv (B := 3 / 2 ^ 57) ?_ ?_⟩
  · have hV : |val k * val (a * a)| ≤ 1 / 8 := by
      rw [abs_mul, hka, abs_of_nonneg hw0]
      nlinarith only [hA, hl, hw0, hw1]
    have e : v - (Real.pi / 2 - σ * Real.arcsin (val a)) =
        (v - (val (d64 wPI2h) + val (d64 wPI2l) + val k + val k * val (a * a) * hb sqP (val (a * a)))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
        σ * (val a + val a * val (a * a) * hb sqP (val (a * a)) - Real.arcsin (val a)) := by
      rw [hk]; ring
    rw [e]
    have hσc : |σ * (val a + val a * val (a * a) * hb sqP (val (a * a)) - Real.arcsin (val a))| ≤
        9 / 4 / 2 ^ 57 * val a := by rw [abs_mul, hσ, one_mul]; exact hc
    have s1 := abs_sub ((v - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
        val k * val (a * a) * hb sqP (val (a * a)))) + (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2))
      (σ * (val a + val a * val (a * a) * hb sqP (val (a * a)) - Real.arcsin (val a)))
    have s2 := abs_add_le (v - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
        val k * val (a * a) * hb sqP (val (a * a)))) (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
    linarith only [s1, s2, hvb, hV, hp, hσc, hl]
  · have hu := ulp_ge_pow (v := Real.pi / 2 - σ * Real.arcsin (val a)) (E := 0) (by
      rw [abs_of_pos (by linarith only [hf1])]; norm_num; exact hf1)
    norm_num at hu ⊢
    linarith only [hu]

/-- From `1/2` up, `x ≥ 0`: `2·arcsin √w`. -/
private theorem sq_acosBp {a : Binary64} (fa : Fin64 a) (hl : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (sqTail ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64) (d64 wZero64)
      (d64 wZero64) (d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64))) ∧
    |val (sqTail ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64) (d64 wZero64)
      (d64 wZero64) (d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64))) - Real.arccos (val a)| ≤
      ulp (Real.arccos (val a)) := by
  obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
  set wb := (d64 wOne64 - a) * d64 wHalf64
  have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
  have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
  obtain ⟨fzh, fq, hz0, hz1, ez, eq, hq1, b1, b2⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt wb
  set q := d64 wOne64 / wb
  have hzh : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fk, vk⟩ := sq_mul2 fzh sq_two.1 hzh (Or.inl sq_two.2)
  rw [sq_two.2] at vk
  have hku : |val (zh * d64 wTwo64)| ≤ 1 := by
    rw [vk, abs_mul, abs_of_nonneg hz0]; norm_num; linarith only [hz1]
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fy, v, hv, hvb⟩ := sqTail_err fw fzh fk fz fz fq (by linarith only [hw0]) hw1
    hku (by rw [vz]; norm_num) (by rw [vz]; norm_num) (sq_sub0 fz fk vz hku) hzh hq1 b1 b2
  rw [vk, vz] at hvb
  have hc := sqB_core hw0 hw1 ez eq
  obtain ⟨-, hz2, -, hz27⟩ : 0 ≤ √(val wb) ∧ √(val wb) * √(val wb) = val wb ∧ True ∧
      1 / 2 ^ 27 ≤ √(val wb) := by
    refine ⟨Real.sqrt_nonneg _, Real.mul_self_sqrt (by linarith only [hw0]), trivial, ?_⟩
    rw [show (1 : ℝ) / 2 ^ 27 = √(1 / 2 ^ 54) by
      rw [show (1 : ℝ) / 2 ^ 54 = (1 / 2 ^ 27) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hw0
  have hz := sq_sqrt_le (by linarith only [hw0] : 0 ≤ val wb) hw1
  -- `arccos a = 2·arcsin √w ≥ 2√w`
  have hf : Real.arccos (val a) = 2 * Real.arcsin √(val wb) := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, vw, sq_halve hl ha1.le]; ring
  have hfz : √(val wb) ≤ Real.arcsin √(val wb) := by
    have := Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg (val wb)))
    rwa [Real.sin_arcsin (by linarith only [hz27]) (by linarith only [hz])] at this
  have hzr : val zh ≤ √(val wb) + 1 / 2 ^ 52 * √(val wb) := by
    have := (abs_le.1 ez).2; linarith only [this, hz27]
  refine ⟨fy, sq_final hv (B := 10 / 2 ^ 57 * √(val wb)) ?_ ?_⟩
  · have hV : |val zh * 2 * val wb| ≤ (√(val wb) + 1 / 2 ^ 52 * √(val wb)) * 2 * (1 / 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_two, abs_of_pos (show (0 : ℝ) < val wb by
        linarith only [hw0])]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hzr (by norm_num)) hw1 (by linarith only [hw0])
        (by positivity)
    have e : v - Real.arccos (val a) =
        (v - (0 + 0 + val zh * 2 + (val wb - val zh * val zh) * (val zh * val q) +
          val zh * 2 * val wb * hb sqP (val wb))) +
        (2 * val zh + (val wb - val zh * val zh) * (val zh * val q) +
          2 * val zh * val wb * hb sqP (val wb) - 2 * Real.arcsin √(val wb)) := by
      rw [hf]; ring
    rw [e]
    have s := abs_add_le (v - (0 + 0 + val zh * 2 + (val wb - val zh * val zh) * (val zh * val q) +
          val zh * 2 * val wb * hb sqP (val wb)))
        (2 * val zh + (val wb - val zh * val zh) * (val zh * val q) +
          2 * val zh * val wb * hb sqP (val wb) - 2 * Real.arcsin √(val wb))
    have h98 : (1 : ℝ) / 2 ^ 98 ≤ 1 / 2 ^ 71 * √(val wb) := by
      have := mul_le_mul_of_nonneg_left hz27 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 71)
      norm_num at this ⊢; linarith only [this]
    have hV' : 7 / 10 / 2 ^ 53 * |val zh * 2 * val wb| ≤ 7 / 10 / 2 ^ 53 * (1 / 2) * √(val wb) +
        7 / 10 / 2 ^ 53 * (1 / 2 ^ 53) * √(val wb) := by
      refine (mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 7 / 10 / 2 ^ 53)).trans
        (le_of_eq ?_)
      ring
    refine s.trans ((add_le_add hvb hc).trans ?_)
    norm_num at hV' h98 ⊢
    linarith only [hV', h98, hz27]
  · have hu := ulp_ge (Real.arccos (val a))
    rw [abs_of_nonneg (Real.arccos_nonneg _), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num,
      hf] at hu
    rw [hf]
    linarith only [hu, hfz, hz27]

/-- From `1/2` up, `x < 0`: `π - 2·arcsin √w`. -/
private theorem sq_acosBn {a : Binary64} (fa : Fin64 a) (hl : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (sqTail ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
      (-(ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64)) (d64 wPIh)
      (d64 wPIl) (-(d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64)))) ∧
    |val (sqTail ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
      (-(ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64)) (d64 wPIh)
      (d64 wPIl) (-(d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64)))) - Real.arccos (-val a)| ≤
      ulp (Real.arccos (-val a)) := by
  obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
  set wb := (d64 wOne64 - a) * d64 wHalf64
  have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
  have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
  obtain ⟨fzh, fq, hz0, hz1, ez, eq, hq1, b1, b2⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt wb
  set q := d64 wOne64 / wb
  have hzh : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fk', vk'⟩ := sq_mul2 fzh sq_two.1 hzh (Or.inl sq_two.2)
  have fk := neg_fin fk'
  have vk : val (-(zh * d64 wTwo64)) = val zh * -2 := by
    rw [val_neg fk', vk', sq_two.2]; ring
  have hku : |val (-(zh * d64 wTwo64))| ≤ 1 := by
    rw [vk, abs_mul, abs_of_nonneg hz0]; norm_num; linarith only [hz1]
  obtain ⟨fph, vph⟩ := sp64_PIh
  obtain ⟨fpl, vpl⟩ := sp64_PIl
  have hsub := sq_sub1 fph fk (by rw [vph]; norm_num) (by rw [vph]; norm_num) sq_PIh_grid.1
    sq_PIh_grid.2 hku
  have vnq := val_neg fq
  obtain ⟨fy, v, hv, hvb⟩ := sqTail_err fw fzh fk fph fpl (neg_fin fq) (by linarith only [hw0]) hw1
    hku (by rw [vph]; norm_num) (by rw [vpl]; norm_num) hsub hzh
    (by rw [vnq, abs_neg]; exact hq1) (by rw [vnq, mul_neg, abs_neg]; exact b1)
    (by rw [vnq, mul_neg, mul_neg, abs_neg]; exact b2)
  rw [vnq, vk] at hvb
  have hc := sqB_core hw0 hw1 ez eq
  have hp := sp64_pi.1
  have hz := sq_sqrt_le (by linarith only [hw0] : 0 ≤ val wb) hw1
  have hθ1 := sq_asin_le (Real.sqrt_nonneg (val wb)) hz
  have hf : Real.arccos (-val a) = Real.pi - 2 * Real.arcsin √(val wb) := by
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, vw, sq_halve hl ha1.le]; ring
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hf2 : 2 ≤ Real.arccos (-val a) := by rw [hf]; linarith only [hpi, hθ1]
  refine ⟨fy, sq_final hv (B := 5 / 2 ^ 57) ?_ ?_⟩
  · have hV : |val zh * -2 * val wb| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_pos (show (0 : ℝ) < val wb by
        linarith only [hw0])]
      norm_num
      nlinarith only [hz0, hz1, hw0, hw1]
    have e : v - Real.arccos (-val a) =
        (v - (val (d64 wPIh) + val (d64 wPIl) + val zh * -2 +
          (val wb - val zh * val zh) * (val zh * -val q) + val zh * -2 * val wb * hb sqP (val wb))) +
        (val (d64 wPIh) + val (d64 wPIl) - Real.pi) -
        (2 * val zh + (val wb - val zh * val zh) * (val zh * val q) +
          2 * val zh * val wb * hb sqP (val wb) - 2 * Real.arcsin √(val wb)) := by
      rw [hf]; ring
    rw [e]
    have s1 := abs_sub ((v - (val (d64 wPIh) + val (d64 wPIl) + val zh * -2 +
          (val wb - val zh * val zh) * (val zh * -val q) + val zh * -2 * val wb * hb sqP (val wb))) +
        (val (d64 wPIh) + val (d64 wPIl) - Real.pi))
      (2 * val zh + (val wb - val zh * val zh) * (val zh * val q) +
          2 * val zh * val wb * hb sqP (val wb) - 2 * Real.arcsin √(val wb))
    have s2 := abs_add_le (v - (val (d64 wPIh) + val (d64 wPIl) + val zh * -2 +
          (val wb - val zh * val zh) * (val zh * -val q) + val zh * -2 * val wb * hb sqP (val wb)))
        (val (d64 wPIh) + val (d64 wPIl) - Real.pi)
    linarith only [s1, s2, hvb, hV, hp, hc, hz]
  · have hu := ulp_ge_pow (v := Real.arccos (-val a)) (E := 1) (by
      rw [abs_of_pos (by linarith only [hf2])]; norm_num; linarith only [hf2])
    norm_num at hu ⊢
    linarith only [hu]

/-- `arccos x` from `a = |x|`, `2^-55 ≤ a < 1`, and the word `ux` of `x`. -/
theorem sq_acosK {a : Binary64} {ux : BitVec 64} {X : ℝ} (fa : Fin64 a) (ha0 : 1 / 2 ^ 55 ≤ val a)
    (ha1 : val a < 1)
    (ht : (bits64 a).toNat < (0x3fe0000000000000#64).toNat → val a < 1 / 2)
    (hf : ¬ (bits64 a).toNat < (0x3fe0000000000000#64).toNat → 1 / 2 ≤ val a)
    (hp : ux.toNat < (0x8000000000000000#64).toNat → X = val a)
    (hn : ¬ ux.toNat < (0x8000000000000000#64).toNat → X = -val a) :
    Fin64 (sqAcosK a ux) ∧ |val (sqAcosK a ux) - Real.arccos X| ≤ ulp (Real.arccos X) := by
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · by_cases hs : ux.toNat < (0x8000000000000000#64).toNat
    · have e : sqAcosK a ux = sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) (-a) (d64 wPI2h)
          (d64 wPI2l) (d64 wZero64) := by
        simp only [sqAcosK, h, hs, decide_true, ↓reduceIte]
      rw [e, hp hs, Real.arccos_eq_pi_div_two_sub_arcsin]
      have k := sq_acosA (σ := 1) fa (neg_fin fa) (by norm_num) (by rw [val_neg fa]; ring) ha0 (ht h)
      simpa only [one_mul] using k
    · have e : sqAcosK a ux = sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) a (d64 wPI2h)
          (d64 wPI2l) (d64 wZero64) := by
        simp only [sqAcosK, h, hs, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [e, hn hs, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
      have k := sq_acosA (σ := -1) fa fa (by norm_num) (by ring) ha0 (ht h)
      simpa only [neg_one_mul] using k
  · by_cases hs : ux.toNat < (0x8000000000000000#64).toNat
    · have e : sqAcosK a ux = sqTail ((d64 wOne64 - a) * d64 wHalf64)
          (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
          (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64) (d64 wZero64)
          (d64 wZero64) (d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64)) := by
        simp only [sqAcosK, h, hs, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [e, hp hs]; exact sq_acosBp fa (hf h) ha1
    · have e : sqAcosK a ux = sqTail ((d64 wOne64 - a) * d64 wHalf64)
          (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
          (-(ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wTwo64)) (d64 wPIh)
          (d64 wPIl) (-(d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64))) := by
        simp only [sqAcosK, h, hs, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [e, hn hs]; exact sq_acosBn fa (hf h) ha1

/-- Tiny `x`: `RN(π/2)`. -/
private theorem sq_acos_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    |val (d64 wPI2h) - Real.arccos x| ≤ 2 ^ (0 : ℤ) * ulp (Real.arccos x) := by
  have hs := sp64_asin_small (h.trans (by norm_num))
  have hs' := abs_le.1 hs
  have hp := abs_le.1 sp64_pi2.2
  have hpi := Real.pi_gt_three
  rw [Real.arccos_eq_pi_div_two_sub_arcsin] at ⊢
  have hu := ulp_ge_pow (v := Real.pi / 2 - Real.arcsin x) (E := 0)
    (by rw [abs_of_pos (by linarith only [hpi, hs'.2, h])]; norm_num; linarith only [hpi, hs'.2, h])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  rw [zpow_zero, one_mul, abs_le]; constructor <;> linarith only [hp.1, hp.2, hs'.1, hs'.2, hu, h]

/-- At `-1`: `RN(π)`. -/
private theorem sq_PIh_ulp : |val (d64 wPIh) - Real.pi| ≤ ulp Real.pi := by
  have hp := sp64_pi.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.pi) (E := 1)
    (by rw [abs_of_pos (by linarith only [hpi])]; norm_num; linarith only [hpi])
  rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 2 / 2 ^ 52 by norm_num] at hu
  linarith only [hp, hu]

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem acosSqF_nan : ArcNaN64 acosSqF := by
  intro x hx
  unfold acosSqF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acos_p0` on the square-root reduction is faithful**, with no axiom. -/
theorem acosSqF_faithful : AcosSpec64 acosSqF 0 := by
  refine ⟨fun x hx hx1 => ?_, acosSqF_nan⟩
  unfold acosSqF
  rw [sp64_absW, sp64_bits]
  split_ifs with h1 h2 h3 h4
  · -- tiny: `RN(π/2)`
    refine ⟨sp64_PI2h.1, sq_acos_tiny ?_⟩
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rwa [sp64_wa_ac, max_self] at this
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
    have hc' : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    have hvx := sp64_val_sign hx hn
    have hm := sq_acosK (ux := bits64 x) (X := val x) fa
      (by rw [va, ← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← sp64_wa_one]; exact sp64_lt hn h1)
      (fun h => by
        rw [hb, hc] at h; rw [va, ← hw]
        exact sp64_lt hn h)
      (fun h => by
        rw [hb, hc] at h; rw [va, ← hw]
        exact sp64_le (by norm_num) (not_lt.1 h))
      (fun h => by
        rw [hc', sp64_bits] at h; rw [hvx, va]; simp only [h, ↓reduceIte, one_mul])
      (fun h => by
        rw [hc', sp64_bits] at h; rw [hvx, va]; simp only [h, ↓reduceIte, neg_one_mul])
    rw [zpow_zero, one_mul]
    exact hm
  · -- `1`: `0`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
      Real.arccos_one]
    obtain ⟨fz, vz⟩ := sp64_zero64
    refine ⟨fz, ?_⟩
    rw [vz, sub_zero, abs_zero, zpow_zero, one_mul]
    have := ulp_ge 0
    simpa using this
  · -- `-1`: `RN(π)`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
      neg_one_mul, Real.arccos_neg_one, zpow_zero, one_mul]
    exact ⟨sp64_PIh.1, sq_PIh_ulp⟩
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atan
