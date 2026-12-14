/-
**The binary64 `asin_p0` on the square-root reduction is faithful** (`asinSqF_faithful`), with no
axiom. For `2^-26 ≤ a = |x| < 1`, before the last rounding:

* `a < 1/2`: `a + a·w·P(w)`, `w = RN(a²)`, within `6·2^-57·a`, under `2^-54·arcsin a`;
* `a ≥ 1/2`: `π/2 - (2zh + (w - zh²)·zh·q + 2zh·w·P(w))`, `w = (1 - a)/2`, within `5·2^-57`,
  under `2^-54 ≤ ulp/2` since `arcsin a ≥ 1/2`.

The shell (NaN, `±1`, tiny inputs, `±0`) is that of `Mathri.Atan.F64.P0.SpecAsin`.
-/
module

public import Mathri.Atan.F64.P0.SqRed
public import Mathri.Atan.Spec
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sinh
  Mathri.Atan.F64.P0.SqData

set_option exponentiation.threshold 2000

/-- `PI2h ± 1` are binary64 values. -/
theorem sq_PI2h_grid : OnGrid (val (d64 wPI2h) - 1) ∧ OnGrid (val (d64 wPI2h) + 1) := by
  rw [sp64_PI2h.2]
  constructor
  · have := sq_onGrid_q (884279719003555 - 2 ^ 49) 49 (by norm_num) (by norm_num)
    convert this using 1; push_cast; ring
  · have := sq_onGrid_q (884279719003555 + 2 ^ 49) 49 (by norm_num) (by norm_num)
    convert this using 1; push_cast; ring

/-- Below `1/2`: `arcsin a`. -/
private theorem sq_asinA {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (hl : val a < 1 / 2) :
    Fin64 (sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) a (d64 wZero64) (d64 wZero64)
      (d64 wZero64)) ∧
    |val (sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) a (d64 wZero64) (d64 wZero64)
      (d64 wZero64)) - Real.arcsin (val a)| ≤ ulp (Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fw, hw0, hw1, ew, fzh, hzh⟩ := sq_wA fa hA.le hl
  have ha : |val a| ≤ 1 := by rw [abs_of_pos hA]; linarith only [hl]
  obtain ⟨fy, v, hv, hvb⟩ := sqTail_err fw fzh fa fz fz fz hw0 hw1 ha
    (by rw [vz]; norm_num) (by rw [vz]; norm_num) (sq_sub0 fz fa vz ha) hzh
    (by rw [vz]; norm_num) (by rw [vz]; norm_num) (by rw [vz]; norm_num)
  rw [vz] at hvb
  simp only [mul_zero, zero_add, add_zero] at hvb
  have hc := sqA_core hA.le hl.le hw0 hw1 ew
  have hfa : val a ≤ Real.arcsin (val a) := by
    have := Real.sin_le (Real.arcsin_nonneg.2 hA.le)
    rwa [Real.sin_arcsin (by linarith only [hA]) (by linarith only [hl])] at this
  refine ⟨fy, sq_final hv (B := 6 / 2 ^ 57 * val a) ?_ ?_⟩
  · have hV : |val a * val (a * a)| ≤ val a * (1 / 4) := by
      rw [abs_mul, abs_of_pos hA, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left hw1 hA.le
    have s := abs_add_le (v - (val a + val a * val (a * a) * hb sqP (val (a * a))))
      (val a + val a * val (a * a) * hb sqP (val (a * a)) - Real.arcsin (val a))
    rw [show v - (val a + val a * val (a * a) * hb sqP (val (a * a))) +
      (val a + val a * val (a * a) * hb sqP (val (a * a)) - Real.arcsin (val a)) =
      v - Real.arcsin (val a) by ring] at s
    have h98 : (1 : ℝ) / 2 ^ 98 ≤ 1 / 2 ^ 72 * val a := by
      have := mul_le_mul_of_nonneg_left ha0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 72)
      norm_num at this ⊢; linarith only [this]
    have hc' : |val a + val a * val (a * a) * hb sqP (val (a * a)) - Real.arcsin (val a)| ≤
        9 / 4 / 2 ^ 57 * val a := hc
    linarith only [s, hvb, hV, hc', h98, hA]
  · have hu := ulp_ge (Real.arcsin (val a))
    rw [abs_of_nonneg (Real.arcsin_nonneg.2 hA.le),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    linarith only [hu, hfa, hA]

/-- From `1/2` up: `arcsin a = π/2 - 2·arcsin √((1 - a)/2)`. -/
private theorem sq_asinB {a : Binary64} (fa : Fin64 a) (hl : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (sqTail ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wMTwo64) (d64 wPI2h)
      (d64 wPI2l) (-(d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64)))) ∧
    |val (sqTail ((d64 wOne64 - a) * d64 wHalf64)
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
      (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wMTwo64) (d64 wPI2h)
      (d64 wPI2l) (-(d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64)))) - Real.arcsin (val a)| ≤
      ulp (Real.arcsin (val a)) := by
  set wb := (d64 wOne64 - a) * d64 wHalf64
  obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
  have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
  have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
  obtain ⟨fzh, fq, hz0, hz1, ez, eq, hq1, b1, b2⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt wb
  set q := d64 wOne64 / wb
  have hzh : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fk, vk⟩ := sq_mul2 fzh sq_mtwo.1 hzh (Or.inr sq_mtwo.2)
  rw [sq_mtwo.2] at vk
  have hku : |val (zh * d64 wMTwo64)| ≤ 1 := by
    rw [vk, abs_mul, abs_of_nonneg hz0]; norm_num; linarith only [hz1]
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  have hsub := sq_sub1 f2h fk (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
    sq_PI2h_grid.2 hku
  have vnq := val_neg fq
  obtain ⟨fy, v, hv, hvb⟩ := sqTail_err fw fzh fk f2h f2l (neg_fin fq) (by linarith only [hw0]) hw1
    hku (by rw [v2h]; norm_num) (by rw [v2l]; norm_num) hsub hzh
    (by rw [vnq, abs_neg]; exact hq1) (by rw [vnq, mul_neg, abs_neg]; exact b1)
    (by rw [vnq, mul_neg, mul_neg, abs_neg]; exact b2)
  rw [vnq, vk] at hvb
  have hc := sqB_core hw0 hw1 ez eq
  have hp := sp64_pi2.1
  -- the reduction
  have hz := sq_sqrt_le (by linarith only [hw0] : 0 ≤ val wb) hw1
  have hθ0 := Real.arcsin_nonneg.2 (Real.sqrt_nonneg (val wb))
  have hθ1 := sq_asin_le (Real.sqrt_nonneg (val wb)) hz
  have hf : Real.arcsin (val a) = Real.pi / 2 - 2 * Real.arcsin √(val wb) := by
    rw [vw]; exact sq_halve hl ha1.le
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hf2 : 1 / 2 ≤ Real.arcsin (val a) := by rw [hf]; linarith only [hpi, hθ1]
  refine ⟨fy, sq_final hv (B := 5 / 2 ^ 57) ?_ ?_⟩
  · have hV : |val zh * -2 * val wb| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_pos (show (0 : ℝ) < val wb by linarith only [hw0])]
      norm_num
      nlinarith only [hz0, hz1, hw0, hw1]
    have e : v - Real.arcsin (val a) =
        (v - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 +
          (val wb - val zh * val zh) * (val zh * -val q) + val zh * -2 * val wb * hb sqP (val wb))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
        (2 * val zh + (val wb - val zh * val zh) * (val zh * val q) +
          2 * val zh * val wb * hb sqP (val wb) - 2 * Real.arcsin √(val wb)) := by
      rw [hf]; ring
    rw [e]
    have s1 := abs_sub ((v - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 +
          (val wb - val zh * val zh) * (val zh * -val q) + val zh * -2 * val wb * hb sqP (val wb))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2))
      (2 * val zh + (val wb - val zh * val zh) * (val zh * val q) +
          2 * val zh * val wb * hb sqP (val wb) - 2 * Real.arcsin √(val wb))
    have s2 := abs_add_le (v - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 +
          (val wb - val zh * val zh) * (val zh * -val q) + val zh * -2 * val wb * hb sqP (val wb)))
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
    linarith only [s1, s2, hvb, hV, hp, hc, hz]
  · have hu := ulp_ge_pow (v := Real.arcsin (val a)) (E := -1) (by
      rw [abs_of_pos (by linarith only [hf2])]; norm_num; linarith only [hf2])
    norm_num at hu ⊢
    linarith only [hu]

/-- `arcsin` of the positive `a`, `2^-26 ≤ a < 1`. -/
theorem sq_asinK {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < (0x3fe0000000000000#64).toNat → val a < 1 / 2)
    (hf : ¬ (bits64 a).toNat < (0x3fe0000000000000#64).toNat → 1 / 2 ≤ val a) :
    Fin64 (sqAsinK a) ∧ |val (sqAsinK a) - Real.arcsin (val a)| ≤ ulp (Real.arcsin (val a)) := by
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · have e : sqAsinK a = sqTail (a * a) (ExecFloat.Binary.sqrt (a * a)) a (d64 wZero64)
        (d64 wZero64) (d64 wZero64) := by
      simp only [sqAsinK, h, decide_true, ↓reduceIte]
    rw [e]; exact sq_asinA fa ha0 (ht h)
  · have e : sqAsinK a = sqTail ((d64 wOne64 - a) * d64 wHalf64)
        (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64))
        (ExecFloat.Binary.sqrt ((d64 wOne64 - a) * d64 wHalf64) * d64 wMTwo64) (d64 wPI2h)
        (d64 wPI2l) (-(d64 wOne64 / ((d64 wOne64 - a) * d64 wHalf64))) := by
      simp only [sqAsinK, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e]; exact sq_asinB fa (hf h) ha1

/-- Within `2^-53` relative: within an ulp. -/
private theorem sq_rel_ulp {z f : ℝ} (h : |z - f| ≤ |f| / 2 ^ 53) : |z - f| ≤ 2 ^ (0 : ℤ) * ulp f := by
  have := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [zpow_zero, one_mul]; linarith only [this, h]

/-- `RN(π/2)` is within an ulp of `π/2`. -/
theorem sq_PI2h_ulp : |val (d64 wPI2h) - Real.pi / 2| ≤ ulp (Real.pi / 2) := by
  have hp := sp64_pi2.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.pi / 2) (E := 0)
    (by rw [abs_of_pos (by linarith only [hpi])]; norm_num; linarith only [hpi])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  linarith only [hp, hu]

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem asinSqF_nan : ArcNaN64 asinSqF := by
  intro x hx
  unfold asinSqF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`asin_p0` on the square-root reduction is faithful**, with no axiom. -/
theorem asinSqF_faithful : AsinSpec64 asinSqF 0 := by
  refine ⟨fun x hx hx1 => ?_, asinSqF_nan, fun x hx h0 => ?_⟩
  · unfold asinSqF
    rw [sp64_absW]
    split_ifs with h1 h2 h3
    · -- tiny: `x`
      refine ⟨hx, sq_rel_ulp ?_⟩
      have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at this
      exact sp64_asin_tiny this
    · -- main
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
      have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
      have hm := sq_asinK fa
        (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
        (by rw [va, ← sp64_wa_one]; exact sp64_lt hn h1)
        (fun h => by
          rw [hb, hc] at h; rw [va, ← hw]
          exact sp64_lt hn h)
        (fun h => by
          rw [hb, hc] at h; rw [va, ← hw]
          exact sp64_le (by norm_num) (not_lt.1 h))
      rw [va] at hm
      exact sp64_odd Real.arcsin_neg hx hn hm.1 hm.2
    · -- `±1`: `±RN(π/2)`
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      refine sp64_odd Real.arcsin_neg hx hn sp64_PI2h.1 ?_
      rw [he, sp64_wa_one, Real.arcsin_one]
      exact sq_PI2h_ulp
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · have h := sp64_zero hx h0
    unfold asinSqF wOne64; rw [sp64_absW, h]; norm_num

end Mathri.Atan
