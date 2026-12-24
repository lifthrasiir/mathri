/-
**A double-double times a binary64**, the middle step of the double-double mid paths:
`(Lh, Ll)·ns ≈ (ph, pl2)` with `ph = RN(ns·Lh)`, with FMA (`ddMul_spec`) and with Dekker's product
(`ddMulN_spec`). `compoundn` multiplies by its integer `n`, `pow` by `y`.
-/
module

public import Mathri.F64.TwoProd
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- **The double-double product** of `(Lh, Ll)` by a binary64 `ns`, `|ns| = N ≤ 2^13`: the head
`ph`, the tail `pl2` and their error. -/
theorem ddMul_spec {Lh Ll ns : Binary64} (fh : Fin64 Lh) (fl : Fin64 Ll) (fn : Fin64 ns)
    {N : ℝ} (hn : |val ns| = N) (hN2 : N ≤ 2 ^ 13) (hh : |val Lh| ≤ 2000)
    (hl : |val Ll| ≤ |val Lh| / 2 ^ 52) :
    let ph := ns * Lh
    let pl := ExecFloat.Binary.fma ns Lh (-ph)
    let pl2 := ExecFloat.Binary.fma ns Ll pl
    Fin64 ph ∧ Fin64 pl2 ∧ |val ph - val ns * val Lh| ≤ u * |val ns * val Lh| + η ∧
      |val pl2| ≤ |val ns * val Lh| / 2 ^ 50 + 8 * η ∧
      |val ph + val pl2 - val ns * (val Lh + val Ll)| ≤
        |val ns * val Lh| / 2 ^ 103 + 8 * η := by
  intro ph pl pl2
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hE0 : 0 < E := by rw [hEq]; exact hη0
  have hE1 : E ≤ 1 / 2 ^ 300 := by
    rw [hEq]; unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -300 by norm_num)) ?_
    norm_num
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u := ⟨_, rfl⟩
  have hu : U = 1 / 2 ^ 53 := by rw [hU]; unfold u; norm_num
  have rerr' : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ U * |z| + E := fun z => by
    rw [hU]; exact rerr z
  rw [← hEq, ← hU]
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 80 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  set Z := val ns * val Lh with hZ
  have hZb : |Z| ≤ 2 ^ 26 := by
    rw [hZ, abs_mul, hn]
    exact (mul_le_mul hN2 hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have fph : Fin64 ph := mul_fin fn fh (big (hZb.trans (by norm_num)))
  have vph : val ph = Model.roundAt fmt Z := mul_val fph
  have eq1 : |val ph - Z| ≤ U * |Z| + E := by rw [vph]; exact rerr' Z
  have hR : val ns * val Lh + val (-ph) = Z - val ph := by rw [val_neg fph, ← hZ]; ring
  have hR1 : |Z - val ph| ≤ U * |Z| + E := by rw [abs_sub_comm]; exact eq1
  have huZ : U * |Z| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hZb (show 0 ≤ U by rw [hu]; positivity)
    exact this.trans (by rw [hu]; norm_num)
  have fpl : Fin64 pl := fma_fin fn fh (neg_fin fph) (big (by
    rw [hR]; exact hR1.trans (le_trans (add_le_add huZ hE1) (by norm_num))))
  have vpl : val pl = Model.roundAt fmt (Z - val ph) := by
    show val (ExecFloat.Binary.fma ns Lh (-ph)) = _
    rw [fma_val fpl, hR]
  have h0 : 0 ≤ U * |Z| := mul_nonneg (by rw [hu]; positivity) (abs_nonneg Z)
  have z0 := abs_nonneg Z
  have e2 : |val pl - (Z - val ph)| ≤ U * (U * |Z| + E) + E := by
    have h := rerr' (Z - val ph)
    rw [← vpl] at h
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hR1 (by rw [hu]; positivity)) _)
  have hLl : |val ns * val Ll| ≤ |Z| / 2 ^ 52 := by
    rw [hZ, abs_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  set t := val ns * val Ll + val pl with ht
  have hu2 : |Z| / 2 ^ 52 = 2 * U * |Z| := by rw [hu]; ring
  have htb : |t| ≤ 4 * U * |Z| + 4 * E := by
    have h1 := abs_add_le (val ns * val Ll) (val pl)
    rw [← ht] at h1
    have h2 := abs_sub_abs_le_abs_sub (val pl) (Z - val ph)
    have h3 : U * (U * |Z| + E) ≤ U * |Z| / 2 + E := by
      have h4 := mul_le_mul_of_nonneg_right (show U ≤ 1 / 2 by rw [hu]; norm_num) h0
      have h5 := mul_le_mul_of_nonneg_right (show U ≤ 1 by rw [hu]; norm_num) hE0.le
      have e : U * (U * |Z| + E) = U * (U * |Z|) + U * E := by ring
      linarith only [h4, h5, e]
    linarith only [h1, h2, h3, e2, hR1, hLl, hu2, h0, hE0]
  have htb1 : |t| ≤ 8 := by
    linarith only [htb, huZ, hE1]
  have fs : Fin64 pl2 := fma_fin fn fl fpl (big (by
    rw [← ht]; exact htb1.trans (by norm_num)))
  have vs : val pl2 = Model.roundAt fmt t := by
    show val (ExecFloat.Binary.fma ns Ll pl) = _
    rw [fma_val fs]
  have es : |val pl2 - t| ≤ U * |t| + E := by rw [vs]; exact rerr' t
  have hut : U * |t| ≤ U * (4 * U * |Z| + 4 * E) :=
    mul_le_mul_of_nonneg_left htb (by rw [hu]; positivity)
  have hs : |val pl2| ≤ |t| * (1 + U) + E := by
    have := abs_sub_abs_le_abs_sub (val pl2) t
    have e : |t| * (1 + U) = |t| + U * |t| := by ring
    linarith only [this, es, e]
  refine ⟨fph, fs, eq1, ?_, ?_⟩
  · have hs' := hs.trans (add_le_add_left (mul_le_mul_of_nonneg_right htb
      (show 0 ≤ 1 + U by rw [hu]; positivity)) E)
    rw [hu] at hs' h0
    linarith only [hs', hE0, z0, h0]
  · have e : val ph + val pl2 - val ns * (val Lh + val Ll) =
        (val pl - (Z - val ph)) + (val pl2 - t) := by rw [ht, hZ]; ring
    rw [e]
    have h1 := abs_add_le (val pl - (Z - val ph)) (val pl2 - t)
    have a2 := es.trans (add_le_add_left hut E)
    have a1 := e2
    rw [hu] at a1 a2
    linarith only [h1, a1, a2, hE0, z0]

/-- `ddMul_spec` without FMA, where Dekker's product `dkP` gives the head's error exactly. -/
theorem ddMulN_spec {Lh Ll ns : Binary64} (fh : Fin64 Lh) (fl : Fin64 Ll) (fn : Fin64 ns)
    (hdk : |val Lh| < 2 ^ (11 : ℤ) → Fin64 (dkP ns Lh (ns * Lh)) ∧
      val (dkP ns Lh (ns * Lh)) = val ns * val Lh - val (ns * Lh)) {N : ℝ}
    (hn : |val ns| = N) (hN2 : N ≤ 2 ^ 13) (hh : |val Lh| ≤ 2000)
    (hl : |val Ll| ≤ |val Lh| / 2 ^ 52) :
    let ph := ns * Lh
    let pl := dkP ns Lh ph
    let pl2 := ns * Ll + pl
    Fin64 ph ∧ Fin64 pl2 ∧ |val ph - val ns * val Lh| ≤ u * |val ns * val Lh| + η ∧
      |val pl2| ≤ |val ns * val Lh| / 2 ^ 50 + 8 * η ∧
      |val ph + val pl2 - val ns * (val Lh + val Ll)| ≤
        |val ns * val Lh| / 2 ^ 103 + 8 * η := by
  intro ph pl pl2
  obtain ⟨E, hEq⟩ : ∃ E : ℝ, E = η := ⟨_, rfl⟩
  have rerr : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ u * |z| + E := fun z => by
    rw [hEq]; exact roundAt_err z
  have hη0 : (0 : ℝ) < η := two_zpow_pos _
  have hE0 : 0 < E := by rw [hEq]; exact hη0
  have hE1 : E ≤ 1 / 2 ^ 300 := by
    rw [hEq]; unfold η
    refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show (-1075 : ℤ) ≤ -300 by norm_num)) ?_
    norm_num
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = u := ⟨_, rfl⟩
  have hu : U = 1 / 2 ^ 53 := by rw [hU]; unfold u; norm_num
  have rerr' : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ U * |z| + E := fun z => by
    rw [hU]; exact rerr z
  rw [← hEq, ← hU]
  have big : ∀ {v : ℝ}, |v| ≤ 2 ^ 80 → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  set Z := val ns * val Lh with hZ
  have hZb : |Z| ≤ 2 ^ 26 := by
    rw [hZ, abs_mul, hn]
    exact (mul_le_mul hN2 hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have fph : Fin64 ph := mul_fin fn fh (big (hZb.trans (by norm_num)))
  have vph : val ph = Model.roundAt fmt Z := mul_val fph
  have eq1 : |val ph - Z| ≤ U * |Z| + E := by rw [vph]; exact rerr' Z
  have huZ : U * |Z| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hZb (show 0 ≤ U by rw [hu]; positivity)
    exact this.trans (by rw [hu]; norm_num)
  obtain ⟨fpl, vpl0⟩ := hdk (lt_of_le_of_lt hh (by norm_num))
  have vpl : val pl = Z - val ph := vpl0
  have h0 : 0 ≤ U * |Z| := mul_nonneg (by rw [hu]; positivity) (abs_nonneg Z)
  have z0 := abs_nonneg Z
  have hR1 : |val pl| ≤ U * |Z| + E := by rw [vpl, abs_sub_comm]; exact eq1
  have hLl : |val ns * val Ll| ≤ |Z| / 2 ^ 52 := by
    rw [hZ, abs_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  have hLl1 : |val ns * val Ll| ≤ 1 := by
    refine hLl.trans ?_
    rw [div_le_one (by positivity)]; exact hZb.trans (by norm_num)
  have fm : Fin64 (ns * Ll) := mul_fin fn fl (big (hLl1.trans (by norm_num)))
  set p := val (ns * Ll) with hp
  have ep : |p - val ns * val Ll| ≤ U * |val ns * val Ll| + E := by
    rw [hp, mul_val fm]; exact rerr' _
  have hu2 : |Z| / 2 ^ 52 = 2 * U * |Z| := by rw [hu]; ring
  have hUL : U * |val ns * val Ll| ≤ U * |Z| / 2 := by
    have := mul_le_mul_of_nonneg_left hLl (show 0 ≤ U by rw [hu]; positivity)
    refine this.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left z0 (by norm_num) (by norm_num)) (by rw [hu]; positivity)
  have hpb : |p| ≤ |Z| / 2 ^ 52 + U * |Z| / 2 + E := by
    have := abs_sub_abs_le_abs_sub p (val ns * val Ll)
    linarith only [this, ep, hLl, hUL]
  set t := p + val pl with ht
  have htb : |t| ≤ 4 * U * |Z| + 4 * E := by
    have h1 := abs_add_le p (val pl)
    rw [← ht] at h1
    linarith only [h1, hpb, hR1, hu2, h0, hE0]
  have htb1 : |t| ≤ 8 := by
    linarith only [htb, huZ, hE1]
  have fs : Fin64 pl2 := add_fin fm fpl (big (by
    rw [← hp, ← ht]; exact htb1.trans (by norm_num)))
  have vs : val pl2 = Model.roundAt fmt t := by
    show val (ns * Ll + dkP ns Lh ph) = _
    exact add_val fs
  have es : |val pl2 - t| ≤ U * |t| + E := by rw [vs]; exact rerr' t
  have hut : U * |t| ≤ U * (4 * U * |Z| + 4 * E) :=
    mul_le_mul_of_nonneg_left htb (by rw [hu]; positivity)
  have hs : |val pl2| ≤ |t| * (1 + U) + E := by
    have := abs_sub_abs_le_abs_sub (val pl2) t
    have e : |t| * (1 + U) = |t| + U * |t| := by ring
    linarith only [this, es, e]
  refine ⟨fph, fs, eq1, ?_, ?_⟩
  · have hs' := hs.trans (add_le_add_left (mul_le_mul_of_nonneg_right htb
      (show 0 ≤ 1 + U by rw [hu]; positivity)) E)
    rw [hu] at hs' h0
    linarith only [hs', hE0, z0, h0]
  · have e : val ph + val pl2 - val ns * (val Lh + val Ll) =
        (p - val ns * val Ll) + (val pl2 - t) := by rw [ht, vpl, hZ]; ring
    rw [e]
    have h1 := abs_add_le (p - val ns * val Ll) (val pl2 - t)
    have a2 := es.trans (add_le_add_left hut E)
    have a1 := ep.trans (add_le_add_left (mul_le_mul_of_nonneg_left hLl
      (show 0 ≤ U by rw [hu]; positivity)) E)
    rw [hu] at a1 a2
    linarith only [h1, a1, a2, hE0, z0]

end Mathri.F64
