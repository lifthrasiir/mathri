/-
**The binary64 `atanpi_p0` is faithful** (`atp64F_faithful`), given the `atan` core's contract
`A64KerOK W`, with no axiom:

* `|x| < 2^-28`: `RN(x/RN(π))`, within `0.97·2^-54` relative of `atanpi x` before the rounding;
* `|x| ≥ 2^54`: `±1/2`, within `2^-54/π` of `atanpi x`;
* between, for `a = |x|`: `K(a)` (`a ≤ 1`) or `π/2 - K(1/a)` (`a > 1`), as a double-double,
  times `1/π` as a double-double (`ap64Mul`), within `2^-54` relative before the last rounding.
-/
module

public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atan.F64.SpecKer
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.Ker
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.Comb
import Mathri.F64.Exact
import Mathri.Real.Atan
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

private theorem piH_word : Fin64 (d64 wPIh) ∧ val (d64 wPIh) = 884279719003555 / 2 ^ 48 :=
  of_decodes (w := wPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

private theorem half_word : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

private theorem atanpiR_neg (t : ℝ) : atanpiR (-t) = -atanpiR t := by
  unfold atanpiR; rw [arctan_neg, neg_div]

private theorem wa_tiny : wordAbs 0x3e30000000000000 = 1 / 2 ^ 28 := by unfold wordAbs; norm_num

/-- `1/RN(π)` above `1/π` by at most `0.703·2^-54` relative. -/
private theorem ipi_close :
    0 ≤ 2 ^ 48 / 884279719003555 - 1 / π ∧
      2 ^ 48 / 884279719003555 - 1 / π ≤ 703 / 1000 / 2 ^ 54 * (1 / π) := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hp : 0 < π := pi_pos
  have e : (2 : ℝ) ^ 48 / 884279719003555 - 1 / π =
      (π * 2 ^ 48 / 884279719003555 - 1) * (1 / π) := by field_simp
  rw [e]
  have hip : 0 < 1 / π := by positivity
  constructor
  · exact mul_nonneg (by norm_num at h1 ⊢; linarith only [h1]) hip.le
  · exact mul_le_mul_of_nonneg_right (by norm_num at h2 ⊢; linarith only [h2]) hip.le

/-- **The tiny path**: `RN(x/RN(π))` is faithful below `2^-28`. -/
private theorem atp64_tiny {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 28) :
    Fin64 (x / d64 wPIh) ∧
      |val (x / d64 wPIh) - atanpiR (val x)| ≤ 2 ^ (0 : ℤ) * ulp (atanpiR (val x)) := by
  obtain ⟨fp, vp⟩ := piH_word
  obtain ⟨fd, vd⟩ := div_ok hx fp (by rw [vp]; norm_num) (by
    rw [vp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 48), div_le_iff₀ (by norm_num)]
    linarith only [h])
  refine ⟨fd, ?_⟩
  rw [vd, vp, zpow_zero, one_mul]
  apply faithful
  set X := val x
  set s := arctan X
  have hu := ulp_ge (atanpiR X)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  -- `|s - X| ≤ 17/16·2^-56·|X|`
  have hX1 : |X| < 1 := lt_of_le_of_lt h (by norm_num)
  have hser := Mathri.Real.atan_series_err hX1 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, mul_zero, zero_add, pow_one,
    Nat.cast_zero, div_one] at hser
  have hX2 : X ^ 2 ≤ 1 / 2 ^ 56 := by
    rw [← sq_abs]
    calc |X| ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ (abs_nonneg X) h 2
      _ = 1 / 2 ^ 56 := by norm_num
  have hX20 : 0 ≤ X ^ 2 := sq_nonneg X
  have hden : 16 / 17 ≤ 1 - X ^ 2 := by linarith only [hX2]
  have hsX : |s - X| ≤ 17 / 16 / 2 ^ 56 * |X| := by
    refine hser.trans ?_
    rw [div_le_iff₀ (by linarith only [hden])]
    have a1 : |X| * X ^ 2 ≤ |X| * (1 / 2 ^ 56) := mul_le_mul_of_nonneg_left hX2 (abs_nonneg X)
    have a2 : 17 / 16 / 2 ^ 56 * |X| * (16 / 17) ≤ 17 / 16 / 2 ^ 56 * |X| * (1 - X ^ 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    linarith only [a1, a2]
  -- in products with `1/π`
  have hip : 0 < 1 / π := by positivity
  obtain ⟨d0, d1⟩ := ipi_close
  set ip := 1 / π
  set A := |X| * ip
  set B := |s - X| * ip
  have hA0 : 0 ≤ A := mul_nonneg (abs_nonneg X) hip.le
  have hB : B ≤ 17 / 16 / 2 ^ 56 * A := by
    have := mul_le_mul_of_nonneg_right hsX hip.le; simp only [A, B]; linarith only [this]
  have hC : (|X| - |s - X|) * ip ≤ |atanpiR X| := by
    unfold atanpiR
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos hip]
    refine mul_le_mul_of_nonneg_right ?_ hip.le
    have := abs_sub_abs_le_abs_sub X s
    rw [abs_sub_comm] at this
    linarith only [this]
  have hC' : A - B ≤ |atanpiR X| := by simp only [A, B]; linarith only [hC]
  have e1 : X / (884279719003555 / 2 ^ 48) - atanpiR X =
      X * (2 ^ 48 / 884279719003555 - ip) - (s - X) * ip := by
    unfold atanpiR; simp only [ip]; field_simp; ring
  have g1 : |X * (2 ^ 48 / 884279719003555 - ip)| ≤ |X| * (703 / 1000 / 2 ^ 54 * ip) := by
    rw [abs_mul, abs_of_nonneg d0]; exact mul_le_mul_of_nonneg_left d1 (abs_nonneg X)
  have g2 : |(s - X) * ip| = B := by rw [abs_mul, abs_of_pos hip]
  have g := abs_sub (X * (2 ^ 48 / 884279719003555 - ip)) ((s - X) * ip)
  have e2 : |X| * (703 / 1000 / 2 ^ 54 * ip) = 703 / 1000 / 2 ^ 54 * A := by simp only [A]; ring
  rw [e1]
  linarith only [g, g1, g2, e2, hB, hC', hu, hA0]

/-- From `2^54` up: `1/2`. -/
private theorem atp64_huge {a : ℝ} (ha : 2 ^ 54 ≤ a) :
    |val (d64 wHalf64) - atanpiR a| ≤ ulp (atanpiR a) := by
  rw [half_word.2]
  obtain ⟨h1, h2⟩ := sp64_atan_big ha
  have hp : 0 < π := pi_pos
  have hp3 := pi_gt_three
  have t1 : 1 / 2 - 1 / 2 ^ 54 ≤ atanpiR a := by
    unfold atanpiR; rw [le_div_iff₀ hp]
    have : (1 / 2 ^ 54 : ℝ) * π ≥ 1 / 2 ^ 54 := by nlinarith only [hp3]
    linarith only [h1, this]
  have t2 : atanpiR a ≤ 1 / 2 := by
    unfold atanpiR; rw [div_le_iff₀ hp]; linarith only [h2]
  have hu := ulp_ge_pow (v := atanpiR a) (E := -2)
    (by rw [abs_of_pos (by linarith only [t1])]; norm_num; linarith only [t1])
  rw [show (2 : ℝ) ^ ((-2 : ℤ) - 52) = 1 / 2 ^ 54 by norm_num] at hu
  rw [abs_le]; constructor <;> linarith only [t1, t2, hu]

/-- The last rounding: a double-double within `2^-54` relative of `f ≥ 0`. -/
private theorem atp64_sum {k : Binary64 × Binary64} {f : ℝ} (fH : Fin64 k.1) (fL : Fin64 k.2)
    (hf : 0 ≤ f) (hb : |val k.1 + val k.2| ≤ 1) (h : |val k.1 + val k.2 - f| ≤ f / 2 ^ 54) :
    Fin64 (a64Sum k) ∧ |val (a64Sum k) - f| ≤ ulp f := by
  obtain ⟨fs, vs⟩ := a64Sum_spec fH fL (by linarith only [hb])
  exact ⟨fs, vs ▸ sp64_faith hf h⟩

/-- `atanpi` of the positive `a`, `2^-28 ≤ a < 2^54`. -/
private theorem atp64K {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 28 ≤ val a) (ha1 : val a < 2 ^ 54)
    (ht : (bits64 a).toNat < wOne64 + 1 → val a ≤ 1)
    (hf : ¬ (bits64 a).toNat < wOne64 + 1 → 1 < val a) :
    Fin64 (ap64K fm W a) ∧ |val (ap64K fm W a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have hp : 0 < π := pi_pos
  have hp3 := pi_gt_three
  have hp4 := pi_lt_four
  obtain ⟨fz, vz⟩ := sp64_zero64
  have hR : atanpiR (val a) = arctan (val a) * (1 / π) := by unfold atanpiR; ring
  have hT0 : 0 ≤ arctan (val a) * (1 / π) := mul_nonneg (arctan_nonneg.2 hA.le) (by positivity)
  unfold ap64K
  split_ifs with h
  · have h1 := ht h
    obtain ⟨fH, fL, hH0, hH1, hL, hE, hT3, hT4⟩ := ap64_ker hK fa fz (by linarith only [ha0]) h1
      (by rw [vz]; simp; positivity) hA (by rw [vz]; simp; positivity)
    obtain ⟨f1, f2, hM, hb⟩ := ap64Mul_spec fm fH fL (T := arctan (val a)) (ε := 18 / 2 ^ 60)
      (by linarith only [hT3, ha0]) (by linarith only [hT4]) hH0 (by linarith only [hH1]) hL
      (by norm_num) (by norm_num) hE
    rw [hR]
    refine atp64_sum f1 f2 hT0 hb ?_
    have : (18 / 2 ^ 60 + 30 / 2 ^ 60 : ℝ) * (arctan (val a) * (1 / π)) ≤
        arctan (val a) * (1 / π) / 2 ^ 54 := by linarith only [hT0]
    linarith only [hM, this]
  · have h1 := hf h
    obtain ⟨fo, vo⟩ := wOne64_spec
    obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := a64DivS_spec (fm := fm) fo fz fa (by rw [vo])
      (by rw [vz, vo]; norm_num) (by linarith only [h1]) ha1.le
      (by rw [vo, le_div_iff₀ hA]; linarith only [ha1]) (by rw [vo]; exact h1.le)
    rw [vo, vz, add_zero] at hQ
    have hr : 0 < 1 / val a := by positivity
    obtain ⟨fH, fL, hH0, hH1, -, hE, hT3, hT4⟩ := ap64_ker hK fqh fql hq0 hq1 hql hr
      (by linarith only [hQ, hr])
    obtain ⟨-, -, -, -, hL, -⟩ := hK _ _ fqh fql hq0 hq1 hql
    dsimp only
    set k := a64Ker W (a64DivS fm (d64 wOne64) (d64 wZero64) a).1
      (a64DivS fm (d64 wOne64) (d64 wZero64) a).2 with hk
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := sp64_PI2_ok
    obtain ⟨g1, g2, hC, hu0, -, hf'⟩ := ap64Comb_spec (k := k) p1 p2 fH fL p3 p4 p5 hH0
      hH1 (hL.trans (by linarith only [hq1]))
    -- `arctan a = π/2 - arctan(1/a)`, `π/4 ≤ arctan a`, `arctan(1/a) ≤ π/4`
    have hinv : arctan (val a) = π / 2 - arctan (1 / val a) := by
      rw [one_div, arctan_inv_of_pos hA, sub_sub_cancel]
    have hq4 : arctan (1 / val a) ≤ π / 4 := by
      rw [← arctan_one]; exact arctan_strictMono.monotone (by rw [div_le_one hA]; exact h1.le)
    have hTlo : π / 4 ≤ arctan (val a) := by linarith only [hinv, hq4]
    have hThi : arctan (val a) ≤ π / 2 := (arctan_lt_pi_div_two _).le
    set T := arctan (val a)
    set T' := arctan (1 / val a)
    have hE' := abs_le.1 hE
    have p6' := abs_le.1 p6
    have hC' := abs_le.1 hC
    have hT'0 : 0 ≤ T' := arctan_nonneg.2 hr.le
    have hpd := pi_gt_d2
    have hpu := pi_lt_d2
    have hK2 : |val (ap64Comb wPI2h wPI2l k).1 + val (ap64Comb wPI2h wPI2l k).2 - T|
        ≤ 26 / 2 ^ 60 * T := by
      rw [abs_le]; constructor <;>
        linarith only [hE'.1, hE'.2, p6'.1, p6'.2, hC'.1, hC'.2, hinv, hq4, hTlo, hT'0, hpd]
    have hf'' : |val (ap64Comb wPI2h wPI2l k).2| ≤ T / 16 := by
      linarith only [hf', hTlo, hp3]
    have hK2' := abs_le.1 hK2
    have hf3 := abs_le.1 hf'
    obtain ⟨f1, f2, hM, hb⟩ := ap64Mul_spec fm g1 g2 (T := T) (ε := 26 / 2 ^ 60)
      (by linarith only [hTlo, hp3]) (by linarith only [hThi, hp4]) (by linarith only [hu0])
      (by linarith only [hK2'.2, hf3.1, hThi, hpu]) hf'' (by norm_num) (by norm_num) hK2
    rw [hR]
    refine atp64_sum f1 f2 hT0 hb ?_
    have : (26 / 2 ^ 60 + 30 / 2 ^ 60 : ℝ) * (T * (1 / π)) ≤ T * (1 / π) / 2 ^ 54 := by
      linarith only [hT0]
    linarith only [hM, this]

/-- `atanpi` on NaN, `±∞` and `±0`. -/
private theorem atp64F_ends (W : A64Words) : AtanpiEnds64 (atp64F fm W) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold atp64F; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact sp64_isNaN_nan
  · unfold atp64F; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atp64F; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; decide
  · have h := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    unfold atp64F; rw [sp64_absW, h]; norm_num
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with e | e <;>
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e] <;> decide +kernel

/-- **`atanpi_p0` is faithful**, given the core's contract, with no axiom. -/
theorem atp64F_faithful {W : A64Words} (hK : A64KerOK W) : AtanpiSpec64 (atp64F fm W) 0 := by
  refine ⟨fun x hx => ?_, atp64F_ends (fm := fm) W⟩
  have hfl := sp64_fin_lt hx
  unfold atp64F
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h1 h2
  · -- tiny: `x/RN(π)`
    refine atp64_tiny hx ?_
    have := sp64_abs_le_of hx (c := 0x3e30000000000000) (by norm_num) h2
    rwa [wa_tiny, max_eq_left (by norm_num)] at this
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hm := atp64K (fm := fm) hK fa
      (by rw [va, ← wa_tiny]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← sp64_wa_huge]; exact sp64_lt hn h1)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_one]
        exact sp64_le hn (by unfold wOne64 at h ⊢; omega))
      (fun h => by
        rw [hb] at h
        have := sp64_le (by unfold wOne64; norm_num) (not_lt.1 h)
        rw [sp64_wa_one1] at this; rw [va]
        exact lt_of_lt_of_le (by norm_num) this)
    rw [va] at hm
    exact sp64_odd atanpiR_neg hx hn hm.1 hm.2
  · -- huge: `±1/2`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    refine sp64_odd atanpiR_neg hx hn half_word.1 (atp64_huge ?_)
    rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)

end Mathri.Atanpi
