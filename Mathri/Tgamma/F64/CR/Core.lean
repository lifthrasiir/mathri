/-
The accurate path of the binary64 `tgamma` on an input `x` (`tgAccN`): the engine's words
`bits x`, `RN(1/|x|)` and `x - round(x)`, the cell of `|Γ(x)|` they give (`acc_cellOK`, on the
axiom `Mathri.TMD.tgamma_tmd`) and the sign word of `Γ(x)` (`tgSgn`).
-/
module

public import Mathri.Tgamma.F64.CR.Ends
public import Mathri.Tgamma.F64.CR.LinAsm
public import Mathri.Tgamma.F64.Fn
public import Mathri.Lgamma.F64.CR.LinData
public import Mathri.Lgamma.F64.CR.AccLAux
import Mathri.Tgamma.F64.CR.AccOut
import Mathri.Tgamma.F64.CR.FastLarge
import Mathri.Lgamma.F64.CR.AccLAbs
import Mathri.Lgamma.F64.CR.AccSeed
import Mathri.Tgamma.F64.Red
import Mathri.Tgamma.F64.Cell
import Mathri.Pow.F64.Core
import Mathri.Real.GammaBounds
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Lgamma FloatLib.Floats
open Mathri.Lgamma (lgam)

set_option exponentiation.threshold 2500

/-- `1.0`. -/
def tgOne : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- The sign word of `Γ(x)` (`x` no pole): `tgSign` below zero. -/
noncomputable def tgSgn (x : Binary64) : BitVec 64 :=
  if decide (x < ExecFloat.Binary.ofNatBits 0) then tgSign x else 0#64

/-- **The cell of the accurate path**. -/
noncomputable def tgAccN (x : Binary64) : ℕ :=
  tg_accurate_word Mathri.Pow.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x)
    (ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x))
    (ExecFloat.Binary.toNatBits (tgTt x))

/-! ## The inputs -/

theorem tgOne_spec : Fin64 tgOne ∧ val tgOne = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show tgOne = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 from rfl, v]; simp⟩

/-- `x` against `+0`. -/
theorem lt_zero_iff {x : Binary64} (fx : Fin64 x) :
    decide (x < ExecFloat.Binary.ofNatBits 0) = true ↔ val x < 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Mathri.Pow.lt_dec fx f, v, Rat.cast_zero]

private theorem wval_mod (y : Binary64) (fy : Fin64 y) :
    wval (ExecFloat.Binary.toNatBits y % 2 ^ 63) = |val y| := by
  have h := sp64_fin_lt fy
  rw [wval_eq_wordVal (by omega), ← val_abs fy,
    val_eq_wordVal (abs_fin fy) (by rw [toNatBits_abs64]; omega), toNatBits_abs64]

private theorem wME_abs (w : ℕ) : (wME (w % 2 ^ 63)).2 = (wME w).2 := by
  have e : w % 2 ^ 63 / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 := by omega
  have f : w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 := by omega
  unfold wME
  dsimp only
  rw [e, f]

/-- The engine's signed value of a finite word. -/
theorem wsval_bits {y : Binary64} (fy : Fin64 y) :
    wsval (ExecFloat.Binary.toNatBits y) = val y := by
  set w := ExecFloat.Binary.toNatBits y with hw
  have a : wval w = |val y| := by
    have h : wval (w % 2 ^ 63) = |val y| := wval_mod y fy
    rw [← h]
    unfold wval
    rw [wME_abs]
  have l : w < 2 ^ 64 := toNatBits_lt64 y
  obtain ⟨s1, s2, -, -⟩ := val_word_sign y fy
  have hs : (wME w).1 = decide (2 ^ 63 ≤ w) := rfl
  unfold wsval
  rw [a, hs]
  by_cases h : 2 ^ 63 ≤ w
  · rw [decide_eq_true h, ite_eq_left rfl, abs_of_nonpos (s2 h)]; ring
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true,
      abs_of_nonneg (s1 (by rw [← hw]; omega)), one_mul]

private theorem half_word : wFix 0xbfe0000000000000 = -wFix 0x3fe0000000000000 ∧
    (0xbfe0000000000000 : ℕ) % 2 ^ 63 = 0x3fe0000000000000 % 2 ^ 63 := by
  constructor <;> decide +kernel

/-- `lgL` does not see the sign of `t = ±1/2`. -/
private theorem lgL_half (ln : ℕ → ℤ) (wx wy ρx ρy : ℕ) :
    lgL ln wx 0x3fe0000000000000 wy ρx ρy = lgL ln wx 0xbfe0000000000000 wy ρx ρy := by
  unfold lgL
  dsimp only
  rw [half_word.1, half_word.2]
  simp only [← sub_eq_add_neg, sub_neg_eq_add, add_comm (gEval (2 ^ 192 + wFix _).toNat)]

/-- `x - round(x)` of the program, up to the sign at the ties. -/
private theorem rt_spec {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ 50)
    (hni : ∀ j : ℤ, val x ≠ j) :
    ∃ M : ℤ, Fin64 (tgTt x) ∧ val (tgTt x) = val x - M ∧ |val x - M| ≤ 1 / 2 ∧
      val x - M ≠ 0 := by
  obtain ⟨M, hM, -, -, fr, vr⟩ := tg_rint fx (hx.trans (by norm_num))
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hM
  exact ⟨M, ft, vt, hM, sub_ne_zero.2 (hni M)⟩

/-- A non-integer `x` of magnitude at least `1/2` is at least `2^-53` from the integers. -/
theorem int_dist {x : Binary64} (fx : Fin64 x) (hx : 1 / 2 ≤ |val x|) (hni : ∀ j : ℤ, val x ≠ j)
    (j : ℤ) : 1 / 2 ^ 53 ≤ |val x - j| := by
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) (-1) (by
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; exact hx)
  rw [show ((-1 : ℤ) - 52) = -53 by norm_num] at hn
  have e : val x - j = ((n - j * 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
    rw [hn, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    push_cast
    ring
  have h0 : n - j * 2 ^ 53 ≠ 0 := by
    intro h
    have e0 := e
    rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at e0
    exact hni j e0
  have h1 : (1 : ℝ) ≤ |((n - j * 2 ^ 53 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  have p : |(1 : ℝ) / 2 ^ 53| = 1 / 2 ^ 53 := abs_of_pos (by positivity)
  rw [e, abs_mul, p]
  exact le_mul_of_one_le_left (by positivity) h1

/-! ## The range of `log |Γ|` -/

private theorem log_fact : Real.log (Real.Gamma 185) ≤ 800 := by
  have e : Real.Gamma 185 = (Nat.factorial 184 : ℝ) := by
    have := Real.Gamma_nat_eq_factorial 184
    norm_num only [Nat.cast_ofNat] at this ⊢
    exact this
  have f : (Nat.factorial 184 : ℝ) ≤ 2 ^ 1130 := by
    have : Nat.factorial 184 ≤ 2 ^ 1130 := by decide +kernel
    exact_mod_cast this
  have h3 := Real.log_le_log (by rw [e]; positivity) (e.le.trans f)
  rw [Real.log_pow] at h3
  have l2 := Real.log_two_lt_d9
  push_cast at h3
  linarith only [h3, l2]

/-- `|log Γ(y)| ≤ 739` on `(0, 172]` from `2^-106` on. -/
private theorem lg_pos {y : ℝ} (h0 : 1 / 2 ^ 106 ≤ y) (h1 : y ≤ 172) :
    abs (Real.log |Real.Gamma y|) ≤ 1000 := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) h0
  have g0 : 0 < Real.Gamma y := Real.Gamma_pos_of_pos y0
  have hlo : 1 / 2 ≤ Real.Gamma y := by
    rcases le_or_gt 1 y with h | h
    · exact Mathri.Real.gamma_ge_half h
    · have e : Real.Gamma y = Real.Gamma (y + 1) / y :=
        (eq_div_iff y0.ne').2 (by rw [Real.Gamma_add_one y0.ne']; ring)
      have a := Mathri.Real.gamma_ge_half (y := y + 1) (by linarith only [y0])
      rw [e, le_div_iff₀ y0]
      linarith only [a, h]
  have l2 := Real.log_two_lt_d9
  have lo := Real.log_le_log (by norm_num) hlo
  rw [one_div, Real.log_inv] at lo
  have hi : Real.log (Real.Gamma y) ≤ 739 := by
    rcases le_or_gt 2 y with h | h
    · exact (lgamma_le_739 h (by linarith only [h1])).2
    have : Real.Gamma y ≤ 2 ^ 106 := by
      rcases le_or_gt y 1 with h' | h'
      · refine (Mathri.Real.gamma_le_inv y0 h').trans ?_
        rw [div_le_iff₀ y0]
        rw [div_le_iff₀ (by positivity)] at h0
        linarith only [h0]
      · exact (Mathri.Real.gamma_le_one h'.le h.le).trans (one_le_pow₀ (by norm_num))
    have h3 := Real.log_le_log g0 this
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith only [h3, l2]
  rw [abs_of_pos g0, abs_le]
  constructor <;> linarith only [lo, hi, l2]

/-- The reflection range: `x` at distance `2^-106` or more from the integers, `-184 < x < 0`. -/
private theorem lg_neg {v : ℝ} {n : ℕ} (hn1 : -(n : ℝ) - 1 + 1 / 2 ^ 106 ≤ v)
    (hn2 : v ≤ -n - 1 / 2 ^ 106) (h : -184 < v) : abs (Real.log |Real.Gamma v|) ≤ 1000 := by
  have p : (0 : ℝ) < 1 / 2 ^ 106 := by positivity
  have p2 : (1 : ℝ) / 2 ^ 106 ≤ 1 / 2 := by norm_num
  have v0 : v < 0 := by linarith only [hn2, p, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have g1 : 1 ≤ 1 - v := by linarith only [v0]
  have gp : 0 < Real.Gamma (1 - v) := Real.Gamma_pos_of_pos (by linarith only [g1])
  have gh := Mathri.Real.gamma_ge_half g1
  have gu : Real.Gamma (1 - v) ≤ Real.Gamma 185 ∨ Real.Gamma (1 - v) ≤ 1 := by
    rcases le_or_gt 2 (1 - v) with a | a
    · left
      exact Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 a)
        (Set.mem_Ici.2 (by norm_num)) (by linarith only [h])
    · exact .inr (Mathri.Real.gamma_le_one g1 a.le)
  have lg : Real.log (Real.Gamma (1 - v)) ≤ 800 := by
    rcases gu with a | a
    · exact (Real.log_le_log gp a).trans log_fact
    · exact (Real.log_nonpos gp.le a).trans (by norm_num)
  have l2 := Real.log_two_lt_d9
  have lg0 := Real.log_le_log (by norm_num) gh
  rw [one_div, Real.log_inv] at lg0
  have ub := Mathri.Real.abs_gamma_le_refl (x := v) p p2 hn1 hn2
  have hs : Real.sin (Real.pi * v) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hk' : (k : ℝ) = v := mul_right_cancel₀ Real.pi_pos.ne' (hk.trans (mul_comm _ _))
    have a : -(n : ℝ) - 1 < (k : ℝ) := by rw [hk']; linarith only [hn1, p]
    have b : (k : ℝ) < -(n : ℝ) := by rw [hk']; linarith only [hn2, p]
    have a' : -(n : ℤ) - 1 < k := by exact_mod_cast a
    have b' : k < -(n : ℤ) := by exact_mod_cast b
    omega
  have rf := Real.Gamma_mul_Gamma_one_sub v
  have pr : Real.pi ≤ |Real.Gamma v| * Real.Gamma (1 - v) := by
    have e : |Real.Gamma v| * Real.Gamma (1 - v) = Real.pi / |Real.sin (Real.pi * v)| := by
      rw [← abs_of_pos gp, ← abs_mul, rf, abs_div, abs_of_pos Real.pi_pos]
    rw [e, le_div_iff₀ (abs_pos.2 hs)]
    exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _)
  have a0 : 0 < |Real.Gamma v| := by
    by_contra c
    have c0 : |Real.Gamma v| = 0 := le_antisymm (not_lt.1 c) (abs_nonneg _)
    rw [c0, zero_mul] at pr
    linarith only [pr, Real.pi_pos]
  have pi1 : (1 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have lo : 0 ≤ Real.log |Real.Gamma v| + Real.log (Real.Gamma (1 - v)) := by
    rw [← Real.log_mul a0.ne' gp.ne']
    exact Real.log_nonneg (pi1.trans pr)
  have hi : Real.log |Real.Gamma v| ≤ 200 := by
    have pi4 : Real.pi ≤ 4 := Real.pi_le_four
    have : |Real.Gamma v| ≤ 2 ^ 108 := by
      refine ub.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have e : (2 : ℝ) ^ 108 * (2 * (1 / 2 ^ 106) * Real.Gamma (1 - v)) =
          8 * Real.Gamma (1 - v) := by ring
      rw [e]
      linarith only [pi4, gh]
    have h3 := Real.log_le_log a0 this
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith only [h3, l2]
  rw [abs_le]
  constructor <;> linarith only [lo, hi, lg]

/-- `|log |Γ(x)|| ≤ 1000` where the accurate path runs. -/
theorem lg_range {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 106 ≤ |val x|) (h1 : -184 < val x)
    (h2 : val x ≤ 172) (hni : ∀ j : ℤ, val x ≠ j) : |lgam (val x)| ≤ 1000 := by
  unfold lgam
  rcases lt_or_ge (val x) 0 with hv | hv
  swap
  · rw [abs_of_nonneg hv] at h0; exact lg_pos h0 h2
  set n := ⌊-val x⌋₊ with hn
  have a1 : (n : ℝ) ≤ -val x := Nat.floor_le (by linarith only [hv])
  have a2 : -val x < n + 1 := Nat.lt_floor_add_one _
  have d : ∀ j : ℤ, 1 / 2 ^ 106 ≤ |val x - j| := by
    intro j
    rcases le_or_gt (1 / 2) |val x| with h | h
    · exact le_trans (by norm_num) (int_dist fx h hni j)
    · rcases eq_or_ne j 0 with rfl | hj
      · simpa using h0
      · have j1 : (1 : ℝ) ≤ |(j : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
        have := abs_sub_abs_le_abs_sub (j : ℝ) (val x)
        rw [abs_sub_comm] at this
        have c : (1 : ℝ) / 2 ^ 106 ≤ 1 / 2 := by norm_num
        linarith only [this, j1, h, c]
  refine lg_neg (n := n) ?_ ?_ h1
  · have := d (-(n : ℤ) - 1)
    push_cast at this
    rw [abs_of_nonneg (by linarith only [a2])] at this
    linarith only [this]
  · have := d (-(n : ℤ))
    push_cast at this
    rw [abs_of_nonpos (by linarith only [a1])] at this
    linarith only [this]

/-! ## The sign -/

/-- The sign of `Γ(x)` and `tgSgn`, for `x` no pole with `|x| ≤ 2^50`. -/
theorem sgn_spec {x : Binary64} (fx : Fin64 x) (hx : |val x| ≤ 2 ^ 50)
    (hr : 0 < val x ∨ ∀ j : ℤ, val x ≠ j) :
    Real.Gamma (val x) ≠ 0 ∧ tgSgn x = sgw (decide (Real.Gamma (val x) < 0)) := by
  rcases lt_or_ge (val x) 0 with hv | hv
  swap
  · have v0 : 0 < val x := by
      rcases hr with h | h
      · exact h
      · exact lt_of_le_of_ne hv fun e => h 0 (by rw [Int.cast_zero]; exact e.symm)
    have g := Real.Gamma_pos_of_pos v0
    refine ⟨g.ne', ?_⟩
    unfold tgSgn
    rw [ite_eq_right fun h => not_lt.2 hv ((lt_zero_iff fx).1 h),
      decide_eq_false (not_lt.2 g.le)]
    rfl
  have hni : ∀ j : ℤ, val x ≠ j := hr.resolve_left (not_lt.2 hv.le)
  have G0 : Real.Gamma (val x) ≠ 0 :=
    Real.Gamma_ne_zero fun m h => hni (-(m : ℤ)) (by rw [h]; push_cast; ring)
  refine ⟨G0, ?_⟩
  set n := ⌊-val x⌋₊ with hn
  have a1 : (n : ℝ) ≤ -val x := Nat.floor_le (by linarith only [hv])
  have a2 : -val x < n + 1 := Nat.lt_floor_add_one _
  have b1 : -(n : ℝ) - 1 < val x := by linarith only [a2]
  have b2 : val x < -(n : ℝ) := by
    refine lt_of_le_of_ne (by linarith only [a1]) fun h => hni (-(n : ℤ)) (by rw [h]; norm_num)
  have hneg := Mathri.Real.gamma_neg_iff b1 b2
  obtain ⟨M, hM, f1, v1, fr, vr⟩ := tg_rint fx (hx.trans (by norm_num))
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hM
  have t0 : val x - M ≠ 0 := sub_ne_zero.2 (hni M)
  have vt' : val (tgTt x) = val x - M := vt
  have a3 := abs_le.1 hM
  have a4 := abs_le.1 hx
  have hlo' : -2251799813685248 < M := by
    have : (-2251799813685248 : ℝ) < M := by linarith only [a3.2, a4.1]
    exact_mod_cast this
  have hhi' : M < 2251799813685248 := by
    have : (M : ℝ) < 2251799813685248 := by linarith only [a3.1, a4.2]
    exact_mod_cast this
  have hb := toNatBits_int _ f1 (M + 6755399441055744) (by rw [v1]; push_cast; ring)
    (by linarith only [hlo']) (by linarith only [hhi'])
  have hw : (word64 (x + f64w wMagic) &&& 1#64 = 1#64) ↔ M % 2 = 1 := by
    have hl := toNatBits_lt64 (x + f64w wMagic)
    have e : (word64 (x + f64w wMagic) &&& 1#64 = 1#64) ↔
        ExecFloat.Binary.toNatBits (x + f64w wMagic) % 2 = 1 := by
      rw [BitVec.toNat_eq, BitVec.toNat_and]
      norm_num [word64, Nat.mod_eq_of_lt hl, Nat.and_one_is_mod]
    rw [e]
    generalize ExecFloat.Binary.toNatBits (x + f64w wMagic) = B at hb
    omega
  -- `n` is `-M` or `-M - 1` by the side of `t`
  have side : (val x - M < 0 → (n : ℤ) = -M) ∧ (0 < val x - M → (n : ℤ) = -M - 1) := by
    constructor
    · intro h
      have c1 : (-(M : ℝ)) - 1 < n := by linarith only [a2, h]
      have c2 : (n : ℝ) < -(M : ℝ) + 1 := by linarith only [a1, a3.1]
      have d1 : -M - 1 < (n : ℤ) := by exact_mod_cast c1
      have d2 : (n : ℤ) < -M + 1 := by exact_mod_cast c2
      omega
    · intro h
      have c1 : (-(M : ℝ)) - 2 < n := by linarith only [a2, a3.2]
      have c2 : (n : ℝ) < -(M : ℝ) := by linarith only [a1, h]
      have d1 : -M - 2 < (n : ℤ) := by exact_mod_cast c1
      have d2 : (n : ℤ) < -M := by exact_mod_cast c2
      omega
  have tz : decide (tgTt x < f64w wZero64) = true ↔ val x - M < 0 := by
    obtain ⟨fz, vz⟩ : Fin64 (f64w wZero64) ∧ val (f64w wZero64) = (0 : ℚ) :=
      of_decodes (by decide +kernel)
    have ft' : Fin64 (tgTt x) := ft
    rw [Mathri.Pow.lt_dec ft' fz, vz, vt', Rat.cast_zero]
  unfold tgSgn
  rw [ite_eq_left ((lt_zero_iff fx).2 hv)]
  unfold tgSign
  have key : Real.Gamma (val x) < 0 ↔ (M % 2 = 1 ↔ ¬val x - M < 0) := by
    rw [hneg]
    rcases lt_or_gt_of_ne t0 with h | h
    · have := side.1 h
      simp only [h, not_true, iff_false]
      omega
    · have := side.2 h
      simp only [not_lt.2 h.le, not_false_eq_true, iff_true]
      omega
  by_cases hp : M % 2 = 1
  · rw [ite_eq_left (by rw [decide_eq_true_iff]; exact hw.2 hp)]
    by_cases ht : val x - M < 0
    · rw [ite_eq_left (tz.2 ht), decide_eq_false (by rw [key]; simp [hp, ht])]; rfl
    · rw [ite_eq_right fun h => ht (tz.1 h), decide_eq_true (by rw [key]; simp [hp, ht])]; rfl
  · rw [ite_eq_right (by rw [decide_eq_true_iff]; exact fun h => hp (hw.1 h))]
    by_cases ht : val x - M < 0
    · rw [ite_eq_left (tz.2 ht), decide_eq_true (by rw [key]; simp [hp, ht])]; rfl
    · rw [ite_eq_right fun h => ht (tz.1 h), decide_eq_false (by rw [key]; simp [hp, ht])]; rfl

private theorem wordVal_vals : wordVal 0 = 0 ∧ wordVal 0x3fe0000000000000 = 1 / 2 ∧
    wordVal 0x4330000000000000 = 2 ^ 52 := by
  unfold wordVal wordAbs; norm_num

/-- The accurate path's inputs satisfy the engine's `LgIn`. -/
private theorem acc_in {x : Binary64} (fx : Fin64 x) {M : ℤ} (ft : Fin64 (tgTt x))
    (vt : val (tgTt x) = val x - M) (hM : |val x - M| ≤ 1 / 2) (t0 : val x - M ≠ 0)
    (x0 : val x ≠ 0) (hx184 : |val x| ≤ 184) {r : ℕ}
    (hρ : 0x4040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      |((wM (ExecFloat.Binary.toNatBits x % 2 ^ 63) : ℤ) *
          lgRho (ExecFloat.Binary.toNatBits x % 2 ^ 63) r) - 2 ^ 244| ≤ 2 ^ 194 ∧ r < 2 ^ 63) :
    LgIn (ExecFloat.Binary.toNatBits x) r (ExecFloat.Binary.toNatBits (tgTt x))
      (Mathri.Log2.l64AccW (ExecFloat.Binary.abs x))
      (Mathri.Log2.l64AccW (ExecFloat.Binary.abs (tgTt x))) := by
  have a0 : 0 < ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    Nat.pos_of_ne_zero fun c => x0 ((val_word_sign x fx).2.2.2 c)
  have afin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    have := sp64_fin_lt fx
    exact this.trans_le (by norm_num)
  have lx : Mathri.Log2.l64AccW (ExecFloat.Binary.abs x) =
      Mathri.Log2.l64AccW (ExecFloat.Binary.ofNatBits
        (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) := by rw [← abs_eq_word]
  refine ⟨toNatBits_lt64 x, a0, afin, lx, fun _ _ _ => ?_, fun h => ⟨(hρ h).2, (hρ h).1⟩⟩
  have eat : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs (tgTt x)) =
      ExecFloat.Binary.toNatBits (tgTt x) % 2 ^ 63 := toNatBits_abs64 _
  have vat : wordVal (ExecFloat.Binary.toNatBits (tgTt x) % 2 ^ 63) = |val x - M| := by
    rw [← eat, ← val_eq_wordVal (abs_fin ft) (by rw [eat]; exact Nat.mod_lt _ (by norm_num)),
      val_abs ft, vt]
  refine ⟨toNatBits_lt64 _, Nat.pos_of_ne_zero fun e => ?_, le_of_not_gt fun c => ?_,
    lt_of_not_ge fun c => ?_, by rw [← abs_eq_word]⟩
  · rw [e, wordVal_vals.1] at vat
    exact t0 (abs_eq_zero.1 vat.symm)
  · have m := wordVal_lt c
    rw [wordVal_vals.2.1, vat] at m
    linarith only [m, hM]
  · have m := wordVal_le c
    have e : wval (ExecFloat.Binary.toNatBits x % 2 ^ 63) =
        wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 63) := wval_eq_wordVal afin
    rw [wordVal_vals.2.2, ← e, wval_mod x fx] at m
    have : (184 : ℝ) < 2 ^ 52 := by norm_num
    linarith only [m, hx184, this]

/-! ## The cell -/

/-- **The cell of the accurate path** holds `|Γ(x)|`, on the axiom `Mathri.TMD.tgamma_tmd`. -/
theorem acc_data {x : Binary64} (fx : Fin64 x) (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|)
    (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop) (hni : ∀ j : ℤ, val x ≠ j) :
    LgIn (ExecFloat.Binary.toNatBits x)
        (ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x))
        (ExecFloat.Binary.toNatBits (tgTt x))
        (Mathri.Log2.l64AccW (ExecFloat.Binary.abs x))
        (Mathri.Log2.l64AccW (ExecFloat.Binary.abs (tgTt x))) ∧
      |(lgV Mathri.Pow.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x)
          (ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x))
          (ExecFloat.Binary.toNatBits (tgTt x))).1| < 2 ^ 202 ∧
      CellOK64 |Real.Gamma (val x)| (tgAccN x) := by
  have htop : TMD.tgammaTop ≤ 172 := by unfold TMD.tgammaTop; norm_num
  have hx184 : |val x| ≤ 184 := by
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, htop]
  have h106' : 1 / 2 ^ 106 ≤ |val x| := by
    rwa [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h106
  have x0 : val x ≠ 0 := fun h => hni 0 (by rw [h, Int.cast_zero])
  set w := ExecFloat.Binary.toNatBits x with hw
  set a := w % 2 ^ 63 with ha
  set r := ExecFloat.Binary.toNatBits (tgOne / ExecFloat.Binary.abs x) with hr
  set wt := ExecFloat.Binary.toNatBits (tgTt x) with hwt
  have eabs : (ExecFloat.Binary.ofNatBits a : Binary64) = ExecFloat.Binary.abs x :=
    (abs_eq_word x).symm
  have aa : wval a = |val x| := wval_mod x fx
  have afin : a < 2047 * 2 ^ 52 := sp64_fin_lt fx
  have h184w : a < 0x4340000000000000 := by
    by_contra c
    have c' := not_lt.1 c
    have m := wordVal_le c'
    have e : wval a = wordVal a := wval_eq_wordVal (by omega)
    have v53 : wordVal 0x4340000000000000 = 2 ^ 53 := by
      unfold wordVal wordAbs; norm_num
    rw [v53, ← e, aa] at m
    have : (184 : ℝ) < 2 ^ 53 := by norm_num
    linarith only [m, hx184, this]
  have h53 : |val x| < 2 ^ 53 := lt_of_le_of_lt hx184 (by norm_num)
  have hln := fun u h0 hu => (lgData.ln u h0 hu).2
  have hwx : wsval w = val x := wsval_bits fx
  have hρ : 0x4040000000000000 ≤ a →
      |((wM a : ℤ) * lgRho a r) - 2 ^ 244| ≤ 2 ^ 194 ∧ r < 2 ^ 63 := by
    intro h32
    have := lgSeed_spec tgOne_spec.1 tgOne_spec.2 h32 (show a < 0x7ff0000000000000 by omega)
    rw [eabs, ← hr] at this
    exact ⟨this.2, this.1⟩
  have big : 32 ≤ |val x| → 0x4040000000000000 ≤ a := by
    intro h
    by_contra c
    have m := wordVal_lt (not_le.1 c)
    have v32 : wordVal 0x4040000000000000 = 32 := by
      unfold wordVal wordAbs; norm_num
    rw [v32, ← wval_eq_wordVal (show a < 0x7ff0000000000000 by omega), aa] at m
    linarith only [h, m]
  have hρR : 32 ≤ |val x| → |((wME w).2.1 : ℝ) * (lgRho a r : ℕ) - 2 ^ 244| ≤ 2 ^ 194 := by
    intro h
    have e : (wME w).2.1 = wM a := by
      rw [← wME_abs w, wME_eq, Nat.mod_eq_of_lt (show a < 2 ^ 63 by omega)]
    have := (hρ (big h)).1
    rw [e]
    exact_mod_cast this
  -- `t = x - round x`, or `-t` at a tie
  obtain ⟨M, ft, vt, hM, t0⟩ := rt_spec fx (hx184.trans (by norm_num)) hni
  obtain ⟨wt', ewt, ht⟩ : ∃ wt' : ℕ,
      lgL (lgLn Mathri.Pow.F64.CR.AccData.D) w wt a (lgRho a r) (lgRho a r) =
        lgL (lgLn Mathri.Pow.F64.CR.AccData.D) w wt' a (lgRho a r) (lgRho a r) ∧
      (val x ≤ -1 / 2 → (wFix wt' : ℝ) = 2 ^ 192 * (val x - round (val x)) ∧
        wt' % 2 ^ 63 < 0x7ff0000000000000 ∧
        wval (wt' % 2 ^ 63) = |val x - round (val x)|) := by
    have small : ∀ (y : Binary64), Fin64 y → val y = val x - round (val x) → val x ≤ -1 / 2 →
        (wFix (ExecFloat.Binary.toNatBits y) : ℝ) = 2 ^ 192 * (val x - round (val x)) ∧
        ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x7ff0000000000000 ∧
        wval (ExecFloat.Binary.toNatBits y % 2 ^ 63) = |val x - round (val x)| := by
      intro y fy vy hv
      have h12 : 1 / 2 ≤ |val x| := by
        rw [abs_of_neg (by linarith only [hv])]; linarith only [hv]
      have d := int_dist fx h12 hni (round (val x))
      have big' : (1 : ℝ) / 2 ^ 139 ≤ |wsval (ExecFloat.Binary.toNatBits y)| := by
        rw [wsval_bits fy, vy]
        exact le_trans (by norm_num) d
      refine ⟨?_, ?_, ?_⟩
      · rw [(wFix_spec _).2 big', wsval_bits fy, vy]
      · have := sp64_fin_lt fy; omega
      · rw [wval_mod y fy, vy]
    by_cases htie : val x - M = 1 / 2
    · have ew : wt = 0x3fe0000000000000 := by
        have : tgTt x = ExecFloat.Binary.ofNatBits 0x3fe0000000000000 := by
          have half : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
              val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = (1 / 2 : ℚ) :=
            of_decodes (by decide +kernel)
          have s1 : ExecFloat.Binary.toNatBits (tgTt x) < 2 ^ 63 := by
            by_contra c
            have := (val_word_sign _ ft).2.1 (not_lt.1 c)
            rw [vt, htie] at this
            norm_num at this
          have b := bits_lt64 0x3fe0000000000000 (by norm_num)
          have e : val (tgTt x) =
              val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) := by
            rw [vt, htie, half.2]; norm_num
          rw [val_eq_wordVal ft s1,
            val_eq_wordVal half.1 (by rw [b]; norm_num), b] at e
          have : ExecFloat.Binary.toNatBits (tgTt x) = 0x3fe0000000000000 := by
            rcases lt_trichotomy (ExecFloat.Binary.toNatBits (tgTt x)) 0x3fe0000000000000 with
              c | c | c
            · exact absurd e (wordVal_lt c).ne
            · exact c
            · exact absurd e (wordVal_lt c).ne'
          rw [← ExecFloat.Binary.ofNatBits_toNatBits (tgTt x), this]
        rw [hwt, this, bits_lt64 _ (by norm_num)]
      have er : round (val x) = M + 1 := by
        rw [round_eq, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith only [htie]
      refine ⟨0xbfe0000000000000, by rw [ew]; exact lgL_half _ _ _ _ _, fun hv => ?_⟩
      have mh : Fin64 (ExecFloat.Binary.ofNatBits 0xbfe0000000000000 : Binary64) ∧
          val (ExecFloat.Binary.ofNatBits 0xbfe0000000000000 : Binary64) = (-1 / 2 : ℚ) :=
        of_decodes (by decide +kernel)
      have := small _ mh.1 (by
        rw [mh.2, er]; push_cast; linarith only [htie]) hv
      rwa [bits_lt64 _ (by norm_num)] at this
    · have er : round (val x) = M := by
        have h := abs_le.1 hM
        rw [round_eq, Int.floor_eq_iff]
        have : val x - M < 1 / 2 := lt_of_le_of_ne h.2 htie
        constructor <;> linarith only [h.1, this]
      exact ⟨wt, rfl, fun hv => small (tgTt x) ft (by rw [vt, er]) hv⟩
  have hreg : ∀ n : ℕ, val x ≠ -(n : ℝ) := fun n h => hni (-(n : ℤ)) (by rw [h]; push_cast; ring)
  have L := lgL_abs_spec (ln := lgLn Mathri.Pow.F64.CR.AccData.D) hln
    (wx := w) (wt := wt') (wy := a) (ρx := lgRho a r) (ρy := lgRho a r)
    (val x) hwx.symm (show a < 0x7ff0000000000000 by omega) hreg h53 ht
    (fun h => ⟨by omega, by
      have v0 : val x < 0 := by linarith only [h]
      have := wsval_bits (abs_fin fx)
      rw [toNatBits_abs64, ← hw, ← ha, val_abs fx, abs_of_neg v0] at this
      exact this⟩)
    (fun h => hρR (by rw [abs_of_nonneg (by linarith only [h])]; exact h))
    (fun h => by
      have e : (wME a).2.1 = (wME w).2.1 := by rw [ha, wME_abs]
      rw [e]
      exact hρR (by rw [abs_of_neg (by linarith only [h])]; linarith only [h]))
  rw [← ewt] at L
  set V := (lgV Mathri.Pow.F64.CR.AccData.D w r wt).1 with hV
  have hV' : |(V : ℝ) / 2 ^ 192 - lgam (val x)| ≤ 1 / 2 ^ 130 := L.2
  have range := lg_range fx h106' hlo (hhi.le.trans htop) hni
  have small : |(V : ℝ)| < 2 ^ 202 := by
    have c : (1 : ℝ) / 2 ^ 130 ≤ 1 := by norm_num
    have t := abs_sub_abs_le_abs_sub ((V : ℝ) / 2 ^ 192) (lgam (val x))
    have h2 : |(V : ℝ) / 2 ^ 192| ≤ 1001 := by linarith only [t, hV', c, range]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192),
      div_le_iff₀ (by positivity)] at h2
    exact lt_of_le_of_lt h2 (by norm_num)
  have G0 := (sgn_spec fx (hx184.trans (by norm_num)) (.inr hni)).1
  have G : 0 < |Real.Gamma (val x)| := abs_pos.2 G0
  have tmd := TMD.tgamma_tmd x fx h106 hlo hhi hni
  have hin := acc_in fx ft vt hM t0 x0 hx184 hρ
  have ok := Mathri.Pow.F64.CR.AccData.ok
  have ne := tgCellA_ne_und ok G hV' small tmd
  have smallZ : |V| < 2 ^ 202 := by exact_mod_cast small
  refine ⟨?_, smallZ, tgCellA_spec ok G hV' small tmd ne⟩
  exact hin

/-- **The accurate path's cell** holds `|Γ x|`. -/
theorem acc_cellOK {x : Binary64} (fx : Fin64 x) (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|)
    (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop) (hni : ∀ j : ℤ, val x ≠ j) :
    CellOK64 |Real.Gamma (val x)| (tgAccN x) :=
  (acc_data fx h106 hlo hhi hni).2.2

end Mathri.Tgamma
