/-
The main paths of the binary64 `I₀`, `I₁`, `I₂` and of `e^(-a)·I₀`, `e^(-a)·I₁`, `a = |x|`, for any table `T` that holds the checked
rows (`TabOK`): `near_spec` and `far_spec` below 716. `Mathri.Special.BesselIn.F64.Scaled` has the scaled functions and
the arguments next to 0.
-/
module

public import Mathri.Special.BesselIn.F64.Fn
public import Mathri.Special.BesselIn.F64.Real
import Mathri.Special.Expint.F64.Main
import Mathri.Special.F64.NearU
import Mathri.Special.F64.LogCell
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (wLh wLl wCp wOne lh ll sub_lh)

set_option exponentiation.threshold 2000

/-- The scale of the rows for `a < 31`. -/
def sg : ℕ → ℕ
  | 0 => 4
  | 1 => 9
  | _ => 14

/-- What the table of `n` holds. -/
structure TabOK (T : List (BitVec 64)) (n : ℕ) : Prop where
  rows : RowsOK T 32784 47 3 115 fun x => 2 ^ sg n * lapI n 0 x
  far : FarOK T 115 (gI 46 n) (qI n) (1 / 2 ^ 122) (1 / 2 ^ 43)

theorem k64 (z : ℤ) {w : ℕ} {q : ℚ} (h : decodes w q = true) (hq : (q : ℝ) = 2 ^ z) : Fin64 (d64 w) ∧ val (d64 w) = 2 ^ z := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [show val (d64 w) = _ from v, hq]⟩

theorem kS {n : ℕ} (hn : n ≤ 2) : Fin64 (d64 (wS n)) ∧ val (d64 (wS n)) = 2 ^ (-(sg n : ℤ)) := by
  interval_cases n
  · exact k64 _ (q := 1 / 2 ^ 4) (by decide +kernel) (by simp only [sg]; push_cast; norm_num)
  · exact k64 _ (q := 1 / 2 ^ 9) (by decide +kernel) (by simp only [sg]; push_cast; norm_num)
  · exact k64 _ (q := 1 / 2 ^ 14) (by decide +kernel) (by simp only [sg]; push_cast; norm_num)

private theorem kCp : Fin64 (d64 wCp) ∧ val (d64 wCp) = 2 ^ (15 : ℤ) := k64 _ (q := 2 ^ 15) (by decide +kernel) (by push_cast; norm_num)
theorem km9 : Fin64 (d64 wm9) ∧ val (d64 wm9) = 2 ^ (-9 : ℤ) := k64 _ (q := 1 / 2 ^ 9) (by decide +kernel) (by push_cast; norm_num)
theorem kF : Fin64 (d64 wF) ∧ val (d64 wF) = 2 ^ (-16 : ℤ) := k64 _ (q := 1 / 2 ^ 16) (by decide +kernel) (by push_cast; norm_num)
theorem kFb : Fin64 (d64 wFb) ∧ val (d64 wFb) = 2 ^ (-266 : ℤ) :=
  k64 _ (q := 1 / 2 ^ 266) (by decide +kernel) (by push_cast; norm_num)
theorem km500 : Fin64 (d64 wm500) ∧ val (d64 wm500) = 2 ^ (-500 : ℤ) :=
  k64 _ (q := 1 / 2 ^ 500) (by decide +kernel) (by push_cast; norm_num)
theorem kH : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 2 ^ (-1 : ℤ) := k64 _ (q := 1 / 2) (by decide +kernel) (by push_cast; norm_num)
theorem k8 : Fin64 (d64 w8th) ∧ val (d64 w8th) = 2 ^ (-3 : ℤ) := k64 _ (q := 1 / 8) (by decide +kernel) (by push_cast; norm_num)
theorem k3 : Fin64 (d64 w3) ∧ val (d64 w3) = ((3 : ℕ) : ℝ) := by
  obtain ⟨f, v⟩ := of_decodes (w := w3) (q := 3) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 w3) = _ from v]; push_cast; rfl⟩
theorem kO : Fin64 (d64 wOne) ∧ val (d64 wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wOne) = _ from v]; push_cast; rfl⟩
theorem k0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := sp64_zero64

theorem baseI : baseOK 32784 47 115 = true := by decide +kernel
theorem base_lo : (dq (32784 * 2 ^ 47) : ℝ) ≤ ((3 : ℕ) : ℝ) := by
  have h : dq (32784 * 2 ^ 47) ≤ 3 := by decide +kernel
  exact_mod_cast h
theorem base_hi : (35 : ℝ) ≤ dq ((32784 + 115) * 2 ^ 47) := by
  have h : 35 ≤ dq ((32784 + 115) * 2 ^ 47) := by decide +kernel
  exact_mod_cast h

/-! ## Below 31 -/

variable {T : List (BitVec 64)} {n : ℕ}

/-- The row. -/
theorem row_spec (b : Bool) (hT : TabOK T n) {a : Binary64} (fa : Fin64 a) (a0 : 0 ≤ val a) (a1 : val a ≤ 31) :
    let P := dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a
    Pr P.1 P.2 (2 ^ sg n * lapI n 0 (val a)) (164 / 2 ^ 62) (1 / 2 ^ 9) ∧ 1 / 2 ^ 10 ≤ 2 ^ sg n * lapI n 0 (val a) ∧
      2 ^ sg n * lapI n 0 (val a) ≤ 2 ^ 16 := by
  obtain ⟨f3, v3⟩ := k3
  have h := rowsY b baseI hT.rows (lapI_lip (sg n) n) (fun x _ => mul_pos (by positivity) (lapI_pos n x)) fa a0 f3 v3 (by norm_num)
    (by norm_num) base_lo (by
      have p : 0 ≤ ((3 : ℕ) : ℝ) + val a := by push_cast; linarith only [a0]
      obtain ⟨-, v⟩ := add_ok f3 fa (by
        rw [v3, abs_of_nonneg p]; push_cast; exact le_trans (by linarith only [a1]) (by norm_num : (34 : ℝ) ≤ 2 ^ 64))
      have e := rn_err (val (d64 w3) + val a)
      rw [← v, v3, abs_of_nonneg p] at e
      have := (abs_le.1 e).2
      push_cast at this
      refine lt_of_lt_of_le ?_ base_hi
      norm_num at this ⊢; linarith only [this, a1]) (a1.trans (by norm_num))
  exact h

/-- The pair of `2^σ·e^(-a)·I_n(a)`. -/
private theorem nearP_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {a : Binary64} (fa : Fin64 a) (a0 : n = 0 ∧ 0 ≤ val a ∨ 1 / 2 ^ 31 ≤ val a)
    (a1 : val a ≤ 31) :
    Pr (nearP b T n a).1 (nearP b T n a).2 (val a ^ n * (2 ^ sg n * lapI n 0 (val a))) (175 / 2 ^ 62) (1 / 2 ^ 9 + 1 / 2 ^ 48) ∧
      1 / 2 ^ 90 ≤ val a ^ n * (2 ^ sg n * lapI n 0 (val a)) ∧ val a ^ n * (2 ^ sg n * lapI n 0 (val a)) ≤ 2 ^ 30 := by
  have a0' : 0 ≤ val a := by rcases a0 with h | h; exacts [h.2, le_trans (by positivity) h]
  obtain ⟨hP, p0, p1⟩ := row_spec b hT fa a0' a1
  generalize 2 ^ sg n * lapI n 0 (val a) = F at *
  have F0 : 0 < F := lt_of_lt_of_le (by positivity) p0
  unfold nearP
  dsimp only
  by_cases n0 : n = 0
  · simp only [n0, ite_true, pow_zero, one_mul]
    refine ⟨⟨hP.fp, hP.fq, hP.err.trans ?_, hP.lo.trans ?_⟩, le_trans (by norm_num) p0, p1.trans (by norm_num)⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) F0.le
    · exact mul_le_mul_of_nonneg_right (by norm_num) F0.le
  have a2 : 1 / 2 ^ 31 ≤ val a := by rcases a0 with h | h; exacts [absurd h.1 n0, h]
  have p0' : 1 / 2 ^ 20 ≤ F := le_trans (by norm_num) p0
  have p1' : F ≤ 2 ^ 20 := p1.trans (by norm_num)
  by_cases n1 : n = 1
  · simp only [n1, one_ne_zero, ite_true, ite_false, pow_one]
    have h := hP.mulX b fa (le_trans (by norm_num) a2) (a1.trans (by norm_num)) p0' p1' (by norm_num) (by norm_num)
    refine ⟨⟨h.fp, h.fq, h.err.trans (le_of_eq (by norm_num)), h.lo⟩, ?_, ?_⟩
    · exact le_trans (by norm_num) (mul_le_mul a2 p0 (by positivity) a0')
    · exact (mul_le_mul a1 p1 F0.le (by norm_num)).trans (by norm_num)
  · obtain rfl : n = 2 := by omega
    simp only [two_ne_zero, OfNat.ofNat_ne_one, ite_false]
    have l2 : (1 / 2 ^ 31) * (1 / 2 ^ 31) ≤ val a * val a := mul_le_mul a2 a2 (by positivity) a0'
    have u2 : val a * val a ≤ 31 * 31 := mul_le_mul a1 a1 a0' (by norm_num)
    have aa : |val a| = val a := abs_of_nonneg a0'
    have ab : |val a * val a| = val a * val a := abs_of_nonneg (mul_nonneg a0' a0')
    obtain ⟨g1, g2, g3, g4⟩ := mulE_spec b fa fa (by rw [aa]; exact le_trans (by norm_num) a2) (by rw [aa]; exact a1.trans (by norm_num))
      (by rw [aa]; exact le_trans (by norm_num) a2) (by rw [aa]; exact a1.trans (by norm_num)) (by rw [ab]; exact u2.trans (by norm_num))
    rw [ab] at g3 g4
    rw [sq]
    generalize val a * val a = Y at *
    have h := hP.mulXW b g1 g2 (Y := Y) (by
        rw [show val (a * a) + val (mulE b a a (a * a)) - Y = val (mulE b a a (a * a)) - (Y - val (a * a)) by ring]
        refine g4.trans ?_
        norm_num at l2 ⊢; linarith only [l2]) (by
        have := abs_le_of_sub g4
        rw [abs_sub_comm] at g3
        norm_num at this g3 l2 ⊢; linarith only [this, g3, l2]) (le_trans (by norm_num) l2) (u2.trans (by norm_num)) p0' p1' (by norm_num)
      (by norm_num)
    refine ⟨⟨h.fp, h.fq, h.err.trans (le_of_eq (by norm_num)), h.lo⟩, ?_, ?_⟩
    · exact le_trans (by norm_num) (mul_le_mul l2 p0 (by positivity) (le_trans (by positivity) l2))
    · exact (mul_le_mul u2 p1 F0.le (by norm_num)).trans (by norm_num)

private theorem log2_bd : 6931 / 10000 < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := ⟨Mathri.Real.log2_gt, Mathri.Real.log2_lt⟩

/-- **`I_n(a)` for `a ≤ 31`.** -/
theorem near_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hn : n ≤ 2) (hT : TabOK T n) {a : Binary64} (fa : Fin64 a)
    (a0 : n = 0 ∧ 0 ≤ val a ∨ 1 / 2 ^ 31 ≤ val a) (a1 : val a ≤ 31) :
    Close64 (expTimesL b K (d64 (wS n)) (nearP b T n a).1 (nearP b T n a).2 a (d64 0)) (iR n (val a)) 0 := by
  have a0' : 0 ≤ val a := by rcases a0 with h | h; exacts [h.2, le_trans (by positivity) h]
  obtain ⟨h, h0, h1⟩ := nearP_spec b hn hT fa a0 a1
  obtain ⟨l1, l2⟩ := log2_bd
  have s14 : (sg n : ℝ) ≤ 14 := by unfold sg; split <;> norm_num
  have s0 : (0 : ℝ) ≤ sg n := Nat.cast_nonneg _
  have m1 := mul_le_mul_of_nonneg_right s14 (by linarith only [l1] : 0 ≤ Real.log 2)
  have m0 := mul_nonneg s0 (by linarith only [l1] : 0 ≤ Real.log 2)
  have P0 := le_trans (by positivity) h0
  have r := expTimesL_spec b hK (kS hn).1 (kS hn).2 (by unfold sg; split <;> norm_num) h.fp h.fq fa k0.1 (by linarith only [a0', l1])
    (by linarith only [a1, l1]) (by push_cast; linarith only [a0', m1, l1]) (by push_cast; linarith only [a1, m0, l1]) h0 h1
    (h.err.trans (mul_le_mul_of_nonneg_right (by norm_num) P0))
    (h.lo.trans (by norm_num at P0 ⊢; linarith only [P0])) (by rw [k0.2, abs_zero]; positivity)
    (y := val a) (by rw [k0.2, sub_self, sub_zero, abs_zero]; positivity)
  have e : val a ^ n * (2 ^ sg n * lapI n 0 (val a)) * Real.exp (val a) * 2 ^ (-(sg n : ℤ)) = iR n (val a) := by
    rw [iR_eq_lap, zpow_neg, zpow_natCast]; field_simp
  rwa [e] at r

/-! ## From 31 on -/

/-- The pair at `A = a·4^(-k)`, `u ≈ 1/a`. -/
theorem farP_spec (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) {A u : Binary64} (fA : Fin64 A) (h0 : 1 ≤ val A) (h1 : val A ≤ 2 ^ 540)
    (fu : Fin64 u) (u0 : val u = 0 ∨ 1 / 2 ^ 59 ≤ val u) (u1 : val u ≤ 1 / 30) {a : ℝ} (ha : 31 ≤ a) (hu : |val u - 1 / a| ≤ 1 / 2 ^ 57) :
    Pr (farV b T 115 A (d64 wOne / A) u).1 (farV b T 115 A (d64 wOne / A) u).2 (2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) / √(val A))
        (140 / 2 ^ 62) (1 / 2 ^ 9 + 1 / 2 ^ 44) ∧
      1 / 2 ^ 80 ≤ 2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) ∧ 2 ^ 16 * (√a * (a ^ n * lapI n 0 a)) ≤ 2 ^ 20 := by
  have A0 : 0 < val A := by linarith only [h0]
  have a0 : 0 < a := by linarith only [ha]
  have i1 : 1 / val A ≤ 1 := by rw [div_le_one A0]; exact h0
  obtain ⟨fr, vr⟩ := div_ok kO.1 fA A0.ne' (by rw [kO.2, abs_of_pos (by positivity)]; exact i1.trans (by norm_num))
  rw [kO.2] at vr
  exact farV_spec b hT.far (κI_ok n) (κI_pos n) fA h0 h1 fr vr fu u0 u1 (by positivity)
    ((one_div_le_one_div_of_le (by norm_num) ha).trans (by norm_num)) hu (serI ha hn)
    (mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 a0) (mul_pos (pow_pos a0 n) (lapI_pos n a))))

/-- `1/a`, rounded. -/
theorem inv_near {a : Binary64} (fa : Fin64 a) (h0 : 31 ≤ val a) (h1 : val a ≤ 2 ^ 58) :
    Fin64 (d64 wOne / a) ∧ 1 / 2 ^ 59 ≤ val (d64 wOne / a) ∧ val (d64 wOne / a) ≤ 1 / 30 ∧ |val (d64 wOne / a) - 1 / val a| ≤ 1 / 2 ^ 57 := by
  have a0 : 0 < val a := by linarith only [h0]
  have i1 : 1 / val a ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) h0
  have i0 : 1 / 2 ^ 58 ≤ 1 / val a := one_div_le_one_div_of_le a0 h1
  obtain ⟨fr, vr⟩ := div_ok kO.1 fa a0.ne' (by rw [kO.2, abs_of_pos (by positivity)]; exact i1.trans (by norm_num))
  have e := rn_err (1 / val a)
  rw [kO.2] at vr
  rw [← vr, abs_of_pos (by positivity : 0 < 1 / val a)] at e
  generalize 1 / val a = i at *
  obtain ⟨e1, e2⟩ := abs_le.1 e
  refine ⟨fr, ?_, ?_, e.trans ?_⟩ <;> norm_num at * <;> linarith only [e1, e2, i0, i1]

/-- **`I_n(a)` for `31 ≤ a ≤ 716`.** -/
theorem far_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hn : n ≤ 2) (hT : TabOK T n) {a : Binary64} (fa : Fin64 a) (h0 : 31 ≤ val a)
    (h1 : val a ≤ 716) :
    let r := d64 wOne / a
    Close64 (expTimesL b K (d64 wCp) (farV b T 115 a r r).1 (farV b T 115 a r r).2 (a - d64 wLh) (d64 wLl)) (iR n (val a)) 0 := by
  intro r
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨fr, r0, r1, r2⟩ := inv_near fa h0 (h1.trans (by norm_num))
  obtain ⟨h, w0, w1⟩ := farP_spec b hn hT fa (by linarith only [h0]) (h1.trans (by norm_num)) fr (.inr r0) r1 h0 r2
  have s0 : 0 < √(val a) := Real.sqrt_pos.2 a0
  have e : 2 ^ 16 * (√(val a) * (val a ^ n * lapI n 0 (val a))) / √(val a) = 2 ^ 16 * (val a ^ n * lapI n 0 (val a)) := by field_simp
  have s1 : √(val a) ≤ 2 ^ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, h1.trans (by norm_num)⟩
  have s2 : 1 ≤ √(val a) := Real.one_le_sqrt.2 (by linarith only [h0])
  have P1 : 2 ^ 16 * (√(val a) * (val a ^ n * lapI n 0 (val a))) / √(val a) ≤ 2 ^ 30 :=
    (div_le_self (le_trans (by positivity) w0) s2).trans (w1.trans (by norm_num))
  have P0 : 1 / 2 ^ 90 ≤ 2 ^ 16 * (√(val a) * (val a ^ n * lapI n 0 (val a))) / √(val a) := by
    rw [le_div_iff₀ s0]
    exact (mul_le_mul_of_nonneg_left s1 (by positivity)).trans (le_trans (by norm_num) w0)
  rw [e] at h P0 P1
  have P := le_trans (by positivity) P0
  obtain ⟨l1, l2⟩ := log2_bd
  obtain ⟨fy, vy⟩ := sub_lh fa (by linarith only [h0]) (h1.trans (by norm_num))
  obtain ⟨fd, d1, d2⟩ := ll
  have vL : 214 / 10 ≤ val (d64 wLh) ∧ val (d64 wLh) ≤ 215 / 10 := by rw [lh.2]; norm_num
  have g := expTimesL_spec b hK kCp.1 kCp.2 (by norm_num) h.fp h.fq fy fd (by rw [vy]; linarith only [h0, l1, vL.2])
    (by rw [vy]; linarith only [h1, l1, vL.1]) (by rw [vy]; push_cast; linarith only [h0, l1, vL.2])
    (by rw [vy]; push_cast; linarith only [h1, l1, vL.1]) P0 P1 (h.err.trans (mul_le_mul_of_nonneg_right (by norm_num) P))
    (h.lo.trans (by norm_num at P ⊢; linarith only [P])) d1 (y := val a - 31 * Real.log 2)
    (by rw [vy, show val a - 31 * Real.log 2 - (val a - val (d64 wLh)) = val (d64 wLh) - 31 * Real.log 2 by ring]; exact d2)
  have e2 : 2 ^ 16 * (val a ^ n * lapI n 0 (val a)) * Real.exp (val a - 31 * Real.log 2) * 2 ^ (15 : ℤ) = iR n (val a) := by
    have h2 : Real.exp (31 * Real.log 2) = 2 ^ 31 := by
      rw [show 31 * Real.log 2 = Real.log (2 ^ 31) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    rw [iR_eq_lap, Real.exp_sub, h2]; norm_num; ring
  rwa [e2] at g

end Mathri.Special.BesselIn.F64
