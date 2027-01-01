/-
The models of the binary64 `k0`, `k1`, `k2` (`kM`) and `k0e`, `k1e` (`keM`) on every binary64: the ranges by the words, and the
values at NaN, `±∞`, `±0` and below 0.
-/
module

public import Mathri.Special.BesselK.F64.Low
public import Mathri.Special.BesselK.F64.Spec
import Mathri.Special.BesselIn.F64.Range
import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Log2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wOne)
open Mathri.Special.BesselIn.F64 (w58 w500 absU cmpW fin_lt big nanW)

set_option exponentiation.threshold 2000

variable {T : List (BitVec 64)} {n : ℕ} {x : Binary64}

/-! ## Words -/

theorem in_range {A B u : BitVec 64} (h : A.toNat ≤ B.toNat) : (u - A).toNat < (B - A).toNat ↔ A.toNat ≤ u.toNat ∧ u.toNat < B.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := A.isLt; have := B.isLt; have := u.isLt
  omega

/-- The word of a positive number is that of its magnitude. -/
theorem posU (fx : Fin64 x) (h : 0 < val x) : bw x &&& 0x7fffffffffffffff#64 = bw x := by
  apply BitVec.eq_of_toNat_eq
  rw [absU, show (bw x).toNat = ExecFloat.Binary.toNatBits x from sp64_bits x]
  refine Nat.mod_eq_of_lt (not_le.1 fun h' => ?_)
  have := (val_word_sign x fx).2.1 h'
  linarith only [this, h]

private theorem val_zero_of_word (fx : Fin64 x) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) : val x = 0 := by
  have a := val_abs fx
  rw [abs_eq_word, h] at a
  have z : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := Mathri.Special.BesselIn.F64.k0.2
  rw [z] at a
  exact abs_eq_zero.1 a.symm

/-- `x > 0` against the value of a word. -/
theorem cmpP (fx : Fin64 x) (h : 0 < val x) {c : BitVec 64} (hc : 2 ^ 52 ≤ c.toNat) {q : ℝ} (e : wordAbs c.toNat = q) :
    ((bw x).toNat < c.toNat → val x ≤ q) ∧ (¬ (bw x).toNat < c.toNat → q ≤ val x) := by
  have := cmpW fx hc e
  rwa [posU fx h, abs_of_pos h] at this

/-- The same, strictly. -/
theorem ltP (fx : Fin64 x) (h : 0 < val x) {c : BitVec 64} (hc : 2 ^ 52 ≤ c.toNat) {q : ℝ} (e : wordAbs c.toNat = q)
    (hl : (bw x).toNat < c.toNat) : val x < q := by
  rw [← posU fx h, absU] at hl
  have := (word_cmp fx hc).1 hl
  rwa [abs_of_pos h, e] at this

theorem e32 : wordAbs w32.toNat = 32 := by unfold wordAbs w32; norm_num
theorem eMx : wordAbs wMx.toNat = 745 := by unfold wordAbs wMx; norm_num
theorem e60 : wordAbs w60.toNat = 1 / 2 ^ 60 := by unfold wordAbs w60; norm_num
private theorem e29 : wordAbs w29.toNat = 1 / 2 ^ 29 := by unfold wordAbs w29; norm_num
theorem e58 : wordAbs w58.toNat = 2 ^ 58 := by unfold wordAbs w58; norm_num
theorem e500 : wordAbs w500.toNat = 2 ^ 500 := by
  unfold wordAbs w500
  rw [show (2 : ℝ) ^ 500 = 2 ^ (500 : ℤ) by norm_cast]; norm_num
private theorem e512 : wordAbs w512.toNat = 2 ^ (-512 : ℤ) := by unfold wordAbs w512; norm_num
private theorem eLo : wordAbs (0x0010000000000000#64 : BitVec 64).toNat = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
private theorem eLo2 : wordAbs (0x23e0000000000000#64 : BitVec 64).toNat = 2 ^ (-449 : ℤ) := by unfold wordAbs; norm_num
private theorem eN : wordAbs (0x3f90000000000000#64 : BitVec 64).toNat = 1 / 64 := by unfold wordAbs; norm_num
private theorem eN2 : wordAbs (0x3ff0000000000000#64 : BitVec 64).toNat = 1 := by unfold wordAbs; norm_num

theorem u32 (fx : Fin64 x) (h : 0 < val x) : U32 (bw x) (val x) :=
  ⟨ltP fx h (by decide) e32, (cmpP fx h (by decide) e32).2⟩

private theorem wLo_le (n : ℕ) : (wLo n).toNat ≤ wMx.toNat ∧ (wLo n).toNat ≤ wInf.toNat ∧ (wN n).toNat ≤ wMx.toNat := by
  unfold wLo wN; split_ifs <;> decide

private theorem mx_lt : wMx.toNat < wInf.toNat := by decide

/-- Where the main paths start. -/
private theorem loP (fx : Fin64 x) (h : 0 < val x) : ((bw x).toNat < (wLo n).toNat → val x ≤ if n = 2 then 2 ^ (-449 : ℤ) else 2 ^ (-1022 : ℤ)) ∧
    (¬ (bw x).toNat < (wLo n).toNat → (if n = 2 then 2 ^ (-449 : ℤ) else 2 ^ (-1022 : ℤ)) ≤ val x) := by
  unfold wLo
  split_ifs
  · exact cmpP fx h (by decide) eLo2
  · exact cmpP fx h (by decide) eLo

/-- Where the rows do. -/
private theorem nP (fx : Fin64 x) (h : 0 < val x) : ((bw x).toNat < (wN n).toNat → val x < if n = 2 then 1 else 1 / 64) ∧
    (¬ (bw x).toNat < (wN n).toNat → lo n ≤ val x) := by
  unfold wN lo
  split_ifs
  · exact ⟨ltP fx h (by decide) eN2, (cmpP fx h (by decide) eN2).2⟩
  · exact ⟨ltP fx h (by decide) eN, (cmpP fx h (by decide) eN).2⟩

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

private theorem two449 : (1 : ℝ) / 2 ^ 449 = 2 ^ (-449 : ℤ) := by rw [zpow_neg, one_div]; norm_cast

/-! ## Out of line -/

/-- What `lowK` may stand for: `K_n(x)`, or `e^x·K_n(x)`. -/
def LowR (n : ℕ) (x r : ℝ) : Prop :=
  (n = 0 → |r - kR 0 x| ≤ 1 / 2 ^ 60) ∧ (n = 1 → |1 / x - r| ≤ 1) ∧ (n = 2 → r = kR 2 x)

theorem lowK_spec (b : Bool) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 2) (fx : Fin64 x) (h0 : 0 < val x)
    (h1 : (bw x).toNat < (wLo n).toNat) {r : ℝ} (hr : LowR n (val x) r) : Close64 (lowK b W n (bw x) x) r 0 := by
  have h := (loP (n := n) fx h0).1 h1
  unfold lowK
  interval_cases n
  · rw [ite_eq_left rfl]; rw [ite_eq_right (by norm_num)] at h
    exact low0 b hI fx h0 h (hr.1 rfl)
  · rw [ite_eq_right one_ne_zero, ite_eq_left rfl]; rw [ite_eq_right (by norm_num)] at h
    exact low1 fx h0 h (hr.2.1 rfl)
  · rw [ite_eq_right two_ne_zero, ite_eq_right (by norm_num)]; rw [ite_eq_left rfl] at h
    rw [hr.2.2 rfl]
    obtain ⟨c1, c2⟩ := cmpP fx h0 (c := w512) (by decide) e512
    by_cases h5 : (bw x).toNat < w512.toNat
    · rw [ite_eq_left h5]; exact big (k2_big h0 (c1 h5))
    · rw [ite_eq_right h5]; exact low2 b fx (c2 h5) h

/-- `coldK` at `0 < x < 745`. -/
theorem coldK_low (b : Bool) (W : L64Words) (n : ℕ) (fx : Fin64 x) (h0 : 0 < val x) (h1 : (bw x).toNat < wMx.toNat) :
    coldK b W n x = lowK b W n (bw x) x := by
  unfold coldK
  dsimp only
  have z : bw x &&& 0x7fffffffffffffff#64 ≠ 0#64 := fun h => by
    have e := absU x
    rw [h] at e
    have := val_zero_of_word fx e.symm
    linarith only [this, h0]
  have l := mx_lt
  rw [ite_eq_right z, ite_eq_right (by omega), ite_eq_right (fun h => by rw [h] at h1; omega), ite_eq_left h1]

/-- `coldK` from 745 on. -/
theorem coldK_high (b : Bool) (W : L64Words) (n : ℕ) (fx : Fin64 x) (h0 : 0 < val x) (h1 : ¬ (bw x).toNat < wMx.toNat) :
    coldK b W n x = d64 0 := by
  have f := fin_lt fx
  rw [posU fx h0] at f
  unfold coldK
  dsimp only
  rw [ite_eq_right (fun h => by rw [posU fx h0] at h; rw [h] at h1; exact h1 (by decide)), ite_eq_right (by omega),
    ite_eq_right (fun h => by rw [h] at f; omega), ite_eq_right h1]

/-! ## The values -/

/-- **`k0`, `k1`, `k2` at every finite `x > 0`.** -/
theorem kM_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 2) (hT : TabOK T n)
    (fx : Fin64 x) (h0 : 0 < val x) : Close64 (kM b T W K n x) (kR n (val x)) 0 := by
  have w1 : (wLoK n).toNat ≤ wMx.toNat := by unfold wLoK wLo; split_ifs <;> decide
  obtain ⟨m1, m2⟩ := cmpP fx h0 (c := wMx) (by decide) eMx
  have zero : ¬ (bw x).toNat < wMx.toNat → Close64 (d64 0) (kR n (val x)) 0 := fun hM => by
    obtain ⟨t0, t1⟩ := kR_tiny hn (m2 hM)
    refine close_of ⟨Mathri.Special.BesselIn.F64.k0.1, ?_⟩
    rw [Mathri.Special.BesselIn.F64.k0.2, zero_sub, abs_neg, abs_of_nonneg t0]
    exact t1.trans (ulp64_ge_min _)
  have low : (bw x).toNat < (wLo n).toNat → Close64 (coldK b W n x) (kR n (val x)) 0 := fun hl => by
    rw [coldK_low b W n fx h0 (hl.trans_le (wLo_le n).1)]
    obtain ⟨i0, i1⟩ := k1_inv h0
    refine lowK_spec b hI hn fx h0 hl ⟨?_, ?_, ?_⟩
    · rintro rfl; rw [sub_self, abs_zero]; positivity
    · rintro rfl; rw [abs_le]; constructor <;> linarith only [i0, i1]
    · rintro rfl; rfl
  unfold kM
  dsimp only
  by_cases h : (bw x - wLoK n).toNat < (wMx - wLoK n).toNat
  · rw [ite_eq_left h]
    obtain ⟨g1, g2⟩ := (in_range w1).1 h
    by_cases hN : (bw x).toNat < (wN n).toNat
    · rw [ite_eq_left hN]
      have q := (nP (n := n) fx h0).1 hN
      unfold nearK
      by_cases n1 : n = 1
      · subst n1
        rw [ite_eq_right (by norm_num)] at q
        rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
        have x6 := (cmpP fx h0 (c := w60) (by decide) e60).2 (not_lt.2 g1)
        obtain ⟨i0, i1⟩ := k1_inv h0
        obtain ⟨p, -, -⟩ := near1_spec b hI fx (le_trans (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)) x6) (q.le.trans (by norm_num))
        refine near_sum p (i1.trans ?_)
        rw [div_le_iff₀ h0]; norm_num at x6 ⊢; linarith only [x6]
      have l := (loP (n := n) fx h0).2 (not_lt.2 (by rwa [show wLoK n = wLo n from ite_eq_right n1] at g1))
      interval_cases n
      · rw [ite_eq_right (by norm_num)] at l q
        rw [ite_eq_left rfl]
        obtain ⟨p, -, p2⟩ := near0_spec b hI fx l (q.le.trans (by norm_num))
        exact near_sum p (p2.trans (by norm_num))
      · exact absurd rfl n1
      · rw [ite_eq_left rfl] at l q
        rw [ite_eq_right two_ne_zero, ite_eq_right (by norm_num)]
        exact close_of (near2_spec b hI fx (by rw [two449]; exact l) q)
    · rw [ite_eq_right hN]
      exact main_spec b hK hn hT fx ((nP fx h0).2 hN) (m1 g2) (u32 fx h0)
  rw [ite_eq_right h]
  rw [in_range w1] at h
  by_cases n1 : n = 1
  · subst n1
    rw [ite_eq_left rfl]
    have f := fin_lt fx
    rw [posU fx h0] at f
    have ew : wInf - wMx + 1#64 = (wInf + 1#64) - wMx := by decide
    have ei : (wInf + 1#64).toNat = wInf.toNat + 1 := by decide
    have ek : wLoK 1 = w60 := rfl
    rw [ek] at h
    unfold edge1 side1
    dsimp only
    rw [ew]
    simp only [in_range (show (wLo 1).toNat ≤ w60.toNat by decide), in_range (show wMx.toNat ≤ (wInf + 1#64).toNat by decide)]
    by_cases h6 : (wLo 1).toNat ≤ (bw x).toNat ∧ (bw x).toNat < w60.toNat
    · simp only [ite_eq_left h6, ite_true]
      have l := (loP (n := 1) fx h0).2 (not_lt.2 h6.1)
      rw [ite_eq_right (by norm_num)] at l
      obtain ⟨i0, i1⟩ := k1_inv h0
      obtain ⟨f, e, -⟩ := inv_spec fx l ((cmpP fx h0 (c := w60) (by decide) e60).1 h6.2) (r := kR 1 (val x)) (by rw [abs_le]; constructor <;> linarith only [i0, i1])
      exact close_of ⟨f, e⟩
    · simp only [ite_eq_right h6]
      by_cases hM : (bw x).toNat < wMx.toNat
      · have e : ((if wMx.toNat ≤ (bw x).toNat ∧ (bw x).toNat < (wInf + 1#64).toNat then 0#64 else 1#64) : BitVec 64) = 1#64 := ite_eq_right (by omega)
        rw [e, ite_eq_right (by decide)]
        exact low (by omega)
      · have e : ((if wMx.toNat ≤ (bw x).toNat ∧ (bw x).toNat < (wInf + 1#64).toNat then 0#64 else 1#64) : BitVec 64) = 0#64 := ite_eq_left (by omega)
        rw [e, ite_eq_left rfl]
        exact zero hM
  rw [ite_eq_right n1]
  rw [show wLoK n = wLo n from ite_eq_right n1] at h
  by_cases hM : (bw x).toNat < wMx.toNat
  · exact low (by omega)
  · rw [coldK_high b W n fx h0 hM]; exact zero hM

/-- `e^x·K₀(x)` is `K₀(x)` for tiny `x`. -/
private theorem k0e_low {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 2 ^ (-1022 : ℤ)) (hb : kR 0 x ≤ 2 ^ 11) : |lapK 0 0 x - kR 0 x| ≤ 1 / 2 ^ 60 := by
  have x9 : x ≤ 1 / 2 ^ 90 := h1.trans (by
    rw [show (1 : ℝ) / 2 ^ 90 = 2 ^ (-90 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have e : lapK 0 0 x = Real.exp x * kR 0 x := by rw [kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have E0 := Real.add_one_le_exp x
  have E1 := Real.exp_bound_div_one_sub_of_interval h0.le (by norm_num at x9 ⊢; linarith only [x9] : x < 1)
  have E2 : 1 / (1 - x) ≤ 1 + 2 * x := by
    have x2 : x ≤ 1 / 2 := x9.trans (by norm_num)
    rw [div_le_iff₀ (by linarith only [x2])]
    have := mul_nonneg h0.le (by linarith only [x2] : 0 ≤ 1 - 2 * x)
    linarith only [this]
  have k := kR_zero_nonneg x
  rw [e, show Real.exp x * kR 0 x - kR 0 x = (Real.exp x - 1) * kR 0 x by ring, abs_mul, abs_of_nonneg (by linarith only [E0, h0]), abs_of_nonneg k]
  refine (mul_le_mul (by linarith only [E1, E2, x9] : Real.exp x - 1 ≤ 2 * (1 / 2 ^ 90)) hb k (by positivity)).trans ?_
  norm_num

/-- **`k0e`, `k1e` at every finite `x > 0`.** -/
theorem keM_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 1) (hT : TabOK T n)
    (fx : Fin64 x) (h0 : 0 < val x) : Close64 (keM b T W K n x) (keR n (val x)) 0 := by
  have eR : keR n (val x) = lapK n 0 (val x) := by
    rw [keR, kR_eq_lap, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨-, w1, w2⟩ := wLo_le n
  have mi := mx_lt
  have fl := fin_lt fx
  rw [posU fx h0] at fl
  have n2 : n ≠ 2 := by omega
  unfold keM
  dsimp only
  by_cases h : (bw x - wLo n).toNat < (wInf - wLo n).toNat
  · rw [ite_eq_left h]
    obtain ⟨g1, g2⟩ := (in_range w1).1 h
    have l := (loP (n := n) fx h0).2 (not_lt.2 g1)
    rw [ite_eq_right n2] at l
    by_cases hN : (bw x).toNat < (wN n).toNat
    · rw [ite_eq_left hN]
      have q := (nP (n := n) fx h0).1 hN
      rw [ite_eq_right n2] at q
      unfold nearKE nearK
      dsimp only
      interval_cases n
      · rw [ite_eq_left rfl, ite_eq_right zero_ne_one]
        obtain ⟨p, p1, p2⟩ := near0_spec b hI fx l (q.le.trans (by norm_num))
        exact exp_sum b hK p p1 (p2.trans (by norm_num)) fx h0.le (q.le.trans (by norm_num))
      · rw [ite_eq_right one_ne_zero, ite_eq_left rfl, ite_eq_left rfl]
        obtain ⟨c1, c2⟩ := cmpP fx h0 (c := w60) (by decide) e60
        obtain ⟨d1, d2⟩ := cmpP fx h0 (c := w29) (by decide) e29
        have sp : ¬ (bw x).toNat < w60.toNat → _ := fun h6 =>
          near1_spec b hI fx (le_trans (one_div_pow_le_one_div_pow_of_le (by norm_num) (by norm_num)) (c2 h6)) (q.le.trans (by norm_num))
        by_cases h29 : (bw x).toNat < w29.toNat
        · rw [ite_eq_left h29, eR]
          by_cases h6 : (bw x).toNat < w60.toNat
          · rw [ite_eq_left h6]
            obtain ⟨i0, i1⟩ := k1e_inv h0
            obtain ⟨f, e, hb⟩ := inv_spec fx l (c1 h6) (r := lapK 1 0 (val x)) (by rw [abs_le]; constructor <;> linarith only [i0, i1])
            exact inv_zero (q := d64 wOne / x) f e hb
          · rw [ite_eq_right h6]
            obtain ⟨p, -, p2⟩ := sp h6
            exact near1e_small p p2 (c2 h6) (d1 h29)
        · rw [ite_eq_right h29]
          have x29 := d2 h29
          obtain ⟨p, p1, -⟩ := sp (fun h6 => h29 (h6.trans (by decide)))
          refine exp_sum b hK p p1 ((k1_inv h0).2.trans ?_) fx h0.le (q.le.trans (by norm_num))
          rw [div_le_iff₀ h0]; norm_num at x29 ⊢; linarith only [x29]
    · rw [ite_eq_right hN, eR]
      have q := (nP (n := n) fx h0).2 hN
      obtain ⟨a1, a2⟩ := u32 fx h0
      by_cases h3 : (bw x).toNat < w32.toNat
      · rw [ite_eq_left h3]; exact rowE_spec b (hn.trans one_le_two) hT fx q (a1 h3)
      · rw [ite_eq_right h3]
        obtain ⟨h5, h5'⟩ := cmpP fx h0 (c := w58) (by decide) e58
        obtain ⟨h6, h6'⟩ := cmpP fx h0 (c := w500) (by decide) e500
        exact farKE_spec b (hn.trans one_le_two) hT fx (a2 h3) ⟨h5, h5', h6, h6'⟩
  · rw [ite_eq_right h]
    have hl : (bw x).toNat < (wLo n).toNat := by
      rw [in_range w1] at h; omega
    rw [coldK_low b W n fx h0 (hl.trans_le (wLo_le n).1), eR]
    have l := (loP (n := n) fx h0).1 hl
    rw [ite_eq_right n2] at l
    obtain ⟨i0, i1⟩ := k1e_inv h0
    refine lowK_spec b hI (hn.trans one_le_two) fx h0 hl ⟨?_, ?_, ?_⟩
    · rintro rfl; exact k0e_low h0 l (k0_low_le fx h0 l)
    · rintro rfl; rw [abs_le]; constructor <;> linarith only [i0, i1]
    · intro e; exact absurd e n2

end

/-! ## The ends -/

private theorem coldK_nan (b : Bool) (W : L64Words) (n : ℕ) (hx : wInf.toNat < (bw x).toNat) (h0 : bw x &&& 0x7fffffffffffffff#64 ≠ 0#64) :
    ExecFloat.Binary.isNaN (coldK b W n x) = true := by
  unfold coldK
  dsimp only
  rw [ite_eq_right h0, ite_eq_left hx]
  exact sp64_isNaN_nan

private theorem kM_cold (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (n : ℕ)
    (h : wInf.toNat ≤ (bw x).toNat ∨ (bw x).toNat < (wLo n).toNat) :
    kM b T W K n x = coldK b W n x ∧ keM b T W K n x = coldK b W n x := by
  obtain ⟨-, w2, -⟩ := wLo_le n
  have w1 : (wLoK n).toNat ≤ wMx.toNat := by unfold wLoK wLo; split_ifs <;> decide
  have w3 : (wLo n).toNat ≤ (wLoK n).toNat := by unfold wLoK wLo; split_ifs <;> first | decide | omega
  have := mx_lt
  unfold kM keM
  dsimp only
  rw [ite_eq_right (show ¬ (bw x - wLoK n).toNat < (wMx - wLoK n).toNat by rw [in_range w1]; omega),
    ite_eq_right (show ¬ (bw x - wLo n).toNat < (wInf - wLo n).toNat by rw [in_range w2]; omega)]
  refine ⟨?_, rfl⟩
  by_cases n1 : n = 1
  · subst n1
    rw [ite_eq_left rfl]
    have ew : wInf - wMx + 1#64 = (wInf + 1#64) - wMx := by decide
    have ei : (wInf + 1#64).toNat = wInf.toNat + 1 := by decide
    have l6 : w60.toNat < wMx.toNat := by decide
    unfold edge1 side1
    dsimp only
    rw [ew]
    simp only [in_range (show (wLo 1).toNat ≤ w60.toNat by decide), in_range (show wMx.toNat ≤ (wInf + 1#64).toNat by decide)]
    have h6 : ¬ ((wLo 1).toNat ≤ (bw x).toNat ∧ (bw x).toNat < w60.toNat) := by omega
    simp only [ite_eq_right h6]
    by_cases hi : bw x = wInf
    · have e : ((if wMx.toNat ≤ (bw x).toNat ∧ (bw x).toNat < (wInf + 1#64).toNat then 0#64 else 1#64) : BitVec 64) = 0#64 := ite_eq_left (by rw [hi]; decide)
      rw [e, ite_eq_left rfl]
      unfold coldK
      dsimp only
      rw [hi, ite_eq_right (by decide), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    · have hi' : (bw x).toNat ≠ wInf.toNat := fun e => hi (BitVec.eq_of_toNat_eq e)
      have e : ((if wMx.toNat ≤ (bw x).toNat ∧ (bw x).toNat < (wInf + 1#64).toNat then 0#64 else 1#64) : BitVec 64) = 1#64 := ite_eq_right (by omega)
      rw [e, ite_eq_right (by decide)]
  · rw [ite_eq_right n1]

theorem nanU (hx : ExecFloat.Binary.isNaN x = true) : wInf.toNat < (bw x).toNat ∧ bw x &&& 0x7fffffffffffffff#64 ≠ 0#64 := by
  have h := nanW hx
  have a := absU x
  have e : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  refine ⟨by omega, fun z => ?_⟩
  rw [z] at h; exact absurd h (by decide)

theorem negU (fx : Fin64 x) (h : val x < 0) : wInf.toNat < (bw x).toNat ∧ bw x &&& 0x7fffffffffffffff#64 ≠ 0#64 := by
  have e : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have s : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun h' => by
    have := (val_word_sign x fx).1 h'; linarith only [this, h]
  have w : wInf.toNat < 2 ^ 63 := by decide
  refine ⟨by omega, fun z => ?_⟩
  have a := absU x
  rw [z] at a
  have := val_zero_of_word fx a.symm
  linarith only [this, h]

theorem zeroU (fx : Fin64 x) (h0 : val x = 0) : bw x &&& 0x7fffffffffffffff#64 = 0#64 :=
  BitVec.eq_of_toNat_eq (by rw [absU, sp64_zero fx h0]; rfl)

private theorem ends (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (n : ℕ) : Ends64 (kM b T W K n) ∧ Ends64 (keM b T W K n) := by
  have key : ∀ f : Binary64 → Binary64, (∀ x, (wInf.toNat ≤ (bw x).toNat ∨ (bw x).toNat < (wLo n).toNat) → f x = coldK b W n x) → Ends64 f := by
    intro f hf
    refine ⟨fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_, fun x fx h0 => ?_⟩
    · obtain ⟨u1, u2⟩ := nanU hx
      rw [hf x (.inl u1.le)]; exact coldK_nan b W n u1 u2
    · have e : bw inf64 = wInf := by decide +kernel
      rw [hf _ (.inl (by rw [e]))]
      unfold coldK
      dsimp only
      rw [e, ite_eq_right (by decide), ite_eq_right (lt_irrefl _), ite_eq_left rfl]; rfl
    · have e : bw ninf64 = 0xfff0000000000000#64 := by decide +kernel
      rw [hf _ (.inl (by rw [e]; decide))]
      exact coldK_nan b W n (by rw [e]; decide) (by rw [e]; decide)
    · have z := zeroU fx h0
      have hc : wInf.toNat ≤ (bw x).toNat ∨ (bw x).toNat < (wLo n).toNat := by
        have a := absU x
        rw [z] at a
        have e : (bw x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
        have l := (bw x).isLt
        have w : wInf.toNat ≤ 2 ^ 63 := by decide
        have w' : 0 < (wLo n).toNat := by unfold wLo; split_ifs <;> decide
        change 0 = _ at a
        omega
      rw [hf x hc]
      unfold coldK
      dsimp only
      rw [ite_eq_left z]; rfl
    · obtain ⟨u1, u2⟩ := negU fx h0
      rw [hf x (.inl u1.le)]; exact coldK_nan b W n u1 u2
  exact ⟨key _ fun x h => (kM_cold b T W K n h).1, key _ fun x h => (kM_cold b T W K n h).2⟩

/-! ## The promises -/

section
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}

theorem k_sound (b : Bool) {K : Ker64} (hK : ChKerGood K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 2) (hT : TabOK T n) :
    Spec64 (kR n) (kM b T W K n) 0 :=
  ⟨fun _ fx h0 => kM_spec b hK hI hn hT fx h0, (ends b T W K n).1⟩

theorem ke_sound (b : Bool) {K : Ker64} (hK : ChKerGood K) (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hn : n ≤ 1) (hT : TabOK T n) :
    Spec64 (keR n) (keM b T W K n) 0 :=
  ⟨fun _ fx h0 => keM_spec b hK hI hn hT fx h0, (ends b T W K n).2⟩

end

end Mathri.Special.BesselK.F64
