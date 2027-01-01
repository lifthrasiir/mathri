/-
The models of the binary64 `i0`, `i1`, `i2` (`iF`) and `i0e`, `i1e` (`ieF`) on every binary64: the ranges by the words, the sign of
the odd ones, and the values at NaN, `±∞` and `±0`.
-/
module

public import Mathri.Special.BesselIn.F64.Scaled
public import Mathri.Special.BesselIn.F64.Spec
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI Mathri.Special.BesselI.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn wOne)

set_option exponentiation.threshold 2000

variable {T : List (BitVec 64)} {n : ℕ} {x : Binary64}

/-! ## Words -/

theorem absU (x : Binary64) : (bw x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := sp64_absW x

theorem ofW_abs (x : Binary64) : ofW (bw x &&& 0x7fffffffffffffff#64) = ExecFloat.Binary.abs x := by
  rw [ofW, absU, ← abs_eq_word]

theorem ofW_bw (x : Binary64) : ofW (bw x) = x := by
  unfold ofW; rw [show (bw x).toNat = ExecFloat.Binary.toNatBits x from sp64_bits x, ExecFloat.Binary.ofNatBits_toNatBits]

theorem sgnU (x : Binary64) : bw x &&& wSgn = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else wSgn :=
  sp64_sign_mask _ (toNatBits_lt64 x)

/-- `|x|` against the value of a word. -/
theorem cmpW (fx : Fin64 x) {c : BitVec 64} (hc : 2 ^ 52 ≤ c.toNat) {q : ℝ} (e : wordAbs c.toNat = q) :
    ((bw x &&& 0x7fffffffffffffff#64).toNat < c.toNat → |val x| ≤ q) ∧
      (¬ (bw x &&& 0x7fffffffffffffff#64).toNat < c.toNat → q ≤ |val x|) := by
  rw [absU, ← e]
  exact ⟨fun h => ((word_cmp fx hc).1 h).le, fun h => word_ge fx hc h⟩

theorem e31 : wordAbs w31.toNat = 31 := by unfold wordAbs w31; norm_num
theorem eOv : wordAbs wOv.toNat = 716 := by unfold wordAbs wOv; norm_num
theorem eT : wordAbs wT.toNat = 1 / 2 ^ 30 := by unfold wordAbs wT; norm_num
theorem eTe : wordAbs wTe.toNat = 1 / 2 ^ 55 := by unfold wordAbs wTe; norm_num
theorem e58 : wordAbs w58.toNat = 2 ^ 58 := by unfold wordAbs w58; norm_num
theorem e500 : wordAbs w500.toNat = 2 ^ 500 := by
  unfold wordAbs w500
  rw [show (2 : ℝ) ^ 500 = 2 ^ (500 : ℤ) by norm_cast]; norm_num

/-- Finite words lie below that of `∞`. -/
theorem fin_lt (fx : Fin64 x) : (bw x &&& 0x7fffffffffffffff#64).toNat < wInf.toNat := by
  rw [absU]; exact sp64_fin_lt fx

/-! ## The sign of the odd functions -/

private theorem neg_close {v : Binary64} {r : ℝ} (h : Close64 v r 0) : Close64 (-v) (-r) 0 := by
  rcases h with ⟨f, e⟩ | ⟨e, m⟩
  · refine .inl ⟨neg_fin f, ?_⟩
    rw [val_neg f, ulp_neg, show -val v - -r = -(val v - r) by ring, abs_neg]; exact e
  · have r0 : r ≠ 0 := by
      rintro rfl
      rw [max64_def, abs_zero, zero_add, zpow_zero, one_mul] at m
      have h1 : ulp 0 ≤ ulp 1 := Model.ulpAt_mono fmt (by rw [abs_zero, abs_one]; norm_num)
      have h2 := ulp_le_of_lt (v := 1) (E := 1) one_ne_zero (by norm_num) (by rw [abs_one]; norm_num)
      have h3 : (2 : ℝ) ^ (1 - 53 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
      have h4 : (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 := by rw [← pow_add]
      have h5 : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ 971 = P at *
      norm_num at h4
      linarith only [m, h1, h2, h3, h4, h5]
    refine .inr ⟨?_, by rwa [abs_neg, ulp_neg]⟩
    rw [e]; unfold infOf64
    rcases lt_or_gt_of_ne r0 with h | h
    · rw [ite_eq_left h, ite_eq_right (by linarith only [h])]; decide +kernel
    · rw [ite_eq_right (by linarith only [h]), ite_eq_left (by linarith only [h])]; decide +kernel

/-- The sign of `x` on a result for `|x|`. -/
theorem signed (fx : Fin64 x) {v : Binary64} {R : ℝ → ℝ} (hR : ∀ t, R (-t) = -R t) (h : Close64 v (R |val x|) 0) :
    Close64 (ofW (bw v ^^^ (bw x &&& wSgn))) (R (val x)) 0 := by
  rw [sgnU]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs, BitVec.xor_zero, ofW_bw]
    rwa [abs_of_nonneg ((val_word_sign x fx).1 hs)] at h
  · rw [ite_eq_right hs, show ofW (bw v ^^^ wSgn) = -v from sp64_xor_neg v]
    have := neg_close h
    rwa [abs_of_nonpos ((val_word_sign x fx).2.1 (not_lt.1 hs)), hR, neg_neg] at this

theorem iR_even (hn : n = 0 ∨ n = 2) (x : ℝ) : iR n x = iR n |x| := by
  rw [iR_eq, iR_eq, sq_abs]
  rcases hn with rfl | rfl
  · rw [pow_zero, pow_zero]
  · rw [div_pow, div_pow, sq_abs]

theorem iR_odd (x : ℝ) : iR 1 (-x) = -iR 1 x := by rw [iR_eq, iR_eq, neg_sq]; ring

theorem i0eR_eq (x : ℝ) : i0eR x = lapI 0 0 |x| := by
  rw [i0eR, iR_even (.inl rfl), iR_eq_lap, pow_zero, one_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem i1eR_abs (x : ℝ) : i1eR |x| = |x| * lapI 1 0 |x| := by
  rw [i1eR, abs_abs, iR_eq_lap, pow_one, mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem i1eR_odd (x : ℝ) : i1eR (-x) = -i1eR x := by rw [i1eR, i1eR, abs_neg, iR_odd, mul_neg]

/-! ## `i0`, `i1`, `i2` -/

/-- `+∞` where `I_n` is beyond the finite numbers. -/
theorem big {r : ℝ} (h : 2 ^ 1024 ≤ r) : Close64 (ofW wInf) r 0 := by
  have p0 : (0 : ℝ) < 2 ^ 1024 := by positivity
  have p1 : (0 : ℝ) < 2 ^ 971 := by positivity
  refine .inr ⟨?_, ?_⟩
  · unfold infOf64; rw [ite_eq_right (not_lt.2 (p0.le.trans h))]; rfl
  · rw [max64_def, abs_of_pos (p0.trans_le h), zpow_zero, one_mul]
    have hu := (two_zpow_pos (-1074)).trans_le (ulp64_ge_min r)
    linarith only [h, hu, p1]

private theorem main_ok (b : Bool) {K : Ker64} (hK : ChKerGood K) (hn : n ≤ 2) (hT : TabOK T n) (fx : Fin64 x)
    (h0 : n = 0 ∨ 1 / 2 ^ 30 ≤ |val x|) (h1 : |val x| ≤ 716) :
    Close64 (mainF b T K n (bw x &&& 0x7fffffffffffffff#64) (ExecFloat.Binary.abs x)) (iR n |val x|) 0 := by
  have fa := abs_fin fx
  have va := val_abs fx
  obtain ⟨c1, c2⟩ := cmpW fx (c := w31) (by decide) e31
  unfold mainF
  rw [← va] at h0 h1 c1 c2 ⊢
  by_cases h : (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat
  · rw [ite_eq_left h]
    refine near_spec b hK hn hT fa (h0.imp (fun h => ⟨h, by rw [va]; exact abs_nonneg _⟩) fun h => le_trans (by norm_num) h) (c1 h)
  · rw [ite_eq_right h]
    exact far_spec b hK hn hT fa (c2 h) h1

/-- A window of words. -/
theorem win {u lo hi : BitVec 64} (h : lo.toNat ≤ hi.toNat) : (u - lo).toNat < (hi - lo).toNat ↔ lo.toNat ≤ u.toNat ∧ u.toNat < hi.toNat := by
  have := u.isLt; have := lo.isLt; have := hi.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub]; omega

theorem topW_fin {u : BitVec 64} (h : u.toNat < wInf.toNat) : topW u = if wOv.toNat ≤ u.toNat then wInf else wNaN := by
  unfold topW
  have e1 : wOv.toNat = 0x4086600000000000 := rfl
  have e2 : wInf.toNat = 0x7ff0000000000000 := rfl
  have e3 : (wInf - wOv + 1#64).toNat = 0x3f69a00000000001 := rfl
  have := u.isLt
  rw [BitVec.toNat_sub, e1, e3]
  rw [e2] at h
  by_cases hc : 0x4086600000000000 ≤ u.toNat
  · rw [ite_eq_left hc, ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]

theorem topW_nan {u : BitVec 64} (h : wInf.toNat < u.toNat) (h' : u.toNat < 2 ^ 63) : topW u = wNaN := by
  unfold topW
  have e1 : wOv.toNat = 0x4086600000000000 := rfl
  have e2 : wInf.toNat = 0x7ff0000000000000 := rfl
  have e3 : (wInf - wOv + 1#64).toNat = 0x3f69a00000000001 := rfl
  rw [BitVec.toNat_sub, e1, e3]
  rw [e2] at h
  rw [ite_eq_right (by omega)]

theorem topW_inf : topW wInf = wInf := by decide

theorem nanOfW : ExecFloat.Binary.isNaN (ofW wNaN) = true := by decide +kernel

/-- NaN with a sign. -/
theorem nanSgn (x : Binary64) : ExecFloat.Binary.isNaN (ofW (wNaN ^^^ (bw x &&& wSgn))) = true := by
  rw [sgnU]; split_ifs <;> decide +kernel

private theorem one_ok : Fin64 (ofW wOneB) ∧ val (ofW wOneB) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [show val (ofW wOneB) = _ from v]; push_cast; rfl⟩

/-- 1 against a value next to it. -/
private theorem one_close {r : ℝ} (h : |1 - r| ≤ 1 / 2 ^ 54) : Close64 (ofW wOneB) r 0 := by
  refine .inl ⟨one_ok.1, ?_⟩
  have := ulp_ge r
  rw [abs_of_pos (by norm_num at h; linarith only [(abs_le.1 h).2] : 0 < r)] at this
  rw [one_ok.2, zpow_zero, one_mul]
  norm_num at this h ⊢; linarith only [this, h, (abs_le.1 h).2]

/-- **`i0`, `i1`, `i2` at every finite `x`.** -/
theorem iF_spec (b : Bool) {K : Ker64} (hK : ChKerGood K) (hn : n ≤ 2) (hT : TabOK T n) (fx : Fin64 x) :
    Close64 (iF b T K n x) (iR n (val x)) 0 := by
  have fa := abs_fin fx
  have va := val_abs fx
  have a0 : 0 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact abs_nonneg _
  obtain ⟨o1, o2⟩ := cmpW fx (c := wOv) (by decide) eOv
  obtain ⟨t1, t2⟩ := cmpW fx (c := wT) (by decide) eT
  have hu := fin_lt fx
  unfold iF
  dsimp only
  rw [ofW_abs]
  by_cases h : wT.toNat ≤ (bw x &&& 0x7fffffffffffffff#64).toNat ∧ (bw x &&& 0x7fffffffffffffff#64).toNat < wOv.toNat
  · rw [ite_eq_left ((win (by decide)).2 h)]
    have m := main_ok b hK hn hT fx (.inr (t2 (not_lt.2 h.1))) (o1 h.2)
    by_cases n1 : n = 1
    · subst n1
      rw [ite_eq_left rfl]
      exact signed fx iR_odd m
    · rw [ite_eq_right n1, iR_even (by omega)]; exact m
  rw [ite_eq_right (mt (win (by decide)).1 h)]
  unfold edgeF
  by_cases ht : (bw x &&& 0x7fffffffffffffff#64).toNat < wT.toNat
  · simp only [ite_eq_left ht]
    have a1 := t1 ht
    by_cases n0 : n = 0
    · rw [ite_eq_left n0, iR_even (.inl n0)]
      subst n0
      obtain ⟨l, r⟩ := iR_small 0 (abs_nonneg (val x)) (a1.trans (by norm_num))
      have a2 : |val x| ^ 2 ≤ 1 / 2 ^ 30 * (1 / 2 ^ 30) := by rw [sq]; exact mul_le_mul a1 a1 (abs_nonneg _) (by positivity)
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at l r
      refine one_close ?_
      have c : (1 : ℝ) / 2 ^ 30 * (1 / 2 ^ 30) ≤ 1 / 2 ^ 54 := by norm_num
      rw [abs_le]; constructor <;> linarith only [l, r, a2, c]
    rw [ite_eq_right n0]
    by_cases n1 : n = 1
    · subst n1
      rw [ite_eq_left rfl]
      have := tiny1 fa a0 (by rw [va]; exact a1)
      rw [va] at this
      exact signed fx iR_odd this
    · obtain rfl : n = 2 := by omega
      rw [ite_eq_right n1, iR_even (.inr rfl), ofW_bw]
      have := tiny2 fa a0 (by rw [va]; exact a1)
      rwa [va] at this
  · simp only [ite_eq_right ht]
    have ho : wOv.toNat ≤ (bw x &&& 0x7fffffffffffffff#64).toNat := by omega
    have B := big (iR_big hn (o2 (not_lt.2 ho)))
    rw [topW_fin hu, ite_eq_left ho]
    by_cases n0 : n = 0
    · rw [ite_eq_left n0, iR_even (.inl n0)]; exact B
    rw [ite_eq_right n0]
    by_cases n1 : n = 1
    · subst n1
      rw [ite_eq_left rfl]
      have := signed fx iR_odd B
      rwa [show bw (ofW wInf) = wInf by decide +kernel] at this
    · rw [ite_eq_right n1, iR_even (by omega)]; exact B

/-! ## `i0e`, `i1e` -/

private theorem farE_ok (b : Bool) (hn : n ≤ 2) (hT : TabOK T n) (fx : Fin64 x) (h0 : 31 ≤ |val x|) :
    Close64 (farE b T (bw x &&& 0x7fffffffffffffff#64) (ExecFloat.Binary.abs x)) (|val x| ^ n * lapI n 0 |val x|) 0 := by
  have h5 := cmpW fx (c := w58) (by decide) e58
  have h6 := cmpW fx (c := w500) (by decide) e500
  have va := val_abs fx
  rw [← va] at h0 h5 h6 ⊢
  exact farE_spec b hn hT (abs_fin fx) h0 ⟨h5.1, h5.2, h6.1, h6.2⟩

/-- **`i0e` at every finite `x`.** -/
theorem i0eF_spec (b : Bool) (hT : TabOK T 0) (fx : Fin64 x) : Close64 (ieF b T 0 x) (i0eR (val x)) 0 := by
  have va := val_abs fx
  have x0 := abs_nonneg (val x)
  obtain ⟨c1, c2⟩ := cmpW fx (c := w31) (by decide) e31
  obtain ⟨t1, t2⟩ := cmpW fx (c := wTe) (by decide) eTe
  have hu := fin_lt fx
  unfold ieF
  dsimp only
  rw [ofW_abs, i0eR_eq]
  by_cases ht : (bw x &&& 0x7fffffffffffffff#64).toNat < wTe.toNat
  · rw [ite_eq_right (mt (win (by decide)).1 (by omega))]
    unfold edgeE
    rw [ite_eq_left rfl, ite_eq_left ht]
    have a1 := t1 ht
    obtain ⟨l, r⟩ := iR_small 0 x0 (a1.trans (by norm_num))
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at l r
    have e : lapI 0 0 |val x| = Real.exp (-|val x|) * iR 0 |val x| := by
      rw [iR_eq_lap, pow_zero, one_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    refine one_close ?_
    rw [e]
    have e0 := Real.add_one_le_exp (-|val x|)
    have e1 : Real.exp (-|val x|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [x0])
    have ep := Real.exp_pos (-|val x|)
    generalize |val x| = a at *
    have a2 : a ^ 2 ≤ a := by rw [sq]; have := mul_le_mul_of_nonneg_left (a1.trans (by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1)) x0; linarith only [this]
    have u := mul_le_mul_of_nonneg_right e1 (by linarith only [l] : 0 ≤ iR 0 a)
    have v := mul_le_mul_of_nonneg_left l ep.le
    have c : (1 : ℝ) / 2 ^ 54 = 2 * (1 / 2 ^ 55) := by norm_num
    rw [c, abs_le]; constructor <;> linarith only [u, v, r, a2, a1, e0, x0]
  rw [ite_eq_left ((win (by decide)).2 ⟨by omega, hu⟩), ite_eq_left rfl]
  by_cases h : (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat
  · rw [ite_eq_left h]
    have := nearE0 b hT (abs_fin fx) (by rw [va]; exact abs_nonneg _) (by rw [va]; exact c1 h)
    rwa [va] at this
  · rw [ite_eq_right h]
    have := farE_ok b (by norm_num) hT fx (c2 h)
    rwa [pow_zero, one_mul] at this

/-- **`i1e` at every finite `x`.** -/
theorem i1eF_spec (b : Bool) (hT : TabOK T 1) (fx : Fin64 x) : Close64 (ieF b T 1 x) (i1eR (val x)) 0 := by
  have va := val_abs fx
  obtain ⟨c1, c2⟩ := cmpW fx (c := w31) (by decide) e31
  obtain ⟨t1, t2⟩ := cmpW fx (c := wTe) (by decide) eTe
  have hu := fin_lt fx
  unfold ieF
  dsimp only
  rw [ofW_abs]
  by_cases ht : (bw x &&& 0x7fffffffffffffff#64).toNat < wTe.toNat
  · rw [ite_eq_right (mt (win (by decide)).1 (by omega))]
    unfold edgeE
    rw [ite_eq_right one_ne_zero, ite_eq_left ht]
    refine signed fx i1eR_odd ?_
    rw [i1eR_abs]
    have := tinyE (abs_fin fx) (by rw [va]; exact abs_nonneg _) (by rw [va]; exact t1 ht)
    rwa [va] at this
  rw [ite_eq_left ((win (by decide)).2 ⟨by omega, hu⟩), ite_eq_right one_ne_zero]
  refine signed fx i1eR_odd ?_
  rw [i1eR_abs]
  by_cases h : (bw x &&& 0x7fffffffffffffff#64).toNat < w31.toNat
  · rw [ite_eq_left h]
    have := nearE1 b hT (abs_fin fx) (by rw [va]; exact t2 ht) (by rw [va]; exact c1 h)
    rwa [va] at this
  · rw [ite_eq_right h]
    have := farE_ok b (by norm_num) hT fx (c2 h)
    rwa [pow_one] at this

/-! ## The ends -/

theorem nanW (hx : ExecFloat.Binary.isNaN x = true) : wInf.toNat < (bw x &&& 0x7fffffffffffffff#64).toNat := by
  rw [absU]; exact sp64_nan_word hx

private theorem ltT {u : BitVec 64} (h : wInf.toNat ≤ u.toNat) : ¬ u.toNat < wT.toNat ∧ ¬ u.toNat < wTe.toNat := by
  have e1 : wT.toNat < wInf.toNat := by decide
  have e2 : wTe.toNat < wInf.toNat := by decide
  omega

private theorem out {u : BitVec 64} (h : wInf.toNat ≤ u.toNat) :
    ¬ (u - wT).toNat < (wOv - wT).toNat ∧ ¬ (u - wTe).toNat < (wInf - wTe).toNat := by
  have e1 : wOv.toNat < wInf.toNat := by decide
  exact ⟨mt (win (by decide)).1 (by omega), mt (win (by decide)).1 (by omega)⟩

theorem iF_nan (b : Bool) (T : List (BitVec 64)) (K : Ker64) (n : ℕ) (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (iF b T K n x) = true := by
  have h := nanW hx
  have h' : (bw x &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by rw [absU]; exact Nat.mod_lt _ (by norm_num)
  unfold iF edgeF
  dsimp only
  rw [ite_eq_right (out h.le).1]
  simp only [ite_eq_right (ltT h.le).1, topW_nan h h']
  split_ifs
  · exact nanOfW
  · exact nanSgn x
  · exact nanOfW

theorem ieF_nan (b : Bool) (T : List (BitVec 64)) (n : ℕ) (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (ieF b T n x) = true := by
  have h := nanW hx
  have e : (wInf + 1#64).toNat = wInf.toNat + 1 := by decide
  unfold ieF edgeE
  dsimp only
  rw [ite_eq_right (out h.le).2]
  simp only [ite_eq_right (ltT h.le).2, ite_eq_right (show ¬ (bw x &&& 0x7fffffffffffffff#64).toNat < (wInf + 1#64).toNat by omega)]
  split_ifs
  · exact nanOfW
  · exact nanSgn x

theorem infU {s : Binary64} (hs : s = inf64 ∨ s = ninf64) : bw s &&& 0x7fffffffffffffff#64 = wInf := by
  rcases hs with rfl | rfl <;> decide +kernel

theorem iF_inf (b : Bool) (T : List (BitVec 64)) (K : Ker64) (n : ℕ) {s : Binary64} (hs : s = inf64 ∨ s = ninf64) :
    iF b T K n s = if n = 1 then ofW (wInf ^^^ (bw s &&& wSgn)) else ofW wInf := by
  unfold iF edgeF
  dsimp only
  rw [infU hs, ite_eq_right (out le_rfl).1]
  simp only [ite_eq_right (ltT le_rfl).1, topW_inf]
  split_ifs <;> first | rfl | omega

theorem ieF_inf (b : Bool) (T : List (BitVec 64)) (n : ℕ) {s : Binary64} (hs : s = inf64 ∨ s = ninf64) :
    ieF b T n s = if n = 0 then d64 0 else ofW (0#64 ^^^ (bw s &&& wSgn)) := by
  unfold ieF edgeE
  dsimp only
  rw [infU hs, ite_eq_right (out le_rfl).2]
  simp only [ite_eq_right (ltT le_rfl).2, ite_eq_left (show wInf.toNat < (wInf + 1#64).toNat by decide)]
  rfl

private theorem zeroU (fx : Fin64 x) (h0 : val x = 0) : bw x &&& 0x7fffffffffffffff#64 = 0#64 :=
  BitVec.eq_of_toNat_eq (by rw [absU, sp64_zero fx h0]; rfl)

private theorem zeroR (fx : Fin64 x) (h0 : val x = 0) : ofW (bw (ofW 0#64 * d64 wHalf) ^^^ (bw x &&& wSgn)) = x := by
  have hz := sp64_zero fx h0
  have hl := toNatBits_lt64 x
  rw [show bw (ofW 0#64 * d64 wHalf) = 0#64 by decide +kernel, BitVec.zero_xor, sgnU]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have e : ExecFloat.Binary.toNatBits x = 0 := by omega
    rw [ite_eq_left hs, ← ofW_bw x, bw, e]
  · have e : ExecFloat.Binary.toNatBits x = 2 ^ 63 := by omega
    rw [ite_eq_right hs, ← ofW_bw x, bw, e]; rfl

theorem i1F_zero (b : Bool) (T : List (BitVec 64)) (K : Ker64) (fx : Fin64 x) (h0 : val x = 0) : iF b T K 1 x = x := by
  unfold iF edgeF
  dsimp only
  rw [zeroU fx h0, ite_eq_right (by decide), ite_eq_right one_ne_zero, ite_eq_left rfl, ite_eq_left (by decide)]
  exact zeroR fx h0

theorem i1eF_zero (b : Bool) (T : List (BitVec 64)) (fx : Fin64 x) (h0 : val x = 0) : ieF b T 1 x = x := by
  unfold ieF edgeE
  dsimp only
  rw [zeroU fx h0, ite_eq_right (by decide), ite_eq_right one_ne_zero, ite_eq_left (by decide)]
  exact zeroR fx h0

/-! ## The promises -/

theorem i0_sound (b : Bool) {K : Ker64} (hK : ChKerGood K) (hT : TabOK T 0) : I0Spec64 (iF b T K 0) 0 :=
  ⟨fun _ fx => iF_spec b hK (by norm_num) hT fx, fun _ hx => iF_nan b T K 0 hx, iF_inf b T K 0 (.inl rfl), iF_inf b T K 0 (.inr rfl)⟩

theorem i2_sound (b : Bool) {K : Ker64} (hK : ChKerGood K) (hT : TabOK T 2) : I2Spec64 (iF b T K 2) 0 :=
  ⟨fun _ fx => iF_spec b hK (by norm_num) hT fx, fun _ hx => iF_nan b T K 2 hx, iF_inf b T K 2 (.inl rfl), iF_inf b T K 2 (.inr rfl)⟩

theorem i1_sound (b : Bool) {K : Ker64} (hK : ChKerGood K) (hT : TabOK T 1) : I1Spec64 (iF b T K 1) 0 :=
  ⟨fun _ fx => iF_spec b hK (by norm_num) hT fx,
    ⟨fun _ hx => iF_nan b T K 1 hx, (iF_inf b T K 1 (.inl rfl)).trans (by decide +kernel), (iF_inf b T K 1 (.inr rfl)).trans (by decide +kernel)⟩,
    fun _ fx h0 => i1F_zero b T K fx h0⟩

theorem i0e_sound (b : Bool) (hT : TabOK T 0) : I0eSpec64 (ieF b T 0) 0 :=
  ⟨fun _ fx => i0eF_spec b hT fx, fun _ hx => ieF_nan b T 0 hx, ieF_inf b T 0 (.inl rfl), ieF_inf b T 0 (.inr rfl)⟩

theorem i1e_sound (b : Bool) (hT : TabOK T 1) : I1eSpec64 (ieF b T 1) 0 :=
  ⟨fun _ fx => i1eF_spec b hT fx,
    ⟨fun _ hx => ieF_nan b T 1 hx, (ieF_inf b T 1 (.inl rfl)).trans (by decide +kernel), (ieF_inf b T 1 (.inr rfl)).trans (by decide +kernel)⟩,
    fun _ fx h0 => i1eF_zero b T fx h0⟩

end Mathri.Special.BesselIn.F64
