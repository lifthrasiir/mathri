/-
The binary32 `jn` and `yn` (`jnFn`, `ynFn`) keep their promises, within `1 + κ` ulp, with FMA and without, for every `n` of 32 bits: the
binary64 value that is rounded is within `2^-26·(|f| + 2·|x·f'|)` of `f` (`Nrc`), or both it and `f` are out of the range of binary32.
-/
module

public import Mathri.Special.BesselN.Spec
public import Mathri.Special.BesselN.F32.Fn
public import Mathri.Special.BesselJ.F32.Spec
import Mathri.F32.Neg
import Mathri.Special.BesselJ.F32.Good
import Mathri.Special.BesselN.F32.OscSpec
import Mathri.Special.BesselN.F32.RowsSpec
import Mathri.Special.BesselN.F32.ExpSpec
import Mathri.Special.BesselN.F32.TrnSpec
import Mathri.Special.F32.RndCond
import Mathri.Pow.F32.ClampFns
import Mathri.F32.Ovf
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselN.F32

open Mathri.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

/-! ## Before the rounding -/

/-- The value that is rounded, for a function `F` with `D = |x·F'|`: near it, or both too small or too large for binary32. -/
def Nrc (v : Binary64) (F D : ℝ) : Prop :=
  Fin64 v ∧ (|val v - F| ≤ 1 / 2 ^ 26 * |F| + 1 / 2 ^ 25 * D ∨ Nr v F ∨ (val v ≤ -2 ^ 180 ∧ F ≤ -2 ^ 180))

/-- An overflow. -/
private theorem ovf_close {v : Binary64} {F D : ℝ} (fv : Fin64 v) (D0 : 0 ≤ D) (h : 2 ^ 180 ≤ val v) (hF : 2 ^ 180 ≤ F) :
    F32.CondClose (rndF v) F D 0 := by
  refine .inr (.inl ⟨rnd_inf fv (le_trans (by norm_num) h), ?_⟩)
  have u : 0 ≤ F32.ulp F := (mul_nonneg (by positivity) (abs_nonneg F)).trans (F32.ulp_ge F)
  have : 0 ≤ (2 : ℝ) ^ (0 : ℤ) * (F32.ulp F + 2 ^ (-24 : ℤ) * D) := by positivity
  have : (2 : ℝ) ^ 128 - 2 ^ 104 < 2 ^ 180 := by norm_num
  linarith only [hF, ‹0 ≤ (2 : ℝ) ^ (0 : ℤ) * (F32.ulp F + 2 ^ (-24 : ℤ) * D)›, this]

private theorem ulpn (v : ℝ) : F32.ulp (-v) = F32.ulp v := (Model.ulpAt_mono _ (abs_neg v).le).antisymm (Model.ulpAt_mono _ (abs_neg v).ge)

private theorem nn (x : Binary32) : - -x = x := by
  apply ExecFloat.Binary.toModel_inj.1
  rw [ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg, Model.neg_neg]

private theorem ninf_neg : (-F32.inf32 : Binary32) = F32.ninf32 := by decide +kernel

/-- Within one ulp is within `1 + κ` ulp. -/
private theorem of_close {y : Binary32} {F D : ℝ} (h : Pow.Close32 y F 0) (D0 : 0 ≤ D) : F32.CondClose y F D 0 := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .of_ulp a b D0
  · have k : (0 : ℝ) ≤ 2 ^ (0 : ℤ) * (2 ^ (-24 : ℤ) * D) := by positivity
    rw [Pow.max32_def] at b
    rw [Pow.infOf32] at a
    unfold F32.CondClose
    rw [mul_add]
    split_ifs at a with c
    · refine .inr (.inr ⟨a, ?_⟩)
      rw [abs_of_neg c] at b
      norm_num at b k ⊢; linarith only [b, k]
    · refine .inr (.inl ⟨a, ?_⟩)
      rw [abs_of_nonneg (not_lt.1 c)] at b
      norm_num at b k ⊢; linarith only [b, k]

/-- The rounding of the value, or of its negative. -/
theorem Nrc.close {v u : Binary64} {F D : ℝ} (h : Nrc v F D) (D0 : 0 ≤ D) (fu : Fin64 u) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hu : val u = s * val v) : F32.CondClose (rndF u) (s * F) D 0 := by
  have s1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have e : |val u - s * F| = |val v - F| := by rw [hu, ← mul_sub, abs_mul, s1, one_mul]
  have e' : |s * F| = |F| := by rw [abs_mul, s1, one_mul]
  obtain ⟨fv, h | h | ⟨h1, h2⟩⟩ := h
  · exact rnd_cond fu D0 (by rw [e, e']; exact h)
  · exact of_close (Nr.close (F := s * F) ⟨fu, by rw [e, e']; exact h.2⟩) D0
  · rcases hs with rfl | rfl
    · rw [one_mul] at hu ⊢
      have fn : Fin64 (-u) := neg_fin fu
      have o := ovf_close (v := -u) (F := -F) fn D0 (by rw [val_neg fu, hu]; linarith only [h1]) (by linarith only [h2])
      rw [Mathri.F32.rndF_neg fu] at o
      have hr : rndF u = F32.ninf32 := by
        rw [← nn (rndF u), ← Mathri.F32.rndF_neg fu, rnd_inf fn (le_trans (by norm_num) (by
          rw [val_neg fu, hu]; linarith only [h1] : (2 : ℝ) ^ 180 ≤ val (-u)))]
        exact ninf_neg
      refine .inr (.inr ⟨hr, ?_⟩)
      have u0 : 0 ≤ F32.ulp F := (mul_nonneg (by positivity) (abs_nonneg F)).trans (F32.ulp_ge F)
      have : 0 ≤ (2 : ℝ) ^ (0 : ℤ) * (F32.ulp F + 2 ^ (-24 : ℤ) * D) := by positivity
      have t : (2 : ℝ) ^ 128 - 2 ^ 104 < 2 ^ 180 := by norm_num
      linarith only [h2, this, t]
    · exact ovf_close fu D0 (by rw [hu]; linarith only [h1]) (by linarith only [h2])

/-! ## The sign and the order -/

/-- The sign bit of the word changes the sign. -/
theorem sgV_eq (w : BitVec 32) {v : Binary64} (fv : Fin64 v) :
    Fin64 (sgV w v) ∧ val (sgV w v) = (if w.msb = true then -1 else 1) * val v := by
  have hw := w.isLt
  have hG : (w.setWidth 64 <<< 32).toNat = w.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
  have := sign_ok fv (w.setWidth 64 <<< 32) (k := if w.msb = true then 1 else 0) (by
    rw [hG, BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]; split_ifs <;> omega)
  refine ⟨this.1, this.2.trans ?_⟩
  split_ifs <;> simp

theorem absN_nat (k : BitVec 32) : (absN k).toNat = k.toInt.natAbs := by
  have := k.isLt
  unfold absN
  rw [BitVec.toInt_eq_toNat_cond, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  split_ifs with a b b
  · omega
  · omega
  · omega
  · rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]; omega

private theorem odd_msb (k : BitVec 32) : (k <<< 31).msb = decide (k.toNat % 2 = 1) := by
  have := k.isLt
  rw [BitVec.msb_eq_decide, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, decide_eq_decide]; omega

private theorem int_msb (k : BitVec 32) : k.msb = decide (k.toInt < 0) := by
  have := k.isLt
  rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, decide_eq_decide]; split_ifs <;> omega

private theorem par (k : BitVec 32) : (-1 : ℝ) ^ k.toInt.natAbs = if k.toNat % 2 = 1 then -1 else 1 := by
  have hk := k.isLt
  have e : k.toInt.natAbs % 2 = k.toNat % 2 := by rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  split_ifs with h
  · exact (Nat.odd_iff.2 (e.trans h)).neg_one_pow
  · exact (Nat.even_iff.2 (by omega)).neg_one_pow

/-- The sign of the order alone. -/
theorem sg_msb (k : BitVec 32) : sg k.toInt = if (k &&& (k <<< 31)).msb = true then -1 else 1 := by
  have e : ((k &&& (k <<< 31)).msb = true) = (k.toInt < 0 ∧ k.toNat % 2 = 1) := by
    rw [BitVec.msb_and, odd_msb, int_msb k, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [e, sg, par]
  split_ifs with a b c c <;> first | rfl | (exfalso; tauto)

/-- With the sign of `x`, that of `J_n`. -/
theorem sg_xor (k u : BitVec 32) : (if ((u ^^^ k) &&& (k <<< 31)).msb = true then -1 else 1 : ℝ) =
    (if u.msb = true then (-1) ^ k.toInt.natAbs else 1) * sg k.toInt := by
  have e : (((u ^^^ k) &&& (k <<< 31)).msb = true) = ((u.msb ^^ decide (k.toInt < 0)) = true ∧ k.toNat % 2 = 1) := by
    rw [BitVec.msb_and, BitVec.msb_xor, odd_msb, int_msb k, Bool.and_eq_true, decide_eq_true_eq]
  simp only [e, sg, par]
  by_cases a : k.toInt < 0 <;> by_cases b : k.toNat % 2 = 1 <;> cases u.msb <;> simp [a, b]

/-! ## The orders from 2 on -/

/-- A binary32 and its magnitude. -/
private theorem xs_of {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|) :
    Xs a ∧ 1 / 2 ^ 150 ≤ val a := by
  obtain ⟨m, e, hv, hm, he⟩ := F32.onGrid_val hx
  have p : 0 < val a := by rw [va]; exact abs_pos.2 h0
  have hl := F32.abs_val_le_posMax hx
  have g : F32.OnGrid (val a) := by
    rw [va]
    rcases abs_choice (F32.val x) with c | c <;> rw [c]
    · exact F32.onGrid_val hx
    · rw [← F32.val_neg hx]; exact F32.onGrid_val (F32.neg_fin hx)
  refine ⟨⟨fa, g, p, ?_⟩, ?_⟩
  · rw [va]; refine hl.trans ?_
    rw [F32.posMax_eq]; norm_num
  · have e0 : (0 : ℝ) < 2 ^ e := by positivity
    have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : m ≠ 0 := fun h => h0 (by rw [hv, h]; simp)
      exact_mod_cast Int.one_le_abs this
    rw [va, hv, abs_mul, abs_of_pos e0]
    have h2 : (1 : ℝ) / 2 ^ 150 ≤ 2 ^ (-149 : ℤ) := by norm_num
    exact h2.trans ((zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left e0.le m1))

private theorem widen {e F D c : ℝ} (hc : c ≤ 1 / 2 ^ 26) (h : e ≤ c * (|F| + 2 * |D|)) : e ≤ 1 / 2 ^ 26 * |F| + 1 / 2 ^ 25 * |D| := by
  have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ |F| + 2 * |D|)
  linarith only [h, this]

theorem midJ_near (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|)
    {N : BitVec 32} (n2 : 2 ≤ N.toNat) :
    Nrc (midV fma false a (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) N) (jR N.toNat (val a)) |dN (jR 0) (jR 1) N.toNat (val a)| := by
  obtain ⟨X, x150⟩ := xs_of hx h0 fa va
  rw [← sN_jR _ X.p]
  simp only [midV, Bool.false_eq_true, ite_false]
  split_ifs with h1 h2 h3
  · obtain ⟨f, e⟩ := oscJ_spec fma X hx va.symm n2 h1
    exact ⟨f, .inl (widen (by norm_num) e)⟩
  · have h1' := Bool.eq_false_iff.2 h1
    have n15 : N.toNat ≤ 15 := by rw [show (16#32).toNat = 16 from rfl] at h2; omega
    obtain ⟨f, e⟩ := rowJ_spec fma n2 n15 (i := N - 2#32) (by rw [BitVec.toNat_sub, show (2#32).toNat = 2 from rfl]; omega) X.f X.g X.p
      ((tst_false X (by omega) h1').1 n15)
    rw [← sN_jR _ X.p] at e
    refine ⟨f, ?_⟩
    set F := sN (jR 0) (jR 1) N.toNat (val a)
    set D := |dN (jR 0) (jR 1) N.toNat (val a)|
    have F0 := abs_nonneg F
    have D0 : 0 ≤ D := abs_nonneg _
    have k : (1 : ℝ) / 2 ^ 180 = 1 / 2 ^ 153 / 2 ^ 27 := by norm_num
    rw [k] at e
    rcases le_total (1 / 2 ^ 153) (|F| + D) with c | c
    · refine .inl ?_
      have := mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 27)
      norm_num at e this ⊢; linarith only [e, this, D0, F0]
    · refine .inr (.inl ⟨f, .inl ?_⟩)
      have m := mul_le_mul_of_nonneg_left c (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 27)
      have t : (1 : ℝ) / 2 ^ 27 * (1 / 2 ^ 153) + 1 / 2 ^ 153 / 2 ^ 27 ≤ 1 / 2 ^ 152 := by norm_num
      have : 0 ≤ 1 / 2 ^ 26 * |F| := by positivity
      linarith only [e, m, t, this]
  · have n16 : 16 ≤ N.toNat := by rw [show (16#32).toNat = 16 from rfl] at h2; omega
    obtain ⟨f, e | ⟨e1, e2⟩⟩ := expJ_spec fma X n16 h3
    · exact ⟨f, .inl (widen le_rfl e)⟩
    · refine ⟨f, .inr (.inl ⟨f, .inl ?_⟩)⟩
      set F := sN (jR 0) (jR 1) N.toNat (val a)
      have := abs_sub (val (expF fma false a (nF N) (nF N * nF N) (s2F a (nF N)))) F
      have t : (1 : ℝ) / 2 ^ 200 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 152 := by norm_num
      have : 0 ≤ 1 / 2 ^ 26 * |F| := by positivity
      linarith only [e1, e2, t, this, ‹|val (expF fma false a (nF N) (nF N * nF N) (s2F a (nF N))) - F| ≤ _›]
  · have n16 : 16 ≤ N.toNat := by rw [show (16#32).toNat = 16 from rfl] at h2; omega
    obtain ⟨f, e⟩ := trnJ_spec fma X n16 (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h3)
    exact ⟨f, .inl (widen (by norm_num) e)⟩

theorem midY_near (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|)
    {N : BitVec 32} (n2 : 2 ≤ N.toNat) :
    Nrc (midV fma true a (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) N) (yR N.toNat (val a)) |dN (yR 0) (yR 1) N.toNat (val a)| := by
  obtain ⟨X, x150⟩ := xs_of hx h0 fa va
  rw [← sN_yR _ X.p]
  simp only [midV, ite_true]
  split_ifs with h1 h2 h3
  · obtain ⟨f, e⟩ := oscY_spec fma X hx va.symm n2 h1
    exact ⟨f, .inl (widen (by norm_num) e)⟩
  · have h1' := Bool.eq_false_iff.2 h1
    have n15 : N.toNat ≤ 15 := by rw [show (16#32).toNat = 16 from rfl] at h2; omega
    obtain ⟨f, e | ⟨e1, e2⟩⟩ := rowY_spec fma n2 n15 (i := N - 2#32) (by rw [BitVec.toNat_sub, show (2#32).toNat = 2 from rfl]; omega) X.f X.g
      x150 ((tst_false X (by omega) h1').1 n15)
    · rw [← sN_yR _ X.p] at e
      refine ⟨f, .inl (e.trans ?_)⟩
      have F0 := abs_nonneg (sN (yR 0) (yR 1) N.toNat (val a))
      have D0 := abs_nonneg (dN (yR 0) (yR 1) N.toNat (val a))
      norm_num; linarith only [F0, D0]
    · rw [← sN_yR _ X.p] at e2
      exact ⟨f, .inr (.inr ⟨e1, e2⟩)⟩
  · have n16 : 16 ≤ N.toNat := by rw [show (16#32).toNat = 16 from rfl] at h2; omega
    obtain ⟨f, e | ⟨e1, e2⟩⟩ := expY_spec fma X n16 h3
    · exact ⟨f, .inl (widen le_rfl e)⟩
    · exact ⟨f, .inr (.inr ⟨e1.trans (by norm_num), e2.trans (by norm_num)⟩)⟩
  · have n16 : 16 ≤ N.toNat := by rw [show (16#32).toNat = 16 from rfl] at h2; omega
    obtain ⟨f, e⟩ := trnY_spec fma X n16 (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h3)
    exact ⟨f, .inl (widen (by norm_num) e)⟩

/-! ## Every order -/

theorem jnV_near (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) {a : Binary64} (fa : Fin64 a) (va : val a = |F32.val x|)
    (N : BitVec 32) :
    Nrc (jnV fma a (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) N) (jR N.toNat (val a)) |dN (jR 0) (jR 1) N.toNat (val a)| := by
  unfold jnV
  rw [show (2#32).toNat = 2 from rfl]
  split_ifs with h1 h2
  · have h := valJ_near fma (by norm_num) good_j0 hx rfl fa va
    rw [h2, show (0#32).toNat = 0 from rfl, va]; exact ⟨h.1, .inr (.inl h)⟩
  · have h := valJ_near fma (by norm_num) good_j1 hx rfl fa va
    have : N.toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq h)
    rw [show N.toNat = 1 by omega, va]; exact ⟨h.1, .inr (.inl h)⟩
  · exact midJ_near fma hx h0 fa va (by omega)

theorem ynV_near (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) (N : BitVec 32) :
    Nrc (ynV fma (extF x) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) N) (yR N.toNat (F32.val x))
      |dN (yR 0) (yR 1) N.toNat (F32.val x)| := by
  obtain ⟨fa, va⟩ := ext_spec hx
  unfold ynV
  rw [show (2#32).toNat = 2 from rfl]
  split_ifs with h1 h2
  · have h := valY_near fma (by norm_num) good_y0 hx hp
    rw [h2, show (0#32).toNat = 0 from rfl]; exact ⟨h.1, .inr (.inl h)⟩
  · have h := valY_near fma (by norm_num) good_y1 hx hp
    have : N.toNat ≠ 0 := fun h => h2 (BitVec.eq_of_toNat_eq h)
    rw [show N.toNat = 1 by omega]; exact ⟨h.1, .inr (.inl h)⟩
  · have := midY_near fma hx hp.ne' fa (by rw [va, abs_of_pos hp]) (N := N) (by omega)
    rwa [va] at this

/-! ## The promises -/

private theorem word32 (x : Binary32) : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
  have := F32.bits32_lt x
  rw [BitVec.toNat_ofNat]; omega

private theorem word_eq {x : Binary32} {w : ℕ} (h : ExecFloat.Binary.toNatBits x = w) : x = ExecFloat.Binary.ofNatBits w := by
  rw [← h]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm

private theorem ax_nat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
  F32.word_abs_toNat _ (F32.bits32_lt x)

private theorem fin_lt {x : Binary32} (hx : F32.Fin32 x) : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  have h := F32.fin_ax hx
  rwa [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at h

private theorem nan_gt {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have h := F32.nan_ax hx
  rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h; omega

private theorem c1 : (1#32).toNat = 1 := rfl
private theorem c2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
private theorem c3 : (0x7f800000#32).toNat = 0x7f800000 := rfl

theorem jnF_near (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (k : BitVec 32) :
    F32.CondClose (jnF fma x k) (jZ k.toInt (F32.val x)) |F32.val x * deriv (jZ k.toInt) (F32.val x)| 0 := by
  obtain ⟨fa, va⟩ := ext_spec (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  have h := jnV_near fma hx h0 fa va (absN k)
  rw [absN_nat, va] at h
  obtain ⟨s1, s2, -, s4⟩ := F32.val_word_sign x hx
  have hw := F32.bits32_lt x
  have hf := fin_lt hx
  have h0' : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => h0 (s4 h)
  unfold jnF
  dsimp only
  rw [ite_eq_left (by rw [BitVec.toNat_sub, ax_nat, c1, c2]; omega)]
  obtain ⟨fu, vu⟩ := sgV_eq ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ k) &&& (k <<< 31)) h.1
  have c := h.close (abs_nonneg _) fu (by split_ifs <;> simp) vu
  have X0 : 0 < |F32.val x| := abs_pos.2 h0
  have m : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).msb = decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x) := by
    rw [BitVec.msb_eq_decide, word32]
  have e1 : (if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ k) &&& (k <<< 31)).msb = true then -1 else 1 : ℝ) *
      jR k.toInt.natAbs |F32.val x| = jZ k.toInt (F32.val x) := by
    rw [sg_xor, m, mul_assoc]
    by_cases hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
    · rw [ite_eq_left (by simpa using hs), show F32.val x = -|F32.val x| by rw [abs_of_nonpos (s2 hs), neg_neg], jZ_neg, abs_neg, abs_abs, jZ]
    · rw [ite_eq_right (by simpa using hs), one_mul, abs_of_nonneg (s1 (by omega)), jZ]
  have e2 : abs (dN (jR 0) (jR 1) k.toInt.natAbs |F32.val x|) = |F32.val x * deriv (jZ k.toInt) (F32.val x)| := by
    have := deriv_jZ k.toInt X0
    have t : abs (|F32.val x| * deriv (jZ k.toInt) |F32.val x|) = |F32.val x * deriv (jZ k.toInt) (F32.val x)| := by
      rcases abs_choice (F32.val x) with c | c
      · rw [c]
      · rw [c, deriv_jZ_neg]
    rw [← t, this, abs_mul, abs_sg, one_mul]
  rw [e1, e2] at c
  exact c

theorem ynF_near (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) (k : BitVec 32) :
    F32.CondClose (ynF fma x k) (yZ k.toInt (F32.val x)) |F32.val x * deriv (yZ k.toInt) (F32.val x)| 0 := by
  have h := ynV_near fma hx hp (absN k)
  rw [absN_nat] at h
  obtain ⟨-, s2, -, s4⟩ := F32.val_word_sign x hx
  have hw := F32.bits32_lt x
  have hf := fin_lt hx
  have h0' : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => hp.ne' (s4 h)
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [s2 (by omega), hp]
  unfold ynF
  dsimp only
  rw [ite_eq_left (by rw [BitVec.toNat_sub, word32, c1, c2]; omega)]
  obtain ⟨fu, vu⟩ := sgV_eq (k &&& (k <<< 31)) h.1
  have c := h.close (abs_nonneg _) fu (by split_ifs <;> simp) vu
  rw [← sg_msb] at c
  rw [deriv_yZ _ hp, abs_mul, abs_sg, one_mul, yZ]
  exact c

/-! ### The ends -/

private theorem top_bit (w : BitVec 32) : w &&& 0x80000000#32 = if w.msb = true then 0x80000000#32 else 0#32 := by
  rw [show (0x80000000#32) = BitVec.twoPow 32 31 from rfl, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]

private theorem sg_zero (u k : BitVec 32) : (ExecFloat.Binary.ofNatBits (((u ^^^ k) &&& (k <<< 31)) &&& 0x80000000#32).toNat : Binary32) = zeroS k u.msb := by
  rw [top_bit, BitVec.msb_and, BitVec.msb_xor, odd_msb, int_msb k, zeroS]
  by_cases a : k.toInt < 0 <;> by_cases b : k.toNat % 2 = 1 <;> cases u.msb <;> simp [a, b] <;> rfl

private theorem absN_zero (k : BitVec 32) : absN k = 0#32 ↔ k = 0#32 := by
  have h := absN_nat k
  constructor
  · intro e
    rw [e, show (0#32).toNat = 0 from rfl] at h
    exact BitVec.toInt_inj.1 (by rw [show (0#32).toInt = 0 from rfl]; omega)
  · rintro rfl; rfl

theorem jnF_ends (fma : Bool) {f : Binary32 → BitVec 64 → Binary32} (hf : ∀ x (n : BitVec 32), f x (n.signExtend 64) = jnF fma x n) :
    JnEnds32 f := by
  have go : ∀ (x : Binary32) (k : BitVec 32), ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat → f x (k.signExtend 64) = ExecFloat.Binary.ofNatBits (coldJ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (absN k)
        ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) ^^^ k) &&& (k <<< 31))).toNat := by
    intro x k h; rw [hf]; unfold jnF; dsimp only; rw [ite_eq_right h]
  have inf : ∀ (x : Binary32) (k : BitVec 32), ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x7f800000 →
      f x (k.signExtend 64) = zeroS k (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).msb := by
    intro x k h
    rw [go x k (by rw [BitVec.toNat_sub, ax_nat, h, c1, c2]; norm_num), coldJ, ax_nat, h, c3, ite_eq_right (lt_irrefl _),
      ite_eq_right (fun e => ?_), sg_zero]
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_or, ax_nat, h] at this
    exact absurd (Nat.left_le_or.trans this.le) (by decide)
  have zero : ∀ (x : Binary32) (k : BitVec 32), ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 →
      f x (k.signExtend 64) = if k = 0#32 then one32 else zeroS k (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).msb := by
    intro x k h
    have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [ax_nat, h]; rfl)
    rw [go x k (by rw [e]; decide), coldJ, e, ite_eq_right (by decide), BitVec.zero_or]
    by_cases h0 : k = 0#32
    · rw [ite_eq_left h0, ite_eq_left ((absN_zero k).2 h0)]; rfl
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 ((absN_zero k).1 h))]; exact sg_zero _ _
  refine ⟨fun x n hx => ?_, fun n => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · have h := nan_gt hx
    rw [go x n (by rw [BitVec.toNat_sub, ax_nat, c1, c2]; omega), coldJ, ax_nat, c3, ite_eq_left h]
    decide
  · rw [inf _ _ (by decide +kernel)]; congr 1
  · rw [inf _ _ (by decide +kernel)]; congr 1
  · rw [zero _ _ (by decide +kernel)]; congr 1
  · rw [zero _ _ (by decide +kernel)]; congr 1

theorem ynF_ends (fma : Bool) {f : Binary32 → BitVec 64 → Binary32} (hf : ∀ x (n : BitVec 32), f x (n.signExtend 64) = ynF fma x n) :
    YnEnds32 f := by
  have go : ∀ (x : Binary32) (k : BitVec 32), ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat →
      f x (k.signExtend 64) = ExecFloat.Binary.ofNatBits (coldYn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (k &&& (k <<< 31))).toNat := by
    intro x k h; rw [hf]; unfold ynF; dsimp only; rw [ite_eq_right h]
  have nan : ∀ (x : Binary32) (k : BitVec 32), ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 → 0x7f800000 < ExecFloat.Binary.toNatBits x →
      ExecFloat.Binary.isNaN (f x (k.signExtend 64)) = true := by
    intro x k h0 h
    have hw := F32.bits32_lt x
    rw [go x k (by rw [BitVec.toNat_sub, word32, c1, c2]; omega), coldYn,
      ite_eq_right (fun e => h0 (by rw [← ax_nat, e]; rfl)),
      ite_eq_right (fun e => by have := congrArg BitVec.toNat e; rw [word32, c3] at this; omega)]
    decide
  refine ⟨fun x n hx => ?_, fun n => ⟨?_, ?_⟩, fun x n hx h0 => ?_, fun x n hx h0 => ?_⟩
  · have h := nan_gt hx
    exact nan x n (by omega) (by omega)
  · rw [go _ _ (by decide +kernel), coldYn, ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]; rfl
  · exact nan _ _ (by decide +kernel) (by decide +kernel)
  · have h := F32.word_zero hx h0
    have hw := F32.bits32_lt x
    have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [ax_nat, h]; rfl)
    rw [go x n (by rw [BitVec.toNat_sub, word32, c1, c2]; omega), coldYn, ite_eq_left e, top_bit, BitVec.msb_and, odd_msb, int_msb n]
    by_cases a : n.toInt < 0 <;> by_cases b : n.toNat % 2 = 1 <;> simp [a, b] <;> rfl
  · have hw := F32.bits32_lt x
    obtain ⟨s1, -, -, s4⟩ := F32.val_word_sign x hx
    have hsg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [s1 (by omega), h0]
    exact nan x n (fun e => h0.ne (s4 e)) (by omega)

private theorem low (n : BitVec 32) : (n.signExtend 64).setWidth 32 = n := by
  ext i hi
  have : i < 64 := by omega
  simp [BitVec.getElem_signExtend, hi, this]

theorem jn_spec (fma : Bool) (name : String) : JnSpec32 (jnFn fma name).run 0 := by
  have e : ∀ x (n : BitVec 32), (jnFn fma name).run x (n.signExtend 64) = jnF fma x n := fun x n => by rw [jnFn_run, low]
  exact ⟨fun x n hx h0 => by rw [e]; exact jnF_near fma hx h0 n, jnF_ends fma e⟩

theorem yn_spec (fma : Bool) (name : String) : YnSpec32 (ynFn fma name).run 0 := by
  have e : ∀ x (n : BitVec 32), (ynFn fma name).run x (n.signExtend 64) = ynF fma x n := fun x n => by rw [ynFn_run, low]
  exact ⟨fun x n hx hp => by rw [e]; exact ynF_near fma hx hp n, ynF_ends fma e⟩

end Mathri.Special.BesselN.F32
