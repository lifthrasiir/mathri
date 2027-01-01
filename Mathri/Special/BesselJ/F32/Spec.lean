/-
The binary32 `j0`, `j1`, `y0` and `y1` (`jFn`, `yFn`) keep their promises at one ulp, with FMA and without: the binary64 value that is
rounded is within `2^-26` relatively below 49/2 and within `3/2·2^-26` from there on, in every rounding mode (`valJM_near`, `valYM_near`).
-/
module

public import Mathri.Special.BesselJ.Spec
public import Mathri.Special.BesselJ.F32.Facts
import Mathri.Special.F32.RndClose26
import Mathri.Special.F32.RndFar
import Mathri.F64.Cvt
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.BesselI.F32 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

/-- What the data of `J_n` have to give. -/
structure GoodJ (n : ℕ) (D : Dt) : Prop where
  len : 13 * 25 ≤ D.T.length
  zero : zeroOK n D.T = true
  rows : ∀ i, 1 ≤ i → i < 25 → RowOK (jR n) D.T i (i - 1 / 2) (i + 1 / 2)
  far : FarOK false n D.W

/-- What the data of `Y_n` have to give. -/
structure GoodY (n : ℕ) (D : Dt) : Prop where
  small : yOK n D.A D.B = true
  rows : ∀ i, 0 ≤ i → i < 57 → RowOK (yR n) D.T i ((endY i).1 / 2 ^ (endY i).2.2) ((endY i).2.1 / 2 ^ (endY i).2.2)
  far : FarOK true n D.W

private theorem w24 : F32.wordAbs32 (0x41c40000#32).toNat = 49 / 2 := by
  rw [show (0x41c40000#32).toNat = 0x41c40000 from rfl]; unfold F32.wordAbs32; norm_num
private theorem wh : F32.wordAbs32 (0x3c000000#32).toNat = 1 / 128 := by
  rw [show (0x3c000000#32).toNat = 0x3c000000 from rfl]; unfold F32.wordAbs32; norm_num

/-- A comparison of words. -/
private theorem cmp {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < F32.wordAbs32 c) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → F32.wordAbs32 c ≤ |F32.val x|) := by
  have h := F32.word_cmp32 hx hc
  refine ⟨h.1, fun h' => ?_⟩
  rcases (not_lt.1 h').eq_or_lt with e | e
  · exact (h.2.1 e.symm).ge
  · exact (h.2.2 e).le

/-- The value that is rounded: near the function, more closely where that can be large. -/
def Nr (v : Binary64) (F : ℝ) : Prop :=
  Fin64 v ∧ (|val v - F| ≤ 1 / 2 ^ 26 * |F| + 1 / 2 ^ 152 ∨ |F| ≤ 1 ∧ |val v - F| ≤ 3 / 2 / 2 ^ 26 * |F| + 1 / 2 ^ 152)

theorem Nr.fin {v : Binary64} {F : ℝ} (h : Nr v F) (hF : |F| ≤ 2) :
    F32.Fin32 (rndF v) ∧ |F32.val (rndF v) - F| ≤ F32.ulp F := by
  obtain ⟨f, h⟩ := h
  refine rnd_far f hF ?_
  have := abs_nonneg F
  rcases h with h | ⟨-, h⟩ <;> norm_num at h ⊢ <;> linarith only [h, this]

theorem Nr.close {v : Binary64} {F : ℝ} (h : Nr v F) : Pow.Close32 (rndF v) F 0 := by
  obtain ⟨f, h | ⟨h1, h⟩⟩ := h
  · exact rnd_close26 f h
  · obtain ⟨a, b⟩ := rnd_far f (h1.trans (by norm_num)) h
    exact .inl ⟨a, by rw [zpow_zero, one_mul]; exact b⟩

theorem valJM_near (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodJ n D) {x : Binary32} (hx : F32.Fin32 x) {X : ℝ}
    (hX : X = |F32.val x|) {a : Binary64} (fa : Fin64 a) (va : val a = X) {r : BitVec 32}
    (hr : val a < 49 / 2 → ∃ i < 25, r.toNat = 13 * i ∧ (i : ℝ) - 1 / 2 ≤ val a ∧ val a ≤ i + 1 / 2) :
    Nr (valJM m fma D r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a) (jR n X) := by
  have hc := cmp hx (c := (0x41c40000#32).toNat) (by decide +kernel)
  rw [w24, ← hX] at hc
  have X0 : 0 ≤ X := hX ▸ abs_nonneg _
  unfold valJM
  rw [F32.word_abs_toNat _ (F32.bits32_lt x)]
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x41c40000#32).toNat
  · rw [ite_eq_left h]
    obtain ⟨i, hi, e, l, u⟩ := hr (va ▸ hc.1 h)
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · obtain ⟨f, k⟩ := zero_ok m fma hn hD.len (by norm_num) (by norm_num) e hD.zero fa (va ▸ X0) (by push_cast at u; linarith only [u])
      rw [va] at k
      refine ⟨f, .inl (k.trans ?_)⟩
      have : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 152 := by norm_num
      linarith only [this]
    · have i1 : (1 : ℝ) ≤ i := by exact_mod_cast i0
      have hg : ∃ n : ℤ, 2 ^ 24 * val a = n := by
        obtain ⟨g, hm⟩ := grid24 hx (by rw [← hX, ← va]; linarith only [l, i1])
        exact ⟨|g|, by rw [va, hX, Int.cast_abs, ← hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 24)]⟩
      obtain ⟨f, k⟩ := hD.rows i i0 hi m fma e fa l u fun _ => hg
      rw [va] at k
      exact ⟨f, .inl (k.trans (le_add_of_nonneg_right (by positivity)))⟩
  · rw [ite_eq_right h]
    obtain ⟨f, k, b⟩ := hD.far m fma hx hX (by linarith only [hc.2 h]) fa va
    exact ⟨f, .inr ⟨b, k.trans (le_add_of_nonneg_right (by positivity))⟩⟩

theorem valJ_near (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodJ n D) {x : Binary32} (hx : F32.Fin32 x) {X : ℝ}
    (hX : X = |F32.val x|) {a : Binary64} (fa : Fin64 a) (va : val a = X) :
    Nr (valJ fma D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a) (jR n X) :=
  valJM_near .nearest fma hn hD hx hX fa va (ixJ_spec fa (va ▸ hX ▸ abs_nonneg _))

/-- The sign of `x`. -/
theorem sgV_ok {x : Binary32} {v : Binary64} (fv : Fin64 v) :
    Fin64 (sgV (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) ∧
      val (sgV (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) v) =
        (if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 1 else -1) * val v := by
  have hw := F32.bits32_lt x
  set u := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  have hU : u.toNat = ExecFloat.Binary.toNatBits x := by rw [BitVec.toNat_ofNat]; omega
  have hG : (u.setWidth 64 <<< 32).toNat = ExecFloat.Binary.toNatBits x * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hU, Nat.shiftLeft_eq]; omega
  have := sign_ok fv (u.setWidth 64 <<< 32) (k := if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 1) (by
    rw [hG]; split_ifs <;> omega)
  refine ⟨this.1, this.2.trans ?_⟩
  split_ifs <;> simp

theorem jF_near (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodJ n D) {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (jF fma n D x) ∧ |F32.val (jF fma n D x) - jR n (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (jR n (F32.val x)) := by
  have hfin := F32.fin_ax hx
  obtain ⟨fa, va⟩ := ext_spec (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  have h := valJ_near fma hn hD hx rfl fa va
  have hj : jR n (F32.val x) = (if n = 0 then 1 else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 1 else -1) * jR n |F32.val x| := by
    obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (s1 hs), ite_eq_left hs]; split_ifs <;> rw [one_mul]
    · rw [abs_of_nonpos (s2 (not_lt.1 hs)), ite_eq_right hs, jR_neg hn]; split_ifs <;> ring
  have key : Nr (if n = 0 then valJ fma D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF (ExecFloat.Binary.abs x))
      else sgV (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (valJ fma D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF (ExecFloat.Binary.abs x)))) (jR n (F32.val x)) := by
    rw [hj]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, ite_eq_left h0, one_mul]; exact h
    · rw [ite_eq_right h0, ite_eq_right h0]
      obtain ⟨f, v⟩ := sgV_ok h.1
      refine ⟨f, ?_⟩
      rw [v]
      have a : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [← mul_sub, abs_mul, abs_mul, a, one_mul, one_mul]
      exact h.2
  have hb : |jR n (F32.val x)| ≤ 2 := by
    rw [hj, abs_mul]
    have a : |(if n = 0 then (1 : ℝ) else if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 1 else -1)| = 1 := by split_ifs <;> simp
    rw [a, one_mul]; exact jR_bnd hn (abs_nonneg _)
  have r := key.fin hb
  unfold jF
  dsimp only
  rw [ite_eq_left hfin, zpow_zero, one_mul]
  exact r

theorem word_eq {x : Binary32} {w : ℕ} (h : ExecFloat.Binary.toNatBits x = w) : x = ExecFloat.Binary.ofNatBits w := by
  rw [← h]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm

theorem jF_ends (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (h0 : jF fma n D F32.zero32 = if n = 0 then one32 else F32.zero32)
    (h0' : jF fma n D nzero32 = if n = 0 then one32 else nzero32) : JEnds32 n (jF fma n D) := by
  have hn' : n = 0 ∨ n = 1 := by omega
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx hz => ?_⟩
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl, F32.ax_toNat] at h
    have e := F32.word_abs_toNat _ (F32.bits32_lt x)
    unfold jF
    dsimp only
    rw [ite_eq_right (by rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega), ite_eq_right (fun h' => by
      have := congrArg BitVec.toNat h'
      rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide
  · unfold jF; dsimp only; rw [ite_eq_right (by decide +kernel)]; rcases hn' with rfl | rfl <;> decide +kernel
  · unfold jF; dsimp only; rw [ite_eq_right (by decide +kernel)]; rcases hn' with rfl | rfl <;> decide +kernel
  · have hw := F32.bits32_lt x
    have h := F32.word_zero hx hz
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [word_eq e]; exact h0
    · rw [word_eq e]; exact h0'

/-! ## `Y` -/

theorem posword {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x ≠ 0 ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  obtain ⟨-, s2, -, s4⟩ := F32.val_word_sign x hx
  have hsg : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [s2 (by omega), hp]
  have hf := F32.fin_ax hx
  rw [F32.ax_toNat, Nat.mod_eq_of_lt hsg, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
  exact ⟨hsg, fun h => hp.ne' (s4 (by rw [h, Nat.zero_mod])), hf⟩

theorem least {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) : 1 / 2 ^ 149 ≤ F32.val x := by
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  have e0 : (0 : ℝ) < 2 ^ e := by positivity
  have hm : 0 < (m : ℝ) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) e0.le; linarith only [this, hv, hp]
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (Int.cast_pos.1 hm : 0 < m)
  have h2 : (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
  rw [hv, h2]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left e0.le h1)

theorem valYM_near (m : Mode) (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodY n D) {x : Binary32} (hx : F32.Fin32 x)
    (hp : 0 < F32.val x) {a L : Binary64} (fa : Fin64 a) (va : val a = F32.val x)
    (hL : 1 / 2 ^ 149 ≤ val a → val a ≤ 1 / 2 → Fin64 L ∧ |val L - Real.log (val a)| ≤ 1 / 2 ^ 32 * |Real.log (val a)|)
    {r : BitVec 32} (hr : 1 / 128 ≤ F32.val x → F32.val x < 49 / 2 → ∃ i < 57, r.toNat = 13 * i ∧
      ((endY i).1 : ℝ) / 2 ^ (endY i).2.2 ≤ val a ∧ val a ≤ ((endY i).2.1 : ℝ) / 2 ^ (endY i).2.2) :
    Nr (valYM m fma n D L r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) a) (yR n (F32.val x)) := by
  obtain ⟨p1, p2, p3⟩ := posword hx hp
  have hX : F32.val x = |F32.val x| := (abs_of_pos hp).symm
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  have c1 := cmp hx (c := (0x3c000000#32).toNat) (by decide +kernel)
  have c2 := cmp hx (c := (0x41c40000#32).toNat) (by decide +kernel)
  rw [wh, ← hX, Nat.mod_eq_of_lt p1] at c1
  rw [w24, ← hX, Nat.mod_eq_of_lt p1] at c2
  unfold valYM
  rw [hU]
  by_cases h1 : ExecFloat.Binary.toNatBits x < (0x3c000000#32).toNat
  · rw [ite_eq_left h1]
    obtain ⟨f, k⟩ := smY_spec m fma hn hD.small fa (by rw [va]; exact least hx hp) (by rw [va]; exact (c1.1 h1).le.trans (by norm_num))
      (hL (by rw [va]; exact least hx hp) (by rw [va]; exact (c1.1 h1).le.trans (by norm_num)))
    rw [va] at k
    refine ⟨f, .inl (k.trans ?_)⟩
    have := abs_nonneg (yR n (F32.val x))
    norm_num; linarith only [this]
  · rw [ite_eq_right h1]
    by_cases h2 : ExecFloat.Binary.toNatBits x < (0x41c40000#32).toNat
    · rw [ite_eq_left h2]
      obtain ⟨i, hi, e, l, u⟩ := hr (c1.2 h1) (c2.1 h2)
      obtain ⟨f, k⟩ := hD.rows i (Nat.zero_le i) hi m fma e fa l u fun h5 => by
        obtain ⟨g, hm⟩ := grid24 hx (by rw [← hX, ← va]; exact h5)
        exact ⟨g, by rw [va]; exact hm⟩
      rw [va] at k
      exact ⟨f, .inl (k.trans (le_add_of_nonneg_right (by positivity)))⟩
    · rw [ite_eq_right h2]
      obtain ⟨f, k, b⟩ := hD.far m fma hx hX (by linarith only [c2.2 h2]) fa va
      exact ⟨f, .inr ⟨b, k.trans (le_add_of_nonneg_right (by positivity))⟩⟩

theorem valY_near (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodY n D) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    Nr (valY fma n D (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (extF x)) (yR n (F32.val x)) := by
  obtain ⟨fa, va⟩ := ext_spec hx
  exact valYM_near .nearest fma hn hD hx hp fa va (fun h0 h1 => BesselK.F32.lg_spec fma fa (le_trans (by norm_num) h0) h1)
    fun h0 h1 => ixY_spec hx h0 h1 fa va (posword hx hp).1

theorem yF_near (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodY n D) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x) :
    Pow.Close32 (yF fma n D x) (yR n (F32.val x)) 0 := by
  obtain ⟨p1, p2, p3⟩ := posword hx hp
  have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; omega
  unfold yF
  dsimp only
  rw [ite_eq_left (by
    rw [BitVec.toNat_sub, hU, show (1#32).toNat = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]; omega)]
  exact (valY_near fma hn hD hx hp).close

/-- The ends of a program that gives `coldY` there. -/
theorem cold_yEnds {f : Binary32 → Binary32}
    (go : ∀ x : Binary32, ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) - 1#32).toNat < (0x7f7fffff#32).toNat →
      f x = ExecFloat.Binary.ofNatBits (coldY (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).toNat) : YEnds32 f := by
  have e1 : (1#32).toNat = 1 := rfl
  have e2 : (0x7f7fffff#32).toNat = 0x7f7fffff := rfl
  have nan : ∀ x : Binary32, (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat ≠ 0 →
      0x7f800000 < ExecFloat.Binary.toNatBits x → ExecFloat.Binary.isNaN (f x) = true := by
    intro x h0 h
    have hw := F32.bits32_lt x
    have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; omega
    rw [go x (by rw [BitVec.toNat_sub, hU, e1, e2]; omega), coldY, ite_eq_right (fun e => h0 (by rw [e]; rfl)),
      ite_eq_right (fun e => by
        have := congrArg BitVec.toNat e
        rw [hU, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    refine nan x (fun e => h (by rw [show F32.wordOf x &&& 0x7fffffff#32 = _ from rfl, e]; norm_num)) ?_
    rw [F32.ax_toNat] at h
    omega
  · rw [go _ (by decide +kernel)]; decide +kernel
  · exact nan _ (by decide +kernel) (by decide +kernel)
  · have h := F32.word_zero hx h0
    have hw := F32.bits32_lt x
    have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
      BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, h]; rfl)
    have hU : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat]; omega
    rw [go x (by rw [BitVec.toNat_sub, hU, e1, e2]; omega), coldY, ite_eq_left hz]; rfl
  · have hw := F32.bits32_lt x
    obtain ⟨s1, -, -, s4⟩ := F32.val_word_sign x hx
    have hsg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [s1 (by omega), h0]
    refine nan x (fun e => ?_) (by omega)
    rw [F32.word_abs_toNat _ hw] at e
    exact h0.ne (s4 e)

theorem yF_ends (fma : Bool) (n : ℕ) (D : Dt) : YEnds32 (yF fma n D) :=
  cold_yEnds fun x h => by unfold yF; dsimp only; rw [ite_eq_right h]

/-! ## The promises -/

theorem j_spec (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodJ n D) (h0 : jF fma n D F32.zero32 = if n = 0 then one32 else F32.zero32)
    (h0' : jF fma n D nzero32 = if n = 0 then one32 else nzero32) (name : String) : JSpec32 n (jFn fma n D name).run 0 := by
  rw [show (jFn fma n D name).run = jF fma n D from funext (jFn_run fma n D name)]
  exact ⟨fun x hx => jF_near fma hn hD hx, jF_ends fma hn h0 h0'⟩

theorem y_spec (fma : Bool) {n : ℕ} (hn : n ≤ 1) {D : Dt} (hD : GoodY n D) (name : String) : YSpec32 n (yFn fma n D name).run 0 := by
  rw [show (yFn fma n D name).run = yF fma n D from funext (yFn_run fma n D name)]
  exact ⟨fun x hx hp => yF_near fma hn hD hx hp, yF_ends fma n D⟩

end Mathri.Special.BesselJ.F32
