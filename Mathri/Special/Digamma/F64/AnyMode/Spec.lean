/-
**The binary64 `digamma` in the directed modes** (`anyF_good`): `anyFn` is undecided, or keeps the promise of
`mathri_digamma_p0a`; so does a program of round-to-nearest that tries it first (`tryN_spec`).
-/
module

public import Mathri.Special.Digamma.Spec
public import Mathri.Special.Digamma.F64.AnyMode.Fn
public import Mathri.Special.Digamma.F64.AnyMode.Row
import Mathri.Special.Digamma.F64.AnyMode.Eval
import Mathri.Special.Digamma.F64.AnyMode.Main
import Mathri.Special.Digamma.F64.Parts
import Mathri.Special.F64.ShiftIdx
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A directed mode. -/
abbrev Dir (m : Mode) : Prop := m = .down ∨ m = .up ∨ m = .towardZero

/-! ## The last rounding -/

/-- Near a zero: within `2^-53`. -/
private theorem fixR_small {m : Mode} (hm : Dir m) {V v : ℝ} (h0 : 1 / 2 ^ 40 ≤ |V|) (hv : |v| ≤ 1 / 2)
    (h : |V - v| ≤ 7 / 8 / 2 ^ 55) : |fixR m V - v| ≤ 1 / 2 ^ 53 := by
  have V0 : V ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) h0)
  have Vb : |V| ≤ 1 / 2 + 7 / 8 / 2 ^ 55 := by have := abs_le_of_sub h; linarith only [this, hv]
  obtain ⟨w, hw⟩ : ∃ w, w = V * (1 - (1 / 2 ^ 54 - 1 / 2 ^ 59)) := ⟨_, rfl⟩
  have aw : |w| = |V| * (1 - (1 / 2 ^ 54 - 1 / 2 ^ 59)) := by rw [hw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - (1 / 2 ^ 54 - 1 / 2 ^ 59))]
  have d : |V - w| = |V| * (1 / 2 ^ 54 - 1 / 2 ^ 59) := by
    rw [hw, show V - V * (1 - (1 / 2 ^ 54 - 1 / 2 ^ 59)) = V * (1 / 2 ^ 54 - 1 / 2 ^ 59) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 54 - 1 / 2 ^ 59)]
  have lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 41 := by
    rw [show (1 : ℝ) / 2 ^ 41 = 2 ^ (-41 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have wl : 1 / 2 ^ 41 ≤ |w| := by rw [aw]; linarith only [h0]
  have f := fixR_faithful hm (V := V) (v := w) (lo.trans wl) (by rw [d, aw]; linarith only [h0])
  have wu : |w| < 2 ^ (-1 : ℤ) := by
    rw [aw]; norm_num
    have := mul_le_mul_of_nonneg_right Vb (show (0 : ℝ) ≤ 1 - (1 / 2 ^ 54 - 1 / 2 ^ 59) by norm_num)
    norm_num at this ⊢; linarith only [this]
  have u := ulp_le_of_lt (v := w) (E := -1) (abs_pos.1 (lt_of_lt_of_le (by positivity) wl)) (by norm_num) wu
  rw [show (2 : ℝ) ^ (-1 - 53 : ℤ) = 1 / 2 ^ 54 by norm_num] at u
  have a1 := abs_add_le (fixR m V - w) (w - v)
  have a2 := abs_add_le (w - V) (V - v)
  rw [sub_add_sub_cancel] at a1 a2
  rw [abs_sub_comm w V] at a2
  linarith only [a1, a2, f, u, h, d, Vb]

/-- The pair `H + L` of `v`, corrected. -/
private theorem fix_end {m : Mode} (hm : Dir m) {H L : Binary64} (fH : Fin64 H) (fL : Fin64 L) {v : ℝ}
    (hH : 1 / 2 ^ 30 ≤ |val H|) (hL : |val L| ≤ |val H| / 4) (hv : |v| ≤ 2 ^ 995) :
    (|val H + val L - v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |v| → Fin64 (fixDD m H L) ∧ |val (fixDD m H L) - v| ≤ ulp v) ∧
    (|v| ≤ 1 / 2 → |val H + val L - v| ≤ 7 / 8 / 2 ^ 55 → Fin64 (fixDD m H L) ∧ |val (fixDD m H L) - v| ≤ 1 / 2 ^ 53) := by
  have lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 41 := by
    rw [show (1 : ℝ) / 2 ^ 41 = 2 ^ (-41 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have l1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val H| := lo.trans (le_trans (by norm_num) hH)
  have t1 := abs_sub (val H + val L) (val L)
  rw [add_sub_cancel_right] at t1
  have VB := abs_sub_abs_le_abs_sub (val H + val L) v
  have up : (4 : ℝ) * 2 ^ 995 ≤ 2 ^ (1000 : ℤ) := by norm_num
  have one : (1 : ℝ) ≤ 2 ^ 995 := one_le_pow₀ (by norm_num)
  have v0 := abs_nonneg v
  constructor
  · intro h
    refine fixDD_faithful hm fH fL l1 (by linarith only [t1, VB, h, hL, hv, up, v0]) hL (lo.trans ?_) h
    have := abs_le_of_sub h
    linarith only [t1, this, hL, hH, v0]
  · intro h2 h
    obtain ⟨f, e⟩ := fixDD_val m fH fL l1 (by linarith only [t1, VB, h, hL, hv, up, one]) hL
    exact ⟨f, by rw [e]; exact fixR_small hm (by linarith only [t1, hL, hH]) h2 h⟩

/-! ## The words -/

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

private theorem wa1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa2 : wordAbs 0x4000000000000000 = 2 := by unfold wordAbs; norm_num
private theorem wa16 : wordAbs 0x4030000000000000 = 16 := by unfold wordAbs; norm_num
private theorem waS : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
private theorem wa52 : wordAbs 0x4330000000000000 = 2 ^ 52 := by unfold wordAbs; norm_num
private theorem wa70 : wordAbs 0x4450000000000000 = 2 ^ 70 := by unfold wordAbs; norm_num
private theorem waLo : wordAbs 0x0210000000000000 = 1 / 2 ^ 990 := by unfold wordAbs; norm_num
private theorem waLo' : wordAbs 0x21f0000000000000 = 1 / 2 ^ 480 := by unfold wordAbs; norm_num

/-- The result `y` at `x`. -/
def Good (x y : Binary64) : Prop :=
  (Fin64 x ∧ val x ≠ 0 ∧ (val x < 0 → ∀ n : ℤ, val x ≠ n) ∧ Fin64 y ∧ |val y - psi (val x)| ≤ max (ulp (psi (val x))) (2 ^ (-53 : ℤ) * amp (val x))) ∨
    (ExecFloat.Binary.isNaN y = true ∧ ((Fin64 x ∧ val x < 0 ∧ ∃ n : ℤ, val x = n) ∨ x = ninf64))

private theorem of_word {x : Binary64} {n : ℕ} (e : ExecFloat.Binary.toNatBits x = n) : x = ExecFloat.Binary.ofNatBits n := by
  rw [← e]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm

private theorem geOne_iff (x : Binary64) : geOne x = true ↔
    0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
  unfold geOne
  rw [decide_eq_true_eq, show (0x4010000000000000#64) = 0x8000000000000000#64 - 0x3ff0000000000000#64 by decide, subW (by decide), sp64_bits]
  exact Iff.rfl

/-- The main range. -/
private theorem main_good {m : Mode} (hm : Dir m) (b : Bool) {T : List (BitVec 64)} (hT : RowsAny T) {x : Binary64}
    (h : (wLo b).toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x4030000000000000 else 0x4000000000000000))
    (hn : ExecFloat.Binary.toNatBits x ≠ 0xbff0000000000000) (h7 : rowR (ad m x (if geOne x then d64 0 else d64 w3)) ≠ 0x70#32)
    (hs : ¬ ExecFloat.Binary.toNatBits (sumM m b T x).1 % 2 ^ 63 < 0x3e10000000000000) :
    Good x (fixDD m (sumM m b T x).1 (sumM m b T x).2) := by
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4030000000000000 := by
    refine h.2.trans_le ?_; split_ifs <;> norm_num
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have sg := val_word_sign x fx
  have lo : 1 / 2 ^ 990 ≤ |val x| := by
    have g := word_ge fx (c := 0x0210000000000000) (by norm_num) (not_lt.2 (le_trans (by cases b <;> decide) h.1))
    rwa [waLo] at g
  have lo' : b = false → 1 / 2 ^ 481 ≤ |val x| := by
    rintro rfl
    have g := word_ge fx (c := 0x21f0000000000000) (by norm_num) (not_lt.2 h.1)
    rw [waLo'] at g
    exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) g
  have x0 : val x ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) lo)
  by_cases hg : geOne x = true
  · obtain ⟨g1, g2⟩ := (geOne_iff x).1 hg
    have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt g2
    have xp : 0 ≤ val x := sg.1 g2
    have x1 := word_ge fx (c := 0x3ff0000000000000) (by norm_num) (by rw [hmod]; exact not_lt.2 g1)
    have x16 := (word_cmp fx (c := 0x4030000000000000) (by norm_num)).1 hlt
    rw [wa1, abs_of_nonneg xp] at x1
    rw [wa16, abs_of_nonneg xp] at x16
    rw [ite_eq_left hg] at h7
    obtain ⟨s1, s2, s3, s4, s5⟩ := sum_ge m b hT fx x1 x16 hg h7
    have sH := word_ge s1 (c := 0x3e10000000000000) (by norm_num) hs
    rw [waS] at sH
    have up : (2 : ℝ) ^ 993 ≤ 2 ^ 995 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have r := (fix_end hm s1 s2 (v := psi (val x)) sH (by linarith only [s4, sH]) (s5.trans up)).1
      (s3.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    exact .inl ⟨fx, x0, fun h => absurd h (by linarith only [xp]), r.1, r.2.trans (le_max_left _ _)⟩
  · have hg' : geOne x = false := by simpa using hg
    have x1 : -2 < val x ∧ val x < 1 := by
      by_cases s : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt s
        have a : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
          by_contra hc; exact hg ((geOne_iff x).2 ⟨not_lt.1 hc, s⟩)
        have c := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).1 (by rw [hmod]; exact a)
        rw [wa1] at c
        have := sg.1 s
        exact ⟨by linarith only [this], (abs_lt.1 c).2⟩
      · rw [ite_eq_right s] at h
        have c := (word_cmp fx (c := 0x4000000000000000) (by norm_num)).1 h.2
        rw [wa2] at c
        have := sg.2.1 (not_lt.1 s)
        exact ⟨(abs_lt.1 c).1, by linarith only [this]⟩
    have hn1 : val x ≠ -1 := by
      intro he
      have := Mathri.Special.F64.eq_of_val (y := d64 wN1) (by rw [he, wN1_spec.2]) (by rw [wN1_spec.2]; norm_num)
      rw [this] at hn
      exact hn (by decide +kernel)
    have ni : val x < 0 → ∀ n : ℤ, val x ≠ n := fun h n hv => by
      rw [hv] at h x1 hn1
      have a1 : (-2 : ℤ) < n := by exact_mod_cast x1.1
      have a2 : n < 0 := by exact_mod_cast h
      exact hn1 (by rw [show n = -1 by omega]; norm_num)
    rw [hg'] at h7
    simp only [Bool.false_eq_true, ite_false] at h7
    obtain ⟨s1, s2, s3, s4, s5⟩ := sum_lt m b hT fx x1.1 x1.2 hn1 lo lo' hg' h7
    have sH := word_ge s1 (c := 0x3e10000000000000) (by norm_num) hs
    rw [waS] at sH
    have up : (2 : ℝ) ^ 993 ≤ 2 ^ 995 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    set v := psi (val x)
    have v0 := abs_nonneg v
    have hL : |val (sumM m b T x).2| ≤ |val (sumM m b T x).1| / 4 := by
      have t1 := abs_sub (val (sumM m b T x).1 + val (sumM m b T x).2) (val (sumM m b T x).1 + val (sumM m b T x).2 - v)
      rw [sub_sub_cancel] at t1
      have t2 := abs_add_le (val (sumM m b T x).1) (val (sumM m b T x).2)
      linarith only [t1, t2, s3, s4, sH]
    obtain ⟨r1, r2⟩ := fix_end hm s1 s2 (v := v) sH hL (s5.trans up)
    rcases le_or_gt |v| (1 / 2) with hv | hv
    · have xn : val x < 0 := by
        by_contra hc
        have a := abs_le.1 psi1_near.1
        have mo := psi_mono (x := val x) (y := 1) (lt_of_le_of_ne (not_lt.1 hc) x0.symm) x1.2.le
        have := (abs_le.1 hv).1
        norm_num at a
        linarith only [a.2, mo, this]
      have r := r2 hv (s3.trans (by linarith only [hv]))
      refine .inl ⟨fx, x0, ni, r.1, r.2.trans (le_trans (le_of_eq ?_) (le_max_right _ _))⟩
      rw [amp, ite_eq_left xn]; norm_num
    · have r := r1 (s3.trans (by linarith only [hv]))
      exact .inl ⟨fx, x0, ni, r.1, r.2.trans (le_max_left _ _)⟩

private theorem serR_small {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 2 ^ 100) : |w * serR w| ≤ 1 / 2 ^ 100 := by
  have hw : |w| ≤ ((1 / 2 ^ 100 : ℚ) : ℝ) := by rw [abs_of_nonneg h0]; push_cast; exact h1
  have h := Mathri.Real.abs_pv_le hw [0, 1 / 12, -1 / 120, 1 / 252, -1 / 240, 1 / 132, -691 / 32760, 1 / 12, -3617 / 8160]
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 100 : ℚ) by decide +kernel))
  simp only [Mathri.Real.pv_cons, Mathri.Real.pv_nil] at h2
  push_cast at h2
  refine le_of_eq_of_le ?_ h2
  unfold serR; congr 1; ring

/-- The logarithm, for `x ≥ 2^70`. -/
private theorem log_good {m : Mode} (hm : Dir m) {x : Binary64} (fx : Fin64 x) (h : 2 ^ 70 ≤ val x) : Good x (logM m x) := by
  have x0 : 0 < val x := lt_of_lt_of_le (by positivity) h
  have l2 := Real.log_two_gt_d9
  have L : 97 / 2 ≤ Real.log (val x) := by
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at this; push_cast at this; linarith only [this, l2]
  have L' : Real.log (val x) ≤ 1074 := log_max fx (le_trans (by norm_num) h)
  obtain ⟨f1, f2, e1, e2, e3⟩ := Mathri.Lgamma.F64.AnyMode.NoFma.log_dd m fx
    (le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num)) h)
    (by rw [abs_of_pos (by linarith only [L])]; linarith only [L])
  have q1 : 1 / val x ≤ 1 / 2 ^ 70 := one_div_le_one_div_of_le (by positivity) h
  have q0 : 0 < 1 / val x := by positivity
  have sr := serR_small (w := 1 / val x * (1 / val x)) (by positivity) ((mul_le_mul q1 q1 q0.le (by positivity)).trans (by norm_num))
  have pb := psi_big (a := val x) (le_trans (by norm_num) h)
  generalize 1 / val x * (1 / val x) * serR (1 / val x * (1 / val x)) = Y at sr pb
  have sr' := abs_le.1 sr
  have pb' := abs_le.1 pb
  rw [abs_of_pos (show 0 < Real.log (val x) by linarith only [L])] at e2
  set l := Real.log (val x)
  set v := psi (val x)
  have vl : v ≤ 1075 ∧ 48 ≤ v := by constructor <;> linarith only [pb'.1, pb'.2, sr'.1, sr'.2, q0, q1, L, L']
  have av : |v| = v := abs_of_pos (by linarith only [vl.2])
  have e3' := abs_le.1 e3
  have H0 : 48 ≤ val (Mathri.Log.lnaH m true Mathri.Lgamma.F64.AnyMode.NoFma.P Mathri.Lgamma.F64.AnyMode.NoFma.N x) := by
    linarith only [e3'.1, L]
  have up : (1075 : ℝ) ≤ 2 ^ 995 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (show 11 ≤ 995 by norm_num))
  have r := (fix_end hm f1 f2 (v := v) (by rw [abs_of_pos (by linarith only [H0])]; linarith only [H0])
    (by rw [abs_of_pos (by linarith only [H0] : 0 < val (Mathri.Log.lnaH m true _ _ x))]; linarith only [e1, H0])
    (by rw [av]; linarith only [vl.1, up])).1 (by
      have e2' := abs_le.1 e2
      rw [av, abs_le]
      constructor <;> linarith only [e2'.1, e2'.2, pb'.1, pb'.2, sr'.1, sr'.2, q0, q1, L, L'])
  exact .inl ⟨fx, x0.ne', fun h => absurd h (by linarith only [x0]), r.1, r.2.trans (le_max_left _ _)⟩

/-- **`anyFn` in the directed modes.** -/
theorem anyF_good {m : Mode} (hm : Dir m) (b : Bool) {T : List (BitVec 64)} (hT : RowsAny T) (x : Binary64) :
    anyF m b T x = und ∨ Good x (anyF m b T x) := by
  have h64 := toNatBits_lt64 x
  have hnan : ExecFloat.Binary.isNaN nan = true := by decide +kernel
  unfold anyF
  by_cases c1 : (absW x - wLo b).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wHi - wLo b else 0x4000000000000000#64 - wLo b).toNat
  · rw [ite_eq_left c1]
    have h : (wLo b).toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x4030000000000000 else 0x4000000000000000) := by
      rw [sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at c1
      split_ifs at c1 ⊢ with s <;> rw [subW (by cases b <;> decide), sp64_absW] at c1 <;> exact c1
    by_cases c2 : bits64 x = 0xbff0000000000000#64
    · rw [ite_eq_left c2]
      have ex : x = d64 wN1 := by
        have e := congrArg BitVec.toNat c2
        rw [sp64_bits] at e
        exact of_word e
      refine .inr (.inr ⟨hnan, .inl ?_⟩)
      rw [ex]
      exact ⟨wN1_spec.1, by rw [wN1_spec.2]; norm_num, -1, by rw [wN1_spec.2]; norm_num⟩
    rw [ite_eq_right c2]
    by_cases c3 : rowR (ad m x (if geOne x then d64 0 else d64 w3)) = 0x70#32
    · rw [ite_eq_left c3]; exact .inl rfl
    rw [ite_eq_right c3]
    by_cases c4 : (absW (sumM m b T x).1).toNat < wS.toNat
    · rw [ite_eq_left c4]; exact .inl rfl
    rw [ite_eq_right c4]
    refine .inr (main_good hm b hT h (fun e => c2 ?_) c3 (by rwa [sp64_absW] at c4))
    apply BitVec.eq_of_toNat_eq
    rw [sp64_bits, e]; rfl
  rw [ite_eq_right c1]
  by_cases c2 : (bits64 x - wL).toNat < (0x7ff0000000000000#64 - wL).toNat
  · rw [ite_eq_left c2]
    rw [subW (by decide), sp64_bits] at c2
    change 0x4450000000000000 ≤ _ ∧ _ < 0x7ff0000000000000 at c2
    have hmod : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
    have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have g := word_ge fx (c := 0x4450000000000000) (by norm_num) (by omega)
    rw [wa70, abs_of_nonneg ((val_word_sign x fx).1 (by omega))] at g
    exact .inr (log_good hm fx g)
  rw [ite_eq_right c2]
  by_cases c3 : (bits64 x - 0xc330000000000000#64).toNat < (0x3cc0000000000001#64).toNat
  · rw [ite_eq_left c3]
    rw [show (0x3cc0000000000001#64) = 0xfff0000000000001#64 - 0xc330000000000000#64 by decide, subW (by decide), sp64_bits] at c3
    change 0xc330000000000000 ≤ _ ∧ _ < 0xfff0000000000001 at c3
    refine .inr (.inr ⟨hnan, ?_⟩)
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0xfff0000000000000 with k | k
    · have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
      have g := word_ge fx (c := 0x4330000000000000) (by norm_num) (by omega)
      rw [wa52] at g
      have xn := (val_word_sign x fx).2.1 (by omega)
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 52 (by norm_num at g ⊢; exact g)
      refine .inl ⟨fx, lt_of_le_of_ne xn fun e => ?_, n, by rw [hn]; norm_num⟩
      rw [e, abs_zero] at g; norm_num at g
    · right
      have e : ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by omega
      exact of_word e
  · rw [ite_eq_right c3]; exact .inl rfl

/-- **Behind `MATHRI_RM_TRYN`**: a program of round-to-nearest that tries `anyFn` first keeps its promise in every mode. -/
theorem tryN_spec {f : Fn1D} (b : Bool) {T : List (BitVec 64)} (hT : RowsAny T) (hf : Spec64 f.run 0) (m : Mode) (hm : m.InC) :
    Spec64 (Kind.runTryN .f64 f (anyFn b T) m) 0 := by
  have key : ∀ x, Kind.runTryN .f64 f (anyFn b T) m x = f.run x ∨ Good x (Kind.runTryN .f64 f (anyFn b T) m x) := by
    intro x
    have e : Kind.runTryN .f64 f (anyFn b T) m x =
        if m ≠ .nearest ∧ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((anyFn b T).runM m x)) == undW64) = false
        then (anyFn b T).runM m x else f.run x := rfl
    rw [e]
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hu⟩ := h
    have er := anyFn_runM m b T x
    rcases anyF_good (hm.resolve_left hn) b hT x with c | c
    · have c' : (anyFn b T).runM m x = und := er.trans c
      have hu' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits und) == undW64) = false := c' ▸ hu
      exact absurd hu' (by decide +kernel)
    · exact .inr (er ▸ c)
  have vz : Fin64 zero64 ∧ val zero64 = 0 := w0_spec
  have vn : Fin64 nzero64 ∧ val nzero64 = 0 := by
    have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel); push_cast at this; exact this
  have i1 : ¬ Fin64 inf64 := by decide +kernel
  have i2 : ¬ Fin64 ninf64 := by decide +kernel
  have off : ∀ {x}, (Fin64 x → val x = 0) → x ≠ ninf64 → Kind.runTryN .f64 f (anyFn b T) m x = f.run x := fun {x} h h' =>
    (key x).resolve_right fun g => g.elim (fun g => g.2.1 (h g.1)) fun g => g.2.elim (fun g => by
      have := g.2.1; rw [h g.1] at this; exact lt_irrefl _ this) h'
  have orNaN : ∀ {x}, (Fin64 x → val x < 0 ∧ ∃ n : ℤ, val x = n) → ExecFloat.Binary.isNaN (f.run x) = true →
      ExecFloat.Binary.isNaN (Kind.runTryN .f64 f (anyFn b T) m x) = true := fun {x} h h' => by
    rcases key x with e | g | g
    · rw [e]; exact h'
    · obtain ⟨hn, n, hv⟩ := h g.1
      exact absurd hv (g.2.2.1 hn n)
    · exact g.1
  obtain ⟨h1, e1, e2, e3, e4, e5, e6⟩ := hf
  refine ⟨fun x fx h0 hn => ?_, ?_, ?_, fun x fx h0 hn => orNaN (fun _ => ⟨h0, hn⟩) (e3 x fx h0 hn), ?_,
    orNaN (fun h => absurd h i2) e5, fun x hx => orNaN (fun h => absurd h (nan_not_fin hx)) (e6 x hx)⟩
  · rcases key x with e | g | g
    · rw [e]; exact h1 x fx h0 hn
    · exact .inl ⟨g.2.2.2.1, by rw [zpow_zero, one_mul]; exact g.2.2.2.2⟩
    · rcases g.2 with ⟨-, hneg, n, hv⟩ | g
      · exact absurd hv (hn hneg n)
      · exact absurd (g ▸ fx) i2
  · rw [off (fun _ => vz.2) (by decide +kernel)]; exact e1
  · rw [off (fun _ => vn.2) (by decide +kernel)]; exact e2
  · rw [off (fun h => absurd h i1) (by decide +kernel)]; exact e4

end Mathri.Special.Digamma.F64.AnyMode
