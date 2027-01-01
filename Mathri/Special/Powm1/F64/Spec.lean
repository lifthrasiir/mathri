/-
**The binary64 `powm1` within one ulp** (`powm1Fn_spec`), with no axiom: the core by the size of the exponent
(`core_spec`: `mid`, `near`, `tiny` or `far`), and the shell around it.
-/
module

public import Mathri.Special.Powm1.Spec
public import Mathri.Special.Powm1.F64.Fn
public import Mathri.Log2.F64.Kernel
public import Mathri.Exp2.F64.Kernel
import Mathri.Special.Powm1.F64.Run
import Mathri.Special.Powm1.F64.Mid
import Mathri.Special.Powm1.F64.Arg
import Mathri.Special.Powm1.F64.Tiny
import Mathri.Special.Powm1.F64.Far
import Mathri.Pow.F32.Shell
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.Word
import Mathri.Pow.F64.P0.Spec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Exp2
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

variable {nf : Bool} {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} {E : E64Words} {e1 e2 e3 e4 : ℚ}

/-- A word range that starts at `lo`. -/
theorem range_lo {w : BitVec 64} (hw : w.toNat < 2 ^ 63) :
    ((w - wLo).toNat < (wHi - wLo).toNat ↔ wLo.toNat ≤ w.toNat ∧ w.toNat < wHi.toNat) ∧
      ((w - 0#64).toNat < (wHi - 0#64).toNat ↔ w.toNat < wHi.toNat) := by
  have e1 : wLo.toNat = 0x3fc0000000000000 := rfl
  have e2 : wHi.toNat = 0x4050000000000000 := rfl
  have e3 : (wHi - wLo).toNat = 0x90000000000000 := by decide
  refine ⟨?_, by rw [BitVec.sub_zero, BitVec.sub_zero]⟩
  rw [e3, BitVec.toNat_sub, e1, e2]
  omega

/-- The words of `|th|`. -/
theorem th_word {x : Binary64} (fx : Fin64 x) :
    (absWd x).toNat < 2 ^ 63 ∧ ((absWd x).toNat < wHi.toNat → |val x| ≤ 64) ∧
      (¬ (absWd x).toNat < wHi.toNat → 64 ≤ |val x|) ∧ ((absWd x).toNat < wLo.toNat → |val x| ≤ 1 / 8) ∧
      (¬ (absWd x).toNat < wLo.toNat → 1 / 8 ≤ |val x|) ∧ ((absWd x).toNat < wTiny.toNat → |val x| ≤ 1 / 2 ^ 30) ∧
      (¬ (absWd x).toNat < wTiny.toNat → 1 / 2 ^ 30 ≤ |val x|) := by
  have a1 : wordAbs 0x4050000000000000 = 64 := by unfold wordAbs; norm_num
  have a2 : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num
  have a3 : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
  rw [absWd, ax_toNatD]
  refine ⟨Nat.mod_lt _ (by norm_num), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (word_cmp fx (c := 0x4050000000000000) (by norm_num)).1 h; rw [a1] at this; exact this.le
  · have := word_ge fx (c := 0x4050000000000000) (by norm_num) h; rwa [a1] at this
  · have := (word_cmp fx (c := 0x3fc0000000000000) (by norm_num)).1 h; rw [a2] at this; exact this.le
  · have := word_ge fx (c := 0x3fc0000000000000) (by norm_num) h; rwa [a2] at this
  · have := (word_cmp fx (c := 0x3e10000000000000) (by norm_num)).1 h; rw [a3] at this; exact this.le
  · have := word_ge fx (c := 0x3e10000000000000) (by norm_num) h; rwa [a3] at this

/-- `D < 0`. -/
private theorem D_neg {D : Binary64} (fD : Fin64 D) : D < d64 0 ↔ val D < 0 := by
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have v0' : val (d64 0) = 0 := v0.trans (by norm_num)
  rw [lt_iff fD f0, v0']

/-- **The core**, for `0 < |y| < 2^64`. -/
theorem core_spec (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {ax : BitVec 64} {y D : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hy0 : val y ≠ 0) (hy : |val y| ≤ 2 ^ 64) (fD : Fin64 D) (hD : val D = 1 ∨ val D = -1) :
    Close64 (core nf L E ax y D) (val (ofW64 ax) ^ val y + val D) 0 := by
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy (nf := nf)
  have ht := fun h => pd_t hL hx hpos fy hy h (nf := nf)
  have hts := tl_small hL hx hpos fy hy (nf := nf)
  have hfar := far_spec hL hE hx hpos fy fD hD (nf := nf)
  have htiny := tiny_spec hL hx hpos fy hy0 (nf := nf)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := th_word fth
  obtain ⟨r1, r2⟩ := range_lo w0
  have hc := abs_le.1 hcr
  unfold core
  rw [logP_eq]
  change Close64 (if decide ((absWd (pdTh nf L ax y) - (if decide (D < d64 0) then wLo else 0#64)).toNat <
      (wHi - (if decide (D < d64 0) then wLo else 0#64)).toNat) then mid nf E D (pdTh nf L ax y) (pdTl nf L ax y)
    else if decide ((absWd (pdTh nf L ax y)).toNat < wLo.toNat) then
      (if decide ((absWd (pdTh nf L ax y)).toNat < wTiny.toNat) then tiny nf L ax y
        else near nf (pdTh nf L ax y) (pdTl nf L ax y))
    else far nf L E ax y D) _ 0
  -- the middle
  have M : (absWd (pdTh nf L ax y)).toNat < wHi.toNat → (val D = -1 → ¬ (absWd (pdTh nf L ax y)).toNat < wLo.toNat) →
      Close64 (mid nf E D (pdTh nf L ax y) (pdTl nf L ax y)) (val (ofW64 ax) ^ val y + val D) 0 := by
    intro a b
    have k := w1 a
    obtain ⟨-, ftl, t1, t2⟩ := ht (k.trans (by norm_num))
    have q := abs_abs_sub_abs_le_abs_sub (val y * Real.logb 2 (val (ofW64 ax))) (val (pdTh nf L ax y))
    have q' := abs_le.1 (q.trans hcr)
    rw [pd_rpow hpos]
    exact mid_spec hE fD hD fth ftl k (t1.trans (by norm_num)) (t2.trans (by linarith only [q'.2, k]))
      (fun d => by linarith only [q'.1, w4 (b d), k])
  have q' := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans hcr)
  rcases hD with d | d
  · have nd : ¬ D < d64 0 := fun h => by have := (D_neg fD).1 h; linarith only [this, d]
    rw [ite_eq_right (fun h => nd (of_decide_eq_true h))]
    by_cases c : (absWd (pdTh nf L ax y)).toNat < wHi.toNat
    · rw [ite_eq_left (decide_eq_true (r2.2 c))]
      exact M c (fun h => by linarith only [h, d])
    · rw [ite_eq_right (fun h => c (r2.1 (of_decide_eq_true h))),
        ite_eq_right (fun h => c (lt_trans (of_decide_eq_true h) (by decide)))]
      exact hfar (fun _ => w2 c)
  · rw [ite_eq_left (decide_eq_true ((D_neg fD).2 (by linarith only [d])))]
    by_cases c : (absWd (pdTh nf L ax y)).toNat < wLo.toNat
    · rw [ite_eq_right (fun h => absurd c (not_lt.2 (r1.1 (of_decide_eq_true h)).1)), ite_eq_left (decide_eq_true c), d]
      by_cases c2 : (absWd (pdTh nf L ax y)).toNat < wTiny.toNat
      · rw [ite_eq_left (decide_eq_true c2)]
        exact htiny (by linarith only [q'.2, w5 c2])
      · rw [ite_eq_right (fun h => c2 (of_decide_eq_true h))]
        have k := w3 c
        obtain ⟨-, ftl, -, t2⟩ := ht (k.trans (by norm_num))
        rw [pd_rpow hpos]
        exact nearC_spec fth ftl (w6 c2) k (hts (w6 c2) (k.trans (by norm_num))) t2
    · by_cases c2 : (absWd (pdTh nf L ax y)).toNat < wHi.toNat
      · rw [ite_eq_left (decide_eq_true (r1.2 ⟨not_lt.1 c, c2⟩))]
        exact M c2 (fun _ => c)
      · rw [ite_eq_right (fun h => c2 (r1.1 (of_decide_eq_true h)).2), ite_eq_right (fun h => c (of_decide_eq_true h))]
        exact hfar (fun _ => w2 c2)

/-- The test of `|y| < 2^64`. -/
private theorem y64 {y : Binary64} (fy : Fin64 y) (h : (absWd y).toNat < wY64.toNat) : |val y| ≤ 2 ^ 64 := by
  have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
  rw [absWd, ax_toNatD] at h
  have := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 h
  rw [h2] at this; exact this.le

private theorem pw_spec (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {ax : BitVec 64} {y D : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hy0 : val y ≠ 0) (fD : Fin64 D) (hD : val D = 1 ∨ val D = -1) :
    Close64 (pw nf L E ax y D) (val (ofW64 ax) ^ val y + val D) 0 := by
  unfold pw
  by_cases h : (absWd y).toNat < wY64.toNat
  · rw [ite_eq_left (decide_eq_true h)]; exact core_spec hL hE hx hpos fy hy0 (y64 fy h) fD hD
  · rw [ite_eq_right (fun k => h (of_decide_eq_true k))]
    exact far_spec hL hE hx hpos fy fD hD (fun k => absurd k h)

/-! ## The shell -/

/-- `|x|` finite and nonzero, by its word. -/
private theorem abs_range (x : Binary64) :
    (absWd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔ Fin64 x ∧ val x ≠ 0 := by
  have hb : (absWd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔
      1 ≤ (absWd x).toNat ∧ (absWd x).toNat < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl,
      show (1#64).toNat = 1 from rfl]
    have := (absWd x).isLt; omega
  rw [hb, absWd, ax_toNatD]
  constructor
  · rintro ⟨h1, h2⟩
    have f : Fin64 x := fin_of_magword h2
    exact ⟨f, fun h0 => by have := word_zero f h0; omega⟩
  · rintro ⟨h1, h2⟩
    have a := word_nonzero h1 h2
    have b := word_fin h1
    exact ⟨by omega, b⟩

/-- `x > 0` finite, by its word. -/
private theorem pos_range (x : Binary64) :
    (word64 x - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔ Fin64 x ∧ 0 < val x := by
  have hb : (word64 x - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔
      1 ≤ (word64 x).toNat ∧ (word64 x).toNat < 0x7ff0000000000000 := by
    rw [BitVec.toNat_sub, show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl,
      show (1#64).toNat = 1 from rfl]
    have := (word64 x).isLt; omega
  rw [hb, ux_toNatD]
  constructor
  · rintro ⟨h1, h2⟩
    have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt (by omega)
    have f : Fin64 x := fin_of_magword (by rw [e]; exact h2)
    refine ⟨f, lt_of_le_of_ne ((val_word_sign x f).1 (by omega)) (fun h0 => ?_)⟩
    have := word_zero f h0.symm; omega
  · rintro ⟨h1, h2⟩
    have a := pos_wordD h1 h2
    have b := word_nonzero h1 h2.ne'
    have c := word_fin h1
    rw [Nat.mod_eq_of_lt a] at b c
    exact ⟨by omega, c⟩

/-- The first test: `y ≠ 0` below `2^64`. -/
private theorem y_first {y : Binary64} (h : (absWd y - 1#64).toNat < (0x43efffffffffffff#64).toNat) :
    Fin64 y ∧ val y ≠ 0 ∧ |val y| ≤ 2 ^ 64 := by
  have k := (abs_range y).1 (h.trans (by decide))
  refine ⟨k.1, k.2, y64 k.1 ?_⟩
  rw [BitVec.toNat_sub, show (0x43efffffffffffff#64).toNat = 0x43efffffffffffff from rfl,
    show (1#64).toNat = 1 from rfl] at h
  have := (absWd y).isLt
  show (absWd y).toNat < 0x43f0000000000000
  omega

private theorem ulp_neg64 (v : ℝ) : ulp (-v) = ulp v := by
  unfold ulp Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

set_option maxRecDepth 100000 in
/-- `Close64` of the negation. -/
private theorem close_neg {z : Binary64} {r : ℝ} (hr : 0 < r) (h : Close64 z r 0) : Close64 (-z) (-r) 0 := by
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨neg_fin hf, ?_⟩
    rw [val_neg hf, ulp_neg64, show -val z - -r = -(val z - r) by ring, abs_neg]; exact hb
  · refine Or.inr ⟨?_, by rwa [abs_neg, ulp_neg64]⟩
    rw [hi, infOf64, infOf64, ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith only [hr])]
    decide +kernel

/-- **`slow` within one ulp**, on the domain. -/
theorem slow_close (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    {x y : Binary64} (hd : PowDom64 x y) : Close64 (slow nf L E x y) (powm1R (val x) (val y)) 0 := by
  classical
  have hEn := powG_endsD noMag
  have p1 : Fin64 (d64 wP1) ∧ val (d64 wP1) = 1 := wOne64_spec
  have m1 : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  have hs := powR_sign hd.2.2.1 hd.2.2.2
  obtain ⟨fx, fy, hx0, hdom⟩ := hd
  have fa : Fin64 (ofW64 (absWd x)) := by rw [absWd, ofW64_ax]; exact abs_fin fx
  have va : val (ofW64 (absWd x)) = |val x| := by rw [absWd, ofW64_ax, val_abs fx]
  have pa : 0 < val (ofW64 (absWd x)) := by rw [va]; exact abs_pos.2 hx0
  have cz : val y = 0 → Close64 (cold x y) (powm1R (val x) (val y)) 0 := by
    intro hy
    unfold cold
    rw [hEn.1 x y ⟨fy, hy⟩, powm1R, hy, powR, Real.rpow_zero, sub_self]
    have : (ExecFloat.Binary.ofNatBits pw64.one : Binary64) - one64 = ofW64 0#64 := by decide +kernel
    rw [this]
    obtain ⟨f0, v0⟩ : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
    refine .inl ⟨f0, ?_⟩
    rw [v0, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (two_zpow_pos _).le (ulp64_ge_min _))
  unfold slow
  by_cases hy : val y = 0
  · rw [ite_eq_right (fun h => ((abs_range y).1 (of_decide_eq_true h)).2 hy)]; exact cz hy
  rw [ite_eq_left (decide_eq_true ((abs_range y).2 ⟨fy, hy⟩)), ite_eq_left (decide_eq_true ((abs_range x).2 ⟨fx, hx0⟩))]
  have P := fun (D : Binary64) => pw_spec (nf := nf) (D := D) hL hE fa pa fy hy
  rw [va] at P
  have even : ¬ (val x < 0 ∧ IsOddInt (val y)) →
      Close64 (pw nf L E (absWd x) y (d64 wM1)) (powm1R (val x) (val y)) 0 := by
    intro h
    rw [powm1R, hs, ite_eq_right h, one_mul, sub_eq_add_neg, ← m1.2]
    exact P _ m1.1 (.inr m1.2)
  by_cases hn : val x < 0
  · have hw : (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
      rw [ux_toNatD, show (0x7fffffffffffffff#64).toNat = 0x7fffffffffffffff from rfl]
      have := neg_wordD fx hn; omega
    rw [ite_eq_left (decide_eq_true hw)]
    have hi := hdom.resolve_left (not_lt.2 hn.le)
    have ha := ax_toNatD y
    rw [yNotIntD_eq, (isInt_valD_iff fy hy _ ha).2 hi, ite_eq_left rfl, ite_eq_right (by decide)]
    by_cases ho : IsOddInt (val y)
    · rw [ite_eq_left ((isOddInt_valD_iff fy hy _ ha).2 ho), powm1R, hs,
        ite_eq_left (show val x < 0 ∧ IsOddInt (val y) from ⟨hn, ho⟩), neg_one_mul,
        show -(|val x| ^ val y) - 1 = -(|val x| ^ val y + 1) by ring]
      have k := P _ p1.1 (.inl p1.2)
      rw [p1.2] at k
      exact close_neg (by have := Real.rpow_pos_of_pos (abs_pos.2 hx0) (val y); linarith only [this]) k
    · rw [ite_eq_right (fun h => ho ((isOddInt_valD_iff fy hy _ ha).1 h))]
      exact even (fun h => ho h.2)
  · have hw : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
      rw [ux_toNatD, show (0x7fffffffffffffff#64).toNat = 0x7fffffffffffffff from rfl]
      have := pos_wordD fx (lt_of_le_of_ne (not_lt.1 hn) hx0.symm); omega
    rw [ite_eq_right (fun h => hw (of_decide_eq_true h))]
    exact even (fun h => hn h.1)

/-- `slow` off the domain. -/
theorem slow_cold {x y : Binary64} (hd : ¬ PowDom64 x y) : slow nf L E x y = powG noMag x y - one64 := by
  unfold slow
  split_ifs with h1 h2 h3 h4 h5
  · rfl
  all_goals try rfl
  all_goals
    exfalso
    obtain ⟨fy, hy⟩ := (abs_range y).1 (of_decide_eq_true h1)
    obtain ⟨fx, hx⟩ := (abs_range x).1 (of_decide_eq_true h2)
    first
    | exact hd ⟨fx, fy, hx, .inr ((isInt_valD_iff fy hy _ (ax_toNatD y)).1 (by
        rw [yNotIntD_eq] at h4; by_contra k; rw [ite_eq_right k] at h4; exact h4 rfl))⟩
    | refine hd ⟨fx, fy, hx, .inl (lt_of_le_of_ne (not_lt.1 fun hn => h3 (decide_eq_true ?_)) hx.symm)⟩
      rw [ux_toNatD, show (0x7fffffffffffffff#64).toNat = 0x7fffffffffffffff from rfl]
      have := neg_wordD fx hn; omega

/-- **`powm1` within one ulp.** -/
theorem powm1F_spec (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4) :
    Powm1Spec64 (powm1F nf L E) 0 := by
  classical
  have hEn := powG_endsD noMag
  have m1 : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  constructor
  · intro x y hd
    have hs := powR_sign hd.2.2.1 hd.2.2.2
    have sl := slow_close (nf := nf) hL hE hd
    obtain ⟨fx, fy, hx0, hdom⟩ := hd
    unfold powm1F
    split_ifs with h1 h2
    · obtain ⟨-, hy, hy64⟩ := y_first (of_decide_eq_true h1)
      obtain ⟨-, hx⟩ := (pos_range x).1 (of_decide_eq_true h2)
      have e : ofW64 (word64 x) = x := ofW64_word64 x
      have k := core_spec (nf := nf) hL hE (ax := word64 x) (by rw [e]; exact fx) (by rw [e]; exact hx) fy hy hy64
        m1.1 (.inr m1.2)
      rw [e, m1.2] at k
      rw [powm1R, hs, ite_eq_right (fun h => absurd h.1 (not_lt.2 hx.le)), one_mul, abs_of_pos hx, sub_eq_add_neg]
      exact k
    · exact sl
    · exact sl
  · refine ⟨powG noMag, hEn, fun x y hd => ?_⟩
    have sl := slow_cold (nf := nf) (L := L) (E := E) hd
    unfold powm1F
    split_ifs with h1 h2
    · exfalso
      obtain ⟨fy, -⟩ := y_first (of_decide_eq_true h1)
      obtain ⟨fx, hx⟩ := (pos_range x).1 (of_decide_eq_true h2)
      exact hd ⟨fx, fy, hx.ne', .inl hx⟩
    · exact sl
    · exact sl

theorem powm1Fn_spec (nf : Bool) (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (hE : E64Inst E e1 e2 e3 e4)
    (name : String) : Powm1Spec64 (powm1Fn nf L E name).run 0 := by
  rw [show (powm1Fn nf L E name).run = powm1F nf L E from funext₂ (powm1Fn_run nf L E name)]
  exact powm1F_spec hL hE

end Mathri.Special.Powm1.F64
