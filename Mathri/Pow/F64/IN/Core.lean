/-
The core of the interval binary64 powers: for positive finite `x = |x|` and finite `y ≠ 0`, its word
encloses `x^y` strictly (`pcMagInW_in`, `Mathri.Pow.InN64`), for an accurate path that encloses
`x^y` on its domain (`PcAcInOK`).

* `|y| ≥ 2^64`: `[1, 1]` for `x = 1`, else `[largest finite, +∞]` or `[0, 2^-1074]` (`pd_big`);
* `|y| < 2^-70`: `[1, 1]`, `[1, 1⁺]` or `[1⁻, 1]` (`pcOneIn_in`);
* `th ≥ 1025`, `th ≤ -1076`: `[largest finite, +∞]`, `[0, 2^-1074]`;
* `-1021 < th < 1023` and the test passes: the fast word (`pcFastIn_gen`);
* otherwise the accurate path.

The part from `th`, `tl` on (`pcBodyIn_in`) takes any `th`, `tl` near the exponent: `pown`'s too.
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.Pow.F64.IN.AccCall
import Mathri.Pow.F64.IN.Fast
import Mathri.Pow.F64.CR.Core
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.P0.Spec
import Mathri.Exp2.F64.Spec
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## Values -/

set_option maxRecDepth 100000 in
theorem one_words :
    (Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1) ∧
    val (ExecFloat.Binary.ofNatBits (0x3ff0000000000000 + 1) : Binary64) = 1 + 1 / 2 ^ 52 ∧
    val (ExecFloat.Binary.ofNatBits 0x3fefffffffffffff : Binary64) = 1 - 1 / 2 ^ 53 := by
  have h1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have h2 := of_decodes (w := 0x3ff0000000000000 + 1) (q := 1 + 1 / 2 ^ 52) (by decide +kernel)
  have h3 := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, by rw [h2.2]; push_cast; ring, by rw [h3.2]; push_cast; ring⟩

/-- The word of a positive finite `x` against that of `1`. -/
private theorem ax_one {ax : BitVec 64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (ax = 0x3ff0000000000000#64 ↔ val (ofW64 ax) = 1) ∧
      (ax.toNat < 0x3ff0000000000000 ↔ val (ofW64 ax) < 1) ∧
      (0x3ff0000000000000 < ax.toNat ↔ 1 < val (ofW64 ax)) := by
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  obtain ⟨w1, w2, w3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
  have h2 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
  rw [hxw, Nat.mod_eq_of_lt hax63, h2, abs_of_pos hpos] at w1 w2 w3
  have e1 : ax = 0x3ff0000000000000#64 ↔ ax.toNat = 0x3ff0000000000000 :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rcases lt_trichotomy ax.toNat 0x3ff0000000000000 with h | h | h
  · have := w1 h
    exact ⟨by rw [e1]; constructor <;> intro <;> [omega; linarith only [this, ‹val (ofW64 ax) = 1›]],
      ⟨fun _ => this, fun _ => h⟩, ⟨fun h' => absurd h' (by omega), fun h' => by linarith only [this, h']⟩⟩
  · have := w2 h
    exact ⟨⟨fun _ => this, fun _ => e1.2 h⟩, ⟨fun h' => absurd h' (by omega), fun h' => by linarith only [this, h']⟩,
      ⟨fun h' => absurd h' (by omega), fun h' => by linarith only [this, h']⟩⟩
  · have := w3 h
    exact ⟨by rw [e1]; constructor <;> intro <;> [omega; linarith only [this, ‹val (ofW64 ax) = 1›]],
      ⟨fun h' => absurd h' (by omega), fun h' => by linarith only [this, h']⟩, ⟨fun _ => this, fun _ => h⟩⟩

/-- The sign of a nonzero finite `y` from its word. -/
private theorem y_sign {y : Binary64} (fy : Fin64 y) (hy0 : val y ≠ 0) :
    ((word64 y).toNat < 2 ^ 63 ↔ 0 < val y) := by
  rw [ux_toNatD]
  obtain ⟨s0, s1, -, -⟩ := val_word_sign y fy
  constructor
  · intro h; exact lt_of_le_of_ne (s0 h) hy0.symm
  · intro h; by_contra h'; push Not at h'; linarith only [s1 h', h]

/-! ## Near one -/

/-- `|y| < 2^-70` from `be(y) < 953`. -/
private theorem pc_tiny_y' {y : Binary64} (fy : Fin64 y)
    (h : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 953) : |val y| < 1 / 2 ^ 70 := by
  have hw : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 953 * 2 ^ 52 := by
    rw [show (2 : ℕ) ^ 63 = 2 ^ 52 * 2048 by norm_num, Nat.mod_mul]
    have h1 : ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by positivity)
    have h2 : 2 ^ 52 * (ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048) ≤ 2 ^ 52 * 952 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 := (word_cmp fy (c := 953 * 2 ^ 52) (by norm_num)).1 hw
  have h2 : wordAbs (953 * 2 ^ 52) = 1 / 2 ^ 70 := by unfold wordAbs; norm_num
  rwa [h2] at h1

set_option maxRecDepth 100000 in
/-- **The ends near `1`** for `0 < |y| < 2^-70`. -/
theorem pcOneIn_in {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax))
    (fy : Fin64 y) (hy0 : val y ≠ 0) (h : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 953) :
    InN64 (pcOneInW ax y).toNat (val (ofW64 ax) ^ val y) := by
  obtain ⟨⟨f1, v1⟩, v1p, v1m⟩ := one_words
  obtain ⟨a1, -, a3⟩ := ax_one hx hpos
  unfold pcOneInW
  by_cases he : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true he)]
    have := inN_exact (L := 0x3ff0000000000000) (by norm_num) (v := val (ofW64 ax) ^ val y)
      (by rw [a1.1 he, Real.one_rpow, v1])
    exact this
  rw [ite_eq_right (by simpa using he)]
  have hne : val (ofW64 ax) ≠ 1 := fun h' => he (a1.2 h')
  -- `z = y·log2 x`, `0 < |z| < 2^-56`
  have hy := pc_tiny_y' fy h
  have hL := Mathri.Log2.abs_logb2_le64 hx hpos
  rw [pd_rpow hpos]
  set z := val y * Real.logb 2 (val (ofW64 ax)) with hz
  have hX : |z| < 1 / 2 ^ 56 := by
    rw [hz, abs_mul]
    have := mul_le_mul hy.le hL (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨t1, t2⟩ := abs_le.1 (two_rpow_tiny hX)
  have hl0 : Real.logb 2 (val (ofW64 ax)) ≠ 0 := by
    intro h0
    rcases Real.logb_eq_zero.1 h0 with h' | h' | h' | h' | h' | h' <;> norm_num at h' <;>
      first | exact hne h' | linarith only [hpos, h']
  have dA : decide ((0x3ff0000000000000#64).toNat < ax.toNat) = decide (1 < val (ofW64 ax)) :=
    decide_eq_decide.2 a3
  have dY : decide ((word64 y).toNat < (0x8000000000000000#64).toNat) = decide (0 < val y) :=
    decide_eq_decide.2 (y_sign fy hy0)
  rw [dA, dY]
  have hlp : 0 < Real.logb 2 (val (ofW64 ax)) ↔ 1 < val (ofW64 ax) :=
    Real.logb_pos_iff (by norm_num) hpos
  by_cases hc : (1 < val (ofW64 ax) ↔ 0 < val y)
  · have e : decide ((if decide (1 < val (ofW64 ax)) then 1#64 else 0#64) =
        (if decide (0 < val y) then 1#64 else 0#64)) = true := by
      by_cases ha : 1 < val (ofW64 ax)
      · simp [ha, hc.1 ha]
      · have : ¬ 0 < val y := fun h => ha (hc.2 h)
        simp [ha, this]
    rw [ite_eq_left e]
    have hz0 : 0 < z := by
      rw [hz]
      by_cases ha : 1 < val (ofW64 ax)
      · exact mul_pos (hc.1 ha) (hlp.2 ha)
      · have hyn : val y < 0 := lt_of_le_of_ne (not_lt.1 fun h => ha (hc.2 h)) hy0
        have hln : Real.logb 2 (val (ofW64 ax)) < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h => ha (hlp.1 h)) hl0
        exact mul_pos_of_neg_of_neg hyn hln
    have hg : 1 < (2 : ℝ) ^ z := Real.one_lt_rpow (by norm_num) hz0
    exact inN_step (L := 0x3ff0000000000000) (by norm_num) (by rw [v1]; exact hg)
      (.inr (by rw [v1p]; linarith only [t2]))
  · have e : decide ((if decide (1 < val (ofW64 ax)) then 1#64 else 0#64) =
        (if decide (0 < val y) then 1#64 else 0#64)) = false := by
      by_cases ha : 1 < val (ofW64 ax)
      · have : ¬ 0 < val y := fun h => hc ⟨fun _ => h, fun _ => ha⟩
        simp [ha, this]
      · have : 0 < val y := by
          by_contra h; exact hc ⟨fun h' => absurd h' ha, fun h' => absurd h' h⟩
        simp [ha, this]
    rw [ite_eq_right (by rw [e]; decide)]
    have hz0 : z < 0 := by
      rw [hz]
      by_cases ha : 1 < val (ofW64 ax)
      · have hyn : val y < 0 := lt_of_le_of_ne (not_lt.1 fun h => hc ⟨fun _ => h, fun _ => ha⟩) hy0
        exact mul_neg_of_neg_of_pos hyn (hlp.2 ha)
      · have hyp : 0 < val y := by
          by_contra h; exact hc ⟨fun h' => absurd h' ha, fun h' => absurd h' h⟩
        have hln : Real.logb 2 (val (ofW64 ax)) < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h => ha (hlp.1 h)) hl0
        exact mul_neg_of_pos_of_neg hyp hln
    have hg : (2 : ℝ) ^ z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hz0
    exact inN_step (L := 0x3fefffffffffffff) (by norm_num) (by rw [v1m]; linarith only [t1])
      (.inr (by rw [show (0x3fefffffffffffff : ℕ) + 1 = 0x3ff0000000000000 by norm_num, v1]; exact hg))

/-! ## From `th`, `tl` on -/

private theorem pc_X_near' {th X : ℝ} (h : |X - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90) :
    th - |th| / 2 ^ 40 - 1 / 2 ^ 90 ≤ X ∧ X ≤ th + |th| / 2 ^ 40 + 1 / 2 ^ 90 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith only [h1, h2]

set_option maxRecDepth 100000 in
/-- **The core encloses `2^X` from `th`, `tl` on**: for `th` within `2^-40·|th| + 2^-90` of the
exponent `X`, and where `|th| ≤ 1023`, `tl` with the fast path's bounds; for an accurate path that
encloses `2^X` on `-1076 < th < 1025` where it does not fail (`acF = false`), unless the steps
fail. -/
theorem pcBodyIn_in {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {th tl : Binary64}
    {X : ℝ} {acW : BitVec 64} {acF : Bool} (fth : Fin64 th)
    (hcr : |X - val th| ≤ 1 / 2 ^ 40 * |val th| + 1 / 2 ^ 90)
    (ht : |val th| ≤ 1023 → Fin64 tl ∧ |val tl| ≤ 4208 / 2 ^ 53 ∧
      |val th + val tl - X| ≤ 37 / 2 ^ 69 * |X| + 1 / 2 ^ 80)
    (hacc : -1076 < val th → val th < 1025 → acF = false → InN64 acW.toNat ((2 : ℝ) ^ X))
    (hf : pcBodyInFails nf E acF th tl = false) :
    InN64 (pcBodyInW nf E acW th tl).toNat ((2 : ℝ) ^ X) := by
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, ⟨fc, vc⟩, ⟨fd, vd⟩⟩ := pcConst_spec
  obtain ⟨n1, n2⟩ := pc_X_near' hcr
  unfold pcBodyInW
  unfold pcBodyInFails at hf
  by_cases c1 : val th < 1025
  · rw [ite_eq_left ((lt_dec fth fa).2 (by rw [va]; exact c1))] at hf ⊢
    by_cases c2 : -1076 < val th
    · rw [ite_eq_left ((lt_dec fb fth).2 (by rw [vb]; exact c2))] at hf ⊢
      by_cases c3 : -1021 < val th
      · rw [ite_eq_left ((lt_dec fc fth).2 (by rw [vc]; exact c3))] at hf ⊢
        by_cases c4 : val th < 1023
        · rw [ite_eq_left ((lt_dec fth fd).2 (by rw [vd]; exact c4))] at hf ⊢
          have hth : |val th| ≤ 1023 := abs_le.2 ⟨by linarith only [c3], c4.le⟩
          obtain ⟨ftl, htl, het⟩ := ht hth
          have hX : |X| ≤ 1024 := by
            have h1 : 1 / 2 ^ 40 * |val th| ≤ 1 / 2 ^ 40 * 1023 :=
              mul_le_mul_of_nonneg_left hth (by norm_num)
            have := abs_sub_abs_le_abs_sub X (val th)
            linarith only [this, hcr, h1, hth]
          have hthX : |X - val th| ≤ 1 / 2 ^ 39 := by
            have h1 : 37 / 2 ^ 69 * |X| ≤ 37 / 2 ^ 69 * 1024 := mul_le_mul_of_nonneg_left hX (by norm_num)
            have h2 : |X - val th| ≤ |val tl| + |val th + val tl - X| := by
              have := abs_add_le (val tl) (-(val th + val tl - X))
              rw [abs_neg] at this
              have e : val tl + -(val th + val tl - X) = X - val th := by ring
              rwa [e] at this
            linarith only [h1, h2, htl, het]
          unfold pcFastInW
          simp only at hf ⊢
          by_cases hT : (pdEK nf E th).1 * pcWid nf th <
              absF ((pdEK nf E th).1 - ((pdEK nf E th).1 + pdFl nf E th tl) + pdFl nf E th tl)
          · rw [ite_eq_left (decide_eq_true hT)]
            exact pcFastIn_gen hE fth ftl c3.le c4.le hthX htl het hT
          · rw [ite_eq_right (by simpa using hT)] at hf ⊢
            exact hacc c2 c1 hf
        · rw [ite_eq_right (fun h => c4 (by have := (lt_dec fth fd).1 h; rwa [vd] at this))] at hf ⊢
          exact hacc c2 c1 hf
      · rw [ite_eq_right (fun h => c3 (by have := (lt_dec fc fth).1 h; rwa [vc] at this))] at hf ⊢
        exact hacc c2 c1 hf
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fb fth).1 h; rwa [vb] at this))]
      have hth := not_lt.1 c2
      rw [abs_of_neg (by linarith only [hth])] at n2
      have hX : X ≤ ((-1075 : ℤ) : ℝ) := by push_cast; linarith only [n2, hth]
      have h1 := Mathri.Real.two_rpow_le hX
      rw [Mathri.Real.two_rpow_int] at h1
      have h2 : (2 : ℝ) ^ (-1075 : ℤ) < 2 ^ (-1074 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      exact inN_zero (Mathri.Real.two_rpow_pos X) (h1.trans_lt h2)
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this))]
    have hth := not_lt.1 c1
    rw [abs_of_pos (by linarith only [hth])] at n1
    have hX : ((1024 : ℤ) : ℝ) ≤ X := by push_cast; linarith only [n1, hth]
    have h1 := Mathri.Real.two_rpow_le hX
    rw [Mathri.Real.two_rpow_int] at h1
    exact inN_top (lt_of_lt_of_le (by norm_num) h1)

/-! ## The core -/

private theorem pc_weak' {X th : ℝ} (h : |X - th| ≤ 1 / 2 ^ 50 * |th| + 1 / 2 ^ 100) :
    |X - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90 := by
  have : 1 / 2 ^ 50 * |th| ≤ 1 / 2 ^ 40 * |th| := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  linarith only [h, this]

set_option maxRecDepth 100000 in
/-- **The core encloses `x^y`** on `0 < |y| < 2^64`, unless it fails. -/
theorem pcCoreInW_in {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acW : BitVec 64 → Binary64 → BitVec 64} {acF : BitVec 64 → Binary64 → Bool}
    (hAc : PcAcInOK acW acF) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (hyw : ExecFloat.Binary.toNatBits y % 2 ^ 63 < 0x43f0000000000000)
    (hf : pcCoreInFails nf L E acF ax y = false) :
    InN64 (pcCoreInW nf L E acW ax y).toNat (val (ofW64 ax) ^ val y) := by
  unfold pcCoreInFails at hf
  unfold pcCoreInW
  by_cases ht : pcTiny y = true
  · rw [ite_eq_left ht]
    exact pcOneIn_in hx hpos fy hy0 ((pcTiny_iff y).1 ht)
  rw [ite_eq_right ht] at hf ⊢
  have hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 :=
    not_lt.1 fun h => ht ((pcTiny_iff y).2 h)
  have hbe2 := be_le_1086 hyw
  have hy : |val y| ≤ 2 ^ 64 := by
    have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hyw
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rw [h2] at h1; exact h1.le
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
  have hA := hAc ax y hx hpos fy hbe1 hbe2
  rw [pd_rpow hpos] at hA ⊢
  refine pcBodyIn_in hE fth (pc_weak' hcr) (fun hth => ?_) (fun h1 h2 hF => hA ?_ hF) hf
  · obtain ⟨-, ftl, htl, het⟩ := pd_t hL hx hpos fy hy (hth.trans (by norm_num))
    exact ⟨ftl, htl.trans (by norm_num), het.trans (by norm_num)⟩
  · have h3 : |val (pdTh nf L ax y)| ≤ 1076 := abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
    obtain ⟨h4, h5⟩ := abs_le.1 hcr
    rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, h5]

set_option maxRecDepth 100000 in
/-- `y = 1`: the word of `|x|`, exact. -/
private theorem pcMagInW_one {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (hy1 : word64 y = 0x3ff0000000000000#64) :
    InN64 (ax ||| 0x8000000000000000#64).toNat (val (ofW64 ax) ^ val y) := by
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  have hfin : ax.toNat < 0x7ff0000000000000 := by
    have := (fin_iff_word64 (ofW64 ax)).1 hx
    rw [hxw] at this; omega
  have hv : val y = 1 := by
    rw [← ofW64_word64 y, hy1]; exact one_words.1.2
  have hor : (ax ||| 0x8000000000000000#64).toNat = ax.toNat + 2 ^ 63 := by
    rw [BitVec.toNat_or]
    exact Nat.or_two_pow_eq_add_of_lt hax63
  rw [hor, hv, Real.rpow_one]
  exact inN_exact hfin rfl

set_option exponentiation.threshold 3000 in
set_option maxRecDepth 100000 in
/-- **The core's word encloses `x^y`**, on `|x|` and finite `y ≠ 0`, unless it fails. -/
theorem pcMagInW_in {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {acW : BitVec 64 → Binary64 → BitVec 64} {acF : BitVec 64 → Binary64 → Bool}
    (hAc : PcAcInOK acW acF) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (hf : pcMagInFails nf L E acF ax y = false) :
    InN64 (pcMagInW nf L E acW ax y).toNat (val (ofW64 ax) ^ val y) := by
  unfold pcMagInFails at hf
  have hr0 : 0 < val (ofW64 ax) ^ val y := Real.rpow_pos_of_pos hpos _
  have hay := ax_toNatD y
  unfold pcMagInW
  by_cases hy1 : word64 y = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true hy1)]
    exact pcMagInW_one hx hpos hy1
  rw [ite_eq_right (by simp only [hy1, decide_false, Bool.false_eq_true, not_false_eq_true])]
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · rw [ite_eq_left (decide_eq_true hs)]
    rw [ite_eq_right (by simp only [hy1, decide_false, Bool.false_eq_true, not_false_eq_true]),
      ite_eq_left (decide_eq_true hs)] at hf
    rw [hay] at hs
    exact pcCoreInW_in hL hE hAc hx hpos fy hy0 hs hf
  rw [ite_eq_right (by simp only [hs, decide_false, Bool.false_eq_true, not_false_eq_true])]
  have hy : 2 ^ 64 ≤ |val y| := by
    rw [hay] at hs
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rcases Nat.lt_or_eq_of_le (not_lt.1 hs) with h | h
    · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.2 h); rw [h2] at this
      exact this.le
    · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.1 h.symm); rw [h2] at this
      exact this.ge
  obtain ⟨a1, a2, -⟩ := ax_one hx hpos
  obtain ⟨⟨-, v1⟩, -, -⟩ := one_words
  by_cases h1 : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true h1)]
    exact inN_exact (L := 0x3ff0000000000000) (by norm_num) (by rw [a1.1 h1, Real.one_rpow, v1])
  rw [ite_eq_right (by simp only [h1, decide_false, Bool.false_eq_true, not_false_eq_true])]
  have hne : val (ofW64 ax) ≠ 1 := fun h => h1 (a1.2 h)
  have hyn : (0x7fffffffffffffff < (word64 y).toNat) ↔ val y < 0 := by
    have := y_sign fy hy0
    constructor
    · intro h; exact lt_of_le_of_ne (not_lt.1 fun h' => by have := this.2 h'; omega) hy0
    · intro h; by_contra h'; have := this.1 (by omega); linarith only [this, h]
  obtain ⟨hbig1, hbig2⟩ := pd_big (onGrid_val hx) hpos hne hy
  have dA : decide (ax.toNat < (0x3ff0000000000000#64).toNat) = decide (val (ofW64 ax) < 1) :=
    decide_eq_decide.2 a2
  have dY : decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) = decide (val y < 0) :=
    decide_eq_decide.2 hyn
  rw [dA, dY]
  by_cases hc : (val (ofW64 ax) < 1 ↔ val y < 0)
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = true := by
      by_cases ha : val (ofW64 ax) < 1
      · simp [ha, hc.1 ha]
      · have : ¬ val y < 0 := fun h => ha (hc.2 h)
        simp [ha, this]
    rw [ite_eq_left e]
    refine inN_top (lt_of_lt_of_le ?_ (hbig1 hc))
    rw [show (2048 : ℝ) = ((2048 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = false := by
      by_cases ha : val (ofW64 ax) < 1
      · have : ¬ val y < 0 := fun h => hc ⟨fun _ => h, fun _ => ha⟩
        simp [ha, this]
      · have : val y < 0 := by
          by_contra h; exact hc ⟨fun h' => absurd h' ha, fun h' => absurd h' h⟩
        simp [ha, this]
    rw [ite_eq_right (by rw [e]; decide)]
    refine inN_zero hr0 (lt_of_le_of_lt (hbig2 hc) ?_)
    rw [show (-2048 : ℝ) = ((-2048 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

end Mathri.Pow
