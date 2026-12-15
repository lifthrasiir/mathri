/-
**The core of `powf_in` encloses `X^yd`** (`pwMag_inG`): on finite `X = |x| > 0` and a finite
binary64 exponent `2^-149 ≤ |yd| ≤ 2^128`, the word of `pwMag` with the tail `pwTailIn` gives the
ends of `X^yd` (`Mathri.Pow.InN`), once `X^yd` is a binary32 or far from every binary32
(`PowNear`) for `|yd| > 0x1.715476p-32`:

* `t < -151`, `E < 2^-149·(1 - 2^-30)`: `X^yd < 2^-149`, so `[0, 2^-149]` (`in_zero`);
* `t ≥ 128`, `E ≥ 2^128 - 2^103`: `X^yd > 2^128 - 2^104`, the largest finite (`in_inf`);
* `|yd| ≤ 0x1.715476p-32`: `|yd·log X| < 2^-24`, so `X^yd` lies strictly between `1` and its
  neighbour on the side of `log X·yd` (`nearOne_in`), or is `1` for `X = 1`;
* the gate passes: the ends from `E` (`gate_in`, from `pw_gate_enclX`);
* otherwise the truncating accurate path (`acc_in`, from `pfAccIn_spec`).
-/
module

public import Mathri.Pow.F32.IN.Fn
public import Mathri.Pow.F32.IN.Ends
public import Mathri.Pow.F32.Kernel
public import Mathri.Pow.F32.CR.Acc
import Mathri.Pow.F32.IN.AccSpec
import Mathri.Pow.F32.CR.Spec
import Mathri.Pow.F32.CR.Far
import Mathri.Pow.F32.Shell
import Mathri.F64.Cvt
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.Log2.F64.CR.AccSpec
import Mathri.Log2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf m63)

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-! ## Constants -/

private theorem wLo_spec : Fin64 (f64w wLo) ∧ val (f64w wLo) = 1 / 2 ^ 149 - 1 / 2 ^ 179 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w wLo = (ExecFloat.Binary.ofNatBits 0x369fffffff800000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x369fffffff800000 : Binary64) =
    0x369fffffff800000 := by decide
  rw [this]; norm_num

private theorem wOvf_spec : Fin64 (f64w wOvf) ∧ val (f64w wOvf) = 2 ^ 128 - 2 ^ 103 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w wOvf = (ExecFloat.Binary.ofNatBits 0x47effffff0000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x47effffff0000000 : Binary64) =
    0x47effffff0000000 := by decide
  rw [this]; norm_num

/-- The test on `|yd|`: below `wY1` exactly when `|yd| ≤ 0x1.715476p-32`. -/
private theorem yd_test {yd : Binary64} (hy : Fin64 yd) :
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) &&& m63).toNat < wY1.toNat →
      |val yd| ≤ 0x1715476 / 2 ^ 56) ∧
    (¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) &&& m63).toNat < wY1.toNat →
      0x1715476 / 2 ^ 56 < |val yd|) := by
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) &&& m63).toNat =
      ExecFloat.Binary.toNatBits yd % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      show m63.toNat = 2 ^ 63 - 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have ew : wY1.toNat = 0x3df7154760000000 + 1 := rfl
  have ea : wordAbs 0x3df7154760000000 = 0x1715476 / 2 ^ 56 := by unfold wordAbs; norm_num
  obtain ⟨c1, c2, c3⟩ := word_cmp hy (c := 0x3df7154760000000) (by norm_num)
  rw [e, ew, ← ea]
  refine ⟨fun h => ?_, fun h => c3 (by omega)⟩
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits yd % 2 ^ 63) 0x3df7154760000000 with h' | h'
  · exact (c1 h').le
  · exact (c2 (by omega)).le

/-! ## Words of the ends -/

private theorem val_w (w : ℕ) (q : ℚ) (h : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) = some q) :
    F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = q := (of_toRat32' h).2

/-- A word `m < 2^32` from its enclosure. -/
theorem InN.lt {m : ℕ} {v : ℝ} (h : InN m v) : m < 2 ^ 32 := by
  obtain ⟨L, H, hL, hc, -⟩ := h
  omega

/-- `[0, 2^-149]` for `0 < v < 2^-149`. -/
theorem in_zero {v : ℝ} (h0 : 0 < v) (h : v < 1 / 2 ^ 149) : InN 0 v := by
  have e0 := val_w 0 0 (by decide +kernel)
  have e1 := val_w 1 (1 / 2 ^ 149) (by decide +kernel)
  refine ⟨0, 1, by norm_num, .inl ⟨rfl, .inl rfl⟩, enclX_step (by norm_num) ?_ (.inr ?_)⟩
  · rw [e0]; exact_mod_cast h0
  · rw [e1]; push_cast; exact h

/-- `[largest finite, +∞]` for `v` above the largest finite. -/
theorem in_inf {v : ℝ} (h : 2 ^ 128 - 2 ^ 104 < v) : InN 0x7f800000 v := by
  have e := val_w 0x7f7fffff (2 ^ 128 - 2 ^ 104) (by decide +kernel)
  refine ⟨0x7f7fffff, 0x7f800000, le_rfl, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩,
    enclX_step (by norm_num) ?_ (.inl rfl)⟩
  rw [e]; push_cast; exact h

/-! ## Near `1` -/

private theorem exp_near {a : ℝ} (h : |a| ≤ 3 / 5 / 2 ^ 24) (h0 : a ≠ 0) :
    (0 < a → 1 < Real.exp a ∧ Real.exp a < 1 + 1 / 2 ^ 23) ∧
      (a < 0 → 1 - 1 / 2 ^ 24 < Real.exp a ∧ Real.exp a < 1) := by
  have h1 := Real.add_one_lt_exp h0
  have ha := abs_le.1 h
  refine ⟨fun hp => ⟨by linarith only [h1, hp], ?_⟩, fun hn => ⟨by linarith only [h1, ha.1], by
    have := Real.exp_lt_exp.2 hn; rwa [Real.exp_zero] at this⟩⟩
  have h2 := Real.add_one_le_exp (-a)
  have hm : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos a
  have h3 : Real.exp a * (-a + 1) ≤ 1 :=
    calc Real.exp a * (-a + 1) ≤ Real.exp a * Real.exp (-a) := mul_le_mul_of_nonneg_left h2 hpos.le
      _ = 1 := hm
  by_contra hc
  rw [not_lt] at hc
  have h4 := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ -a + 1 by linarith only [ha.2])
  have c : (0 : ℝ) < 1 / 2 ^ 23 - 3 / 5 / 2 ^ 24 * (1 + 1 / 2 ^ 23) := by norm_num
  nlinarith only [h3, h4, ha.2, c]

private theorem in_up {v : ℝ} (h1 : 1 < v) (h2 : v < 1 + 1 / 2 ^ 23) : InN 0x3f800000 v := by
  have e0 := val_w 0x3f800000 1 (by decide +kernel)
  have e1 := val_w 0x3f800001 (1 + 1 / 2 ^ 23) (by decide +kernel)
  refine ⟨0x3f800000, 0x3f800001, by norm_num, .inl ⟨rfl, .inl rfl⟩,
    enclX_step (by norm_num) ?_ (.inr ?_)⟩
  · rw [e0]; push_cast; exact h1
  · rw [show (0x3f800000 + 1 : ℕ) = 0x3f800001 from rfl, e1]; push_cast; exact h2

private theorem in_dn {v : ℝ} (h1 : 1 - 1 / 2 ^ 24 < v) (h2 : v < 1) : InN 0x3f7fffff v := by
  have e0 := val_w 0x3f7fffff (1 - 1 / 2 ^ 24) (by decide +kernel)
  have e1 := val_w 0x3f800000 1 (by decide +kernel)
  refine ⟨0x3f7fffff, 0x3f800000, by norm_num, .inl ⟨rfl, .inl rfl⟩,
    enclX_step (by norm_num) ?_ (.inr ?_)⟩
  · rw [e0]; push_cast; exact h1
  · rw [show (0x3f7fffff + 1 : ℕ) = 0x3f800000 from rfl, e1]; push_cast; exact h2

/-- `|yd·log X| ≤ 0.6·2^-24` for `|yd| ≤ 0x1.715476p-32`. -/
private theorem a_small {X Y : ℝ} (h1 : 1 / 2 ^ 149 ≤ X) (h2 : X < 2 ^ 128)
    (hy : |Y| ≤ 0x1715476 / 2 ^ 56) : |Real.log X * Y| ≤ 3 / 5 / 2 ^ 24 := by
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) h1
  have l1 := Real.log_le_log (by norm_num) h1
  rw [one_div, Real.log_inv, Real.log_pow] at l1
  have l2 := Real.log_lt_log hX0 h2
  rw [Real.log_pow] at l2
  push_cast at l1 l2
  have L := Real.log_two_lt_d9
  have L0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : |Real.log X| ≤ 149 * 0.6931471808 := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, L, L0]
  rw [abs_mul]
  calc |Real.log X| * |Y| ≤ (149 * 0.6931471808) * (0x1715476 / 2 ^ 56) :=
        mul_le_mul hl hy (abs_nonneg _) (by norm_num)
    _ ≤ 3 / 5 / 2 ^ 24 := by norm_num

/-- **The ends near `1`**, for `|yd| ≤ 0x1.715476p-32`. -/
private theorem nearOne_in {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {yd : Binary64} (hyd : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (hy : |val yd| ≤ 0x1715476 / 2 ^ 56) :
    InN (nearOne ax yd).toNat (F32.val (ofW32 ax) ^ val yd) := by
  set X := F32.val (ofW32 ax) with hXd
  have hb := toNatBits_ofW32 ax
  have hax : ax.toNat < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign _ hxf).2.1 (by rw [hb]; omega)
    linarith only [this, hx0]
  have hmod : ExecFloat.Binary.toNatBits (ofW32 ax) % 2 ^ 31 = ax.toNat := by
    rw [hb]; exact Nat.mod_eq_of_lt hax
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 hxf (c := 0x3f800000) (by norm_num)
  have ew : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  rw [hmod, ew, abs_of_pos hx0] at c1 c2 c3
  have ey0 : val yd ≠ 0 := by
    intro h; rw [h, abs_zero] at hy149; linarith only [hy149, show (0 : ℝ) < 2 ^ (-149 : ℤ) by positivity]
  obtain ⟨s0, s1, -, -⟩ := F64.val_word_sign yd hyd
  have eb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd)).toNat = ExecFloat.Binary.toNatBits yd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  by_cases h1 : ax = 0x3f800000#32
  · have hX : X = 1 := c2 (by rw [h1]; rfl)
    have hn : nearOne ax yd = 0xbf800000#32 := by unfold nearOne; rw [ite_eq_left (decide_eq_true h1)]
    rw [hn, hX, Real.one_rpow]
    have e := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
      (by decide +kernel)
    refine ⟨0x3f800000, 0x3f800000, by norm_num, .inr ⟨rfl, rfl⟩, ?_⟩
    have := F32.enclX_self e.1
    rwa [e.2, Rat.cast_one] at this
  have hne : ax.toNat ≠ 0x3f800000 := fun h => h1 (BitVec.eq_of_toNat_eq h)
  have hX1 : X ≠ 1 := by
    intro h
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · linarith only [c1 h', h]
    · linarith only [c3 h', h]
  have hR : X ^ val yd = Real.exp (Real.log X * val yd) := Real.rpow_def_of_pos hx0 _
  obtain ⟨xb1, xb2⟩ := val_pos_bounds hxf hx0
  have ha := a_small xb1 xb2 hy
  have hl0 : Real.log X ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 hX1
  obtain ⟨hp, hn⟩ := exp_near ha (mul_ne_zero hl0 ey0)
  rw [hR]
  unfold nearOne
  rw [ite_eq_right (by simpa using h1), bit_eq_dec, eb]
  have e1 : (0x3f800000#32).toNat = 0x3f800000 := rfl
  have e2 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  rw [e1, e2]
  rcases Nat.lt_or_gt_of_ne hne with hxl | hxg
  · have hl : Real.log X < 0 := Real.log_neg hx0 (c1 hxl)
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits yd) (2 ^ 63) with hyp | hyn
    · have hy0 : 0 < val yd := lt_of_le_of_ne (s0 hyp) (Ne.symm ey0)
      obtain ⟨b1, b2⟩ := hn (mul_neg_of_neg_of_pos hl hy0)
      rw [ite_eq_right (by simp only [decide_eq_true_eq, decide_eq_decide]; omega)]
      exact in_dn b1 b2
    · have hy0 : val yd < 0 := lt_of_le_of_ne (s1 hyn) ey0
      obtain ⟨b1, b2⟩ := hp (mul_pos_of_neg_of_neg hl hy0)
      rw [ite_eq_left (by simp only [decide_eq_true_eq, decide_eq_decide]; omega)]
      exact in_up b1 b2
  · have hl : 0 < Real.log X := Real.log_pos (c3 hxg)
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits yd) (2 ^ 63) with hyp | hyn
    · have hy0 : 0 < val yd := lt_of_le_of_ne (s0 hyp) (Ne.symm ey0)
      obtain ⟨b1, b2⟩ := hp (mul_pos hl hy0)
      rw [ite_eq_left (by simp only [decide_eq_true_eq, decide_eq_decide]; omega)]
      exact in_up b1 b2
    · have hy0 : val yd < 0 := lt_of_le_of_ne (s1 hyn) ey0
      obtain ⟨b1, b2⟩ := hn (mul_neg_of_pos_of_neg hl hy0)
      rw [ite_eq_right (by simp only [decide_eq_true_eq, decide_eq_decide]; omega)]
      exact in_dn b1 b2

/-! ## The gate -/

/-- The words of `tailF` when `c = RN32(E)` is positive and `E ≠ c`. -/
private theorem tail_bits (wc : BitVec 32) (we : BitVec 64) (h2 : wc.toNat < 2 ^ 31)
    (hw : we &&& 0x7fffffffffffffff#64 ≠ 0#64) :
    let nz := ((we &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (we >>> 63)) >>> 1
    let m := 0#32 - (wc >>> 31)
    wc - ((dn.setWidth 32 ^^^ m) - m) = wc - (we >>> 63).setWidth 32 ∧
      wc + (((nz - dn).setWidth 32 ^^^ m) - m) = wc - (we >>> 63).setWidth 32 + 1#32 := by
  intro nz dn m
  have ha := we.isLt
  have hA : (we &&& 0x7fffffffffffffff#64).toNat = we.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have hA0 : we.toNat % 2 ^ 63 ≠ 0 := fun h => hw (BitVec.eq_of_toNat_eq (by rw [hA, h]; rfl))
  have hs : (we >>> 63).toNat = we.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hn : nz.toNat = 1 := by
    simp only [nz]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hA,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]
    omega
  have hd : dn = we >>> 63 := by
    apply BitVec.eq_of_toNat_eq
    simp only [dn]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hn, hs]
    omega
  have hm : m = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [m]
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [hm, hd, BitVec.xor_zero, BitVec.sub_zero, BitVec.xor_zero, BitVec.sub_zero]
  refine ⟨rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_sub, hn, hs, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_setWidth, hs]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The ends from the gate.** -/
private theorem gate_in {e : Binary64} {R : ℝ} (ef : Fin64 e) (re : |val e - R| ≤ 1 / 2 ^ 41 * R)
    (hR : 1 / 2 ^ 160 ≤ R) (hlo : 1 / 2 ^ 149 - 1 / 2 ^ 179 ≤ val e) (hhi : val e < 2 ^ 128 - 2 ^ 103)
    (hg : pwGate e = true) : InN (gateLo e).toNat R := by
  have he0 : 0 ≤ val e := le_trans (by norm_num) hlo
  obtain ⟨cf, cv⟩ := rnd_spec_ovf ef he0 (by norm_num at hhi ⊢; exact hhi)
  set c := rndF e with hcd
  -- `c > 0`
  have z0 := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0 : Binary32)) (q := 0) (by decide +kernel)
  have z1 := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 1 : Binary32)) (q := 1 / 2 ^ 149)
    (by decide +kernel)
  have n0 := F32.round_nearest (F32.onGrid_val z0.1) (val e)
  have n1 := F32.round_nearest (F32.onGrid_val z1.1) (val e)
  rw [← cv, z0.2] at n0
  rw [← cv, z1.2] at n1
  push_cast at n0 n1
  have hc0 : 0 < F32.val c := by
    rcases lt_or_ge 0 (F32.val c) with h | h
    · exact h
    exfalso
    rw [zero_sub, abs_neg, abs_of_nonneg he0] at n0
    have : F32.val c = 0 := by
      have := abs_le.1 n0; linarith only [this.1, h]
    rw [this, zero_sub, abs_neg, abs_of_nonneg he0] at n1
    rcases le_total (val e) (1 / 2 ^ 149) with h' | h'
    · rw [abs_of_nonneg (by linarith only [h'])] at n1
      linarith only [n1, hlo]
    · rw [abs_of_nonpos (by linarith only [h'])] at n1
      linarith only [n1, hlo]
  -- the words
  obtain ⟨-, sg1, -, sg3⟩ := F32.val_word_sign c cf
  have hb31 : ExecFloat.Binary.toNatBits c < 2 ^ 31 := by
    by_contra h; linarith only [sg1 (by omega), hc0]
  have hb1 : 1 ≤ ExecFloat.Binary.toNatBits c := by
    by_contra h
    have := sg3 (by omega); linarith only [this, hc0]
  have hbf := F32.word_fin cf
  rw [Nat.mod_eq_of_lt hb31] at hbf
  have hwc : (wordOf c).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the gate's word of `E - c` is nonzero
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e - extF c)) &&& 0x7fffffffffffffff#64 ≠ 0#64 := by
    intro h
    unfold pwGate at hg
    rw [decide_eq_true_eq] at hg
    have : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e - extF c)) &&& m63).toNat = 0 := by
      rw [show m63 = 0x7fffffffffffffff#64 from rfl, h]; rfl
    rw [← hcd] at hg
    omega
  have ht : F32.tailF e = (ofW32 (gateLo e), ofW32 (gateLo e + 1#32), ()) := by
    have hlt : (wordOf c).toNat < 2 ^ 31 := by rw [hwc]; exact hb31
    have tb := tail_bits (wordOf c) _ hlt hw
    simp only [] at tb
    obtain ⟨t1, t2⟩ := tb
    unfold F32.tailF gateLo
    simp only []
    rw [← hcd, t1, t2]
  have hE := pw_gate_enclX ef re hR cf cv (ne_of_gt hc0) hg
  rw [ht] at hE
  -- `L = wc - s ≤ wc`
  have hle : (gateLo e).toNat ≤ ExecFloat.Binary.toNatBits c := by
    have := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (e - extF c))).isLt
    unfold gateLo
    rw [← hcd, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hwc]
    omega
  have hadd : (gateLo e + 1#32).toNat = (gateLo e).toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨(gateLo e).toNat, (gateLo e).toNat + 1, by omega, .inl ⟨rfl, .inl rfl⟩, ?_⟩
  show F32.EnclX (ExecFloat.Binary.ofNatBits (gateLo e).toNat) _ R
  rw [← hadd]
  exact hE

/-! ## The accurate path -/

/-- **The accurate branch of the tail.** -/
private theorem acc_in {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {yd : Binary64} (hyd : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (hy128 : |val yd| ≤ 2 ^ (128 : ℤ))
    (ht1 : -152 ≤ val yd * Real.logb 2 (F32.val (ofW32 ax)))
    (ht2 : val yd * Real.logb 2 (F32.val (ofW32 ax)) ≤ 1289 / 10)
    (hM : F32.val (ofW32 ax) ^ val yd < 2 ^ 128 - 2 ^ 102)
    (hnear : 1 / 2 ^ 151 ≤ F32.val (ofW32 ax) ^ val yd → PowNear (F32.val (ofW32 ax) ^ val yd)) :
    InN ((pfAccInIR DL DE [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (pfEnv ax yd)).toNat (F32.val (ofW32 ax) ^ val yd) := by
  obtain ⟨hxdf, hxdv⟩ := ext_spec hxf
  set xd := extF (ofW32 ax)
  have hxd0 : 0 < val xd := hxdv ▸ hx0
  have hXb := (val_pos_bounds hxf hx0).1
  have hW : l64AccW xd = ExecFloat.Binary.toNatBits xd :=
    l64AccW_normal hxdf (by rw [hxdv]; exact le_trans (by norm_num) hXb)
  have hlt : |Real.logb 2 (val xd) * val yd| ≤ 256 := by
    rw [hxdv, mul_comm, abs_le]; constructor <;> linarith only [ht1, ht2]
  obtain ⟨q1, q2, q3⟩ := pf_pre hI hDL hxdf hxd0 hyd hy149 hy128 hlt
  have ha := (l64AccLin_pre hI hDL hxdf hxd0).1
  rw [hW] at ha q3
  have hpre : PfPre DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits yd) :=
    ⟨ha, q1, q2, q3⟩
  have ex : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xd)).toNat = ExecFloat.Binary.toNatBits xd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have ey : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd)).toNat =
      ExecFloat.Binary.toNatBits yd := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have hev := pfAccInIR_eval (fun w => ExecFloat.Binary.ofNatBits w) hLL
    (L64AccOK_spec hDL).2.2.2.2.2.2 hEL (pfEnv ax yd)
    (wx := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xd))
    (wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd)) rfl rfl (by rw [ex, ey]; exact hpre)
  rw [ex, ey] at hev
  have hin := pfAccIn_spec hI hDL hDE hxdf hxd0 hyd hy149
    (by rw [hxdv, mul_comm]; linarith only [ht1]) (by rw [hxdv, mul_comm]; exact ht2)
    (by rw [powR, hxdv]; exact hM) (fun a => by rw [powR, hxdv] at a ⊢; exact hnear a)
  rw [hW, powR, hxdv] at hin
  rw [hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hin.lt]
  exact hin

/-! ## The core -/

/-- `y = 1`: `[|x|, |x|]`. -/
private theorem yOne_in {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {yd : Binary64} (hy : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) = 0x3ff0000000000000#64) :
    InN (ax ||| 0x80000000#32).toNat (F32.val (ofW32 ax) ^ val yd) := by
  have hb := toNatBits_ofW32 ax
  have hax : ax.toNat < 2 ^ 31 := by
    by_contra hc
    have := (F32.val_word_sign _ hxf).2.1 (by rw [hb]; omega)
    linarith only [this, hx0]
  have hw : ExecFloat.Binary.toNatBits yd = wOne64 := by
    have := congrArg BitVec.toNat hy
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)] at this
  have hy1 : val yd = 1 := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits yd, hw]; exact wOne64_spec.2
  have hfin : ax.toNat ≤ 0x7f7fffff := by
    have := F32.word_fin hxf
    rw [hb, Nat.mod_eq_of_lt hax] at this; omega
  have hor : (ax ||| 0x80000000#32).toNat = ax.toNat + 2 ^ 31 := by
    rw [BitVec.toNat_or, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
      Nat.or_two_pow_eq_add_of_lt hax]
  rw [hor, hy1, Real.rpow_one]
  refine ⟨ax.toNat, ax.toNat, hfin, .inr ⟨rfl, rfl⟩, ?_⟩
  exact F32.enclX_self hxf

/-- **The core of `powf_in` encloses `X^yd`.** -/
theorem pwMag_inG {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {yd : Binary64} (hyd : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (hy128 : |val yd| ≤ 2 ^ (128 : ℤ))
    (hnear : 0x1715476 / 2 ^ 56 < |val yd| → 1 / 2 ^ 151 ≤ F32.val (ofW32 ax) ^ val yd →
      F32.val (ofW32 ax) ^ val yd ≤ 2 ^ 128 → PowNear (F32.val (ofW32 ax) ^ val yd)) :
    InN (pwMag (l2KerF W) E (pwTailIn DL DE) ax yd).toNat (F32.val (ofW32 ax) ^ val yd) := by
  obtain ⟨htf, hmid, -, -⟩ := pwT_spec hL hxf hx0 hyd hy128
  obtain ⟨-, hlo, hhi, hcore⟩ := pwCore_spec hL hE hxf hx0 hyd hy128
  have hXY := rpow_eq_two_rpow hx0 (val yd)
  have hR0 : 0 < F32.val (ofW32 ax) ^ val yd := Real.rpow_pos_of_pos hx0 _
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pwMag
  simp only []
  generalize pwT (l2KerF W) ax yd = t at htf hmid hlo hhi hcore ⊢
  by_cases h1 : t < f64w wM151
  · -- `+0`
    have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    simp only [decide_eq_true h1, ite_true, BitVec.toNat_ofNat]
    have hR := hlo h1'
    exact in_zero hR0 (lt_of_lt_of_le hR (by norm_num))
  have h1' : -151 ≤ val t := by rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
  simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
  by_cases h2 : t < f64w w128
  swap
  · -- `+∞`
    have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
    simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
    have hR := hhi h2'
    rw [ovf32_eq] at hR
    exact in_inf (lt_of_lt_of_le (by norm_num) hR)
  have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
  simp only [decide_eq_true h2, ite_true]
  obtain ⟨hEf, hEb⟩ := hcore h1' h2'
  have hd := abs_le.1 (hmid h1' h2')
  have ht1 : -152 ≤ val yd * Real.logb 2 (F32.val (ofW32 ax)) := by linarith only [hd.2, h1']
  have ht2 : val yd * Real.logb 2 (F32.val (ofW32 ax)) ≤ 1289 / 10 := by linarith only [hd.1, h2']
  obtain ⟨hRlo, hRhi⟩ := pw_R_bounds ht1 (by linarith only [ht2])
  rw [← hXY] at hRlo hRhi
  obtain ⟨hy1, hy2⟩ := yd_test hyd
  obtain ⟨hLf, hLv⟩ := wLo_spec
  obtain ⟨hOf, hOv⟩ := wOvf_spec
  unfold pwTailIn
  generalize pwE E t = e at hEf hEb
  set R := F32.val (ofW32 ax) ^ val yd with hRd
  have hb := abs_le.1 hEb
  by_cases hyo : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true hyo)]
    exact yOne_in hxf hx0 hyo
  rw [ite_eq_right (by simpa using hyo)]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits yd) &&& m63).toNat < wY1.toNat
  · rw [ite_eq_left (decide_eq_true hs)]
    exact nearOne_in hxf hx0 hyd hy149 (hy1 hs)
  rw [ite_eq_right (by simpa using hs)]
  by_cases h3 : e < f64w wLo
  · rw [ite_eq_left (decide_eq_true h3)]
    rw [lt_iff hEf hLf, hLv] at h3
    exact in_zero hR0 (by linarith only [hb.1, h3])
  rw [ite_eq_right (by simpa using h3)]
  rw [lt_iff hEf hLf, hLv] at h3
  by_cases h4 : e < f64w wOvf
  · rw [ite_eq_left (decide_eq_true h4)]
    rw [lt_iff hEf hOf, hOv] at h4
    by_cases hg : pwGate e = true
    · rw [ite_eq_left hg]
      exact gate_in hEf hEb hRlo (not_lt.1 h3) h4 hg
    · rw [ite_eq_right hg]
      have hM : R < 2 ^ 128 - 2 ^ 102 := by linarith only [hb.1, h4]
      exact acc_in hI hDL hLL hDE hEL hxf hx0 hyd hy149 hy128 ht1 ht2 hM
        (fun a => hnear (hy2 hs) a (by linarith only [hM]))
  · rw [ite_eq_right (by simpa using h4)]
    rw [lt_iff hEf hOf, hOv] at h4
    exact in_inf (by linarith only [hb.2, not_lt.1 h4])

end Mathri.Pow
