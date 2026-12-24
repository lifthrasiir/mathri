/-
What the fast path of the binary64 `tgamma` gives when its tests pass:

* `tgCrM_spec`: `_cr`'s value `tgCrM nf x a` is `RN(Γ x)` when the accurate value `a` is;
* `tgInM_spec`: `_in`'s ends `tgInM nf x a` enclose `Γ x` strictly when those of `a` do;

on the domain of the accurate path: non-integers with `2^-106 ≤ |x|`, `-184 < x < tgammaTop`.
-/
module

public import Mathri.Tgamma.F64.CR.FastPDef
public import Mathri.Tgamma.F64.CR.Core
public import Mathri.Pow.Spec
public import Mathri.F64.Directed
import Mathri.Tgamma.F64.CR.FastMid
import Mathri.Tgamma.F64.CR.FastLarge
import Mathri.Tgamma.F64.CR.FastRefl
import Mathri.Tgamma.F64.CR.FastZiv
import Mathri.Tgamma.F64.Cell
import Mathri.Erf.F64.IN.Near
import Mathri.Real.GammaBounds
import Mathri.Pow.F64.Core
import Mathri.F64.Scale
import Mathri.F64.EndsS
import Mathri.F64.EndsZ
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The magnitude on `|x| < 17/2` -/

private theorem mid_ge {x : ℝ} (hx : |x| < 17 / 2) (hni : ∀ j : ℤ, x ≠ j) :
    1 / 2 ^ 30 ≤ |Real.Gamma x| := by
  have h9 : Real.Gamma 10 = 362880 := by
    rw [show (10 : ℝ) = ((9 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  obtain ⟨l, u⟩ := abs_lt.1 hx
  rcases le_or_gt (1 / 2) x with h | h
  · rw [abs_of_nonneg (le_trans (by norm_num) (gamma_ge_half' h))]
    exact le_trans (by norm_num) (gamma_ge_half' h)
  · have r := Real.Gamma_mul_Gamma_one_sub x
    have g : 0 < Real.Gamma (1 - x) := Real.Gamma_pos_of_pos (by linarith only [h])
    have g10 : Real.Gamma (1 - x) ≤ 362880 := by
      rcases le_or_gt (1 - x) 1 with c | c
      · have x0 : 0 ≤ x := by linarith only [c]
        have : Real.Gamma (1 - x) ≤ 2 :=
          (Mathri.Real.gamma_le_inv (by linarith only [h]) c).trans (by
            rw [div_le_iff₀ (by linarith only [h])]; linarith only [h])
        linarith only [this]
      rcases le_or_gt (1 - x) 2 with d | d
      · exact (Mathri.Real.gamma_le_one c.le d).trans (by norm_num)
      · rw [← h9]
        exact Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 d.le)
          (Set.mem_Ici.2 (by norm_num)) (by linarith only [l])
    have s0 : Real.sin (Real.pi * x) ≠ 0 := by
      intro c
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 c
      exact hni n (mul_right_cancel₀ Real.pi_ne_zero (by rw [hn, mul_comm])).symm
    have p : Real.pi ≤ |Real.Gamma x| * Real.Gamma (1 - x) := by
      have e : |Real.Gamma x| * Real.Gamma (1 - x) = Real.pi / |Real.sin (Real.pi * x)| := by
        rw [← abs_of_pos g, ← abs_mul, r, abs_div, abs_of_pos Real.pi_pos]
      rw [e, le_div_iff₀ (abs_pos.2 s0)]
      exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _)
    have := p.trans (mul_le_mul_of_nonneg_left g10 (abs_nonneg _))
    linarith only [this, Real.pi_gt_three]

private theorem mid_le {x : ℝ} (hx : |x| < 17 / 2) (h106 : 1 / 2 ^ 106 ≤ |x|)
    (h53 : 1 / 2 ≤ |x| → ∀ j : ℤ, 1 / 2 ^ 53 ≤ |x - j|) (hni : ∀ j : ℤ, x ≠ j) :
    |Real.Gamma x| ≤ 2 ^ 110 := by
  have h9 : Real.Gamma 9 = 40320 := by
    rw [show (9 : ℝ) = ((8 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  obtain ⟨l, u⟩ := abs_lt.1 hx
  rcases lt_trichotomy x 0 with h | h | h
  swap
  · exact absurd (by rw [h, Int.cast_zero]) (hni 0)
  swap
  · rw [abs_of_pos (Real.Gamma_pos_of_pos h)]
    rcases le_or_gt x 1 with c | c
    · refine (Mathri.Real.gamma_le_inv h c).trans ?_
      rw [abs_of_pos h] at h106
      rw [div_le_iff₀ h]
      have := mul_le_mul_of_nonneg_left h106 (show (0 : ℝ) ≤ 2 ^ 110 by positivity)
      exact le_trans (by norm_num) this
    rcases le_or_gt x 2 with d | d
    · exact (Mathri.Real.gamma_le_one c.le d).trans (by norm_num)
    · rcases le_or_gt x 9 with e | e
      · refine le_trans (Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 d.le)
          (Set.mem_Ici.2 (show (2 : ℝ) ≤ 9 by norm_num)) e) ?_
        rw [h9]; norm_num
      · linarith only [u, e]
  · -- reflection: `d` the distance to the nearest integer
    set m := round x with hm
    set d := |x - m| with hd
    have d0 : 0 < d := abs_pos.2 (sub_ne_zero.2 (hni m))
    have d2 : d ≤ 1 / 2 := abs_sub_round x
    have dlo : 1 / 2 ^ 106 ≤ d := by
      rcases le_or_gt (1 / 2) |x| with c | c
      · exact le_trans (by norm_num) (h53 c m)
      · have m0 : m = 0 := by
          have := abs_lt.1 c
          rw [hm, round_eq, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith only [this.1, this.2]
        rwa [hd, m0, Int.cast_zero, sub_zero]
    set n := ⌊-x⌋₊ with hn
    have n1 : (n : ℝ) ≤ -x := Nat.floor_le (by linarith only [h])
    have n2 : -x < n + 1 := Nat.lt_floor_add_one _
    have far : ∀ j : ℤ, d ≤ |x - j| := fun j => round_le x j
    have a1 : -(n : ℝ) - 1 + d ≤ x := by
      have := far (-(n : ℤ) - 1)
      push_cast at this
      rw [abs_of_nonneg (by linarith only [n2])] at this
      linarith only [this]
    have a2 : x ≤ -n - d := by
      have := far (-(n : ℤ))
      push_cast at this
      rw [abs_of_nonpos (by linarith only [n1])] at this
      linarith only [this]
    have g : 1 / 2 ≤ Real.Gamma (1 - x) := gamma_ge_half' (by linarith only [h])
    refine (Mathri.Real.abs_gamma_le_refl d0 d2 a1 a2).trans ?_
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos d0) (lt_of_lt_of_le (by norm_num) g))]
    have k : (1 : ℝ) / 2 ^ 106 ≤ 2 * d * Real.Gamma (1 - x) := by
      have := mul_le_mul (show 2 * (1 / 2 ^ 106) ≤ 2 * d by linarith only [dlo]) g
        (by norm_num) (by linarith only [d0])
      exact le_trans (by norm_num) this
    have := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 2 ^ 110 by positivity)
    exact Real.pi_le_four.trans (le_trans (by norm_num) this)

/-! ## `2^k` times a result -/

/-- `2^k·y` through the word. -/
theorem tgScale_pos {y : Binary64} (fy : Fin64 y) (h1 : 1 / 2 ≤ val y) (h2 : val y ≤ 4) {k : ℤ}
    (k1 : -1021 ≤ k) (k2 : k ≤ 1021) :
    Fin64 (tgScale y (BitVec.ofInt 64 k) 0#64) ∧
      val (tgScale y (BitVec.ofInt 64 k) 0#64) = val y * 2 ^ k := by
  have p : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
  have e : (BitVec.ofInt 64 k) <<< 52 = BitVec.ofInt 64 (k * 2 ^ 52) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]
    rfl
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y * 2 ^ k := by
    have a : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two k1
    have := mul_le_mul h1 a (zpow_nonneg zero_le_two _) (by linarith only [h1])
    refine le_trans (le_of_eq ?_) this
    rw [show (-1022 : ℤ) = -1 + -1021 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one,
      one_div]
  have hi : val y * 2 ^ k < 2 ^ (1024 : ℤ) := by
    have a : (2 : ℝ) ^ k ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ one_le_two k2
    have := mul_le_mul h2 a p.le (by norm_num)
    refine lt_of_le_of_lt this ?_
    rw [show (1024 : ℤ) = 3 + 1021 by norm_num, zpow_add₀ two_ne_zero]
    exact mul_lt_mul_of_pos_right (by norm_num) (zpow_pos two_pos _)
  unfold tgScale
  rw [BitVec.xor_zero, e]
  refine scale_word fy k ?_ lo hi
  exact (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -1 by norm_num)).trans (by
    rw [zpow_neg_one]; linarith only [h1])

/-- The sign word negates. -/
theorem tgScale_neg {y : Binary64} {ie : BitVec 64} (f : Fin64 (tgScale y ie 0#64))
    (pos : 0 < val (tgScale y ie 0#64)) :
    Fin64 (tgScale y ie 0x8000000000000000#64) ∧
      val (tgScale y ie 0x8000000000000000#64) = -val (tgScale y ie 0#64) := by
  set w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + ie <<< 52 with hw
  have e0 : tgScale y ie 0#64 = ExecFloat.Binary.ofNatBits w.toNat := by
    unfold tgScale; rw [← hw, BitVec.xor_zero]
  have lt : w.toNat < 2 ^ 63 := by
    by_contra c
    have c' := not_lt.1 c
    have := (val_word_sign _ f).2.1 (by
      rw [e0, bits_lt64 _ w.isLt]; exact c')
    linarith only [this, pos]
  have e1 : (w ^^^ 0x8000000000000000#64).toNat = w.toNat + 2 ^ 63 := by
    rw [BitVec.toNat_xor, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, Nat.xor_comm,
      Nat.add_comm, ← Nat.mul_one (2 ^ 63), Nat.two_pow_add_eq_or_of_lt lt 1]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.mul_one]
    by_cases hi : i = 63
    · subst hi
      rw [Nat.testBit_two_pow_self, Nat.testBit_lt_two_pow lt]; rfl
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm hi)]; simp
  obtain ⟨n1, n2⟩ := neg_word (w := w.toNat + 2 ^ 63) (by omega) (by omega)
  rw [show w.toNat + 2 ^ 63 - 2 ^ 63 = w.toNat by omega, ← e0] at n1 n2
  have e : tgScale y ie 0x8000000000000000#64 =
      ExecFloat.Binary.ofNatBits (w.toNat + 2 ^ 63) := by
    unfold tgScale; rw [← hw, e1]
  rw [e]
  exact ⟨n1.2 f, n2 (n1.2 f)⟩

/-- `tgScale` with the sign word of `b`. -/
theorem tgScale_sgw {y : Binary64} (fy : Fin64 y) (h1 : 1 / 2 ≤ val y) (h2 : val y ≤ 4) {k : ℤ}
    (k1 : -1021 ≤ k) (k2 : k ≤ 1021) (b : Bool) :
    Fin64 (tgScale y (BitVec.ofInt 64 k) (sgw b)) ∧
      val (tgScale y (BitVec.ofInt 64 k) (sgw b)) = sgr b * (val y * 2 ^ k) := by
  obtain ⟨f, v⟩ := tgScale_pos fy h1 h2 k1 k2
  cases b
  · exact ⟨f, v.trans (one_mul _).symm⟩
  · have p : 0 < val (tgScale y (BitVec.ofInt 64 k) 0#64) := by
      rw [v]; exact mul_pos (by linarith only [h1]) (zpow_pos two_pos _)
    obtain ⟨g, w⟩ := tgScale_neg f p
    exact ⟨g, w.trans (by rw [v]; exact (neg_one_mul _).symm)⟩

/-- `tgScale` with `ie = 0` and no sign is the identity. -/
theorem tgScale_zero (y : Binary64) : tgScale y 0#64 0#64 = y := by
  unfold tgScale
  rw [BitVec.zero_shiftLeft, BitVec.add_zero, BitVec.xor_zero,
    ← word64, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The ends scaled**: an enclosure of `v ∈ [1/2, 4]` scaled by `2^k` encloses `2^k·v`. -/
theorem enclX_scale {lo hi : Binary64} {v : ℝ} (h : Encl lo hi v)
    (hn : ∀ z : Binary64, Fin64 z → val z ≠ v) (v1 : 3 / 4 ≤ v) (v2 : v ≤ 3) {k : ℤ}
    (k1 : -1021 ≤ k) (k2 : k ≤ 1021) (b : Bool) :
    let s := fun c => tgScale c (BitVec.ofInt 64 k) (sgw b)
    EnclX (if b then s hi else s lo) (if b then s lo else s hi) (sgr b * (v * 2 ^ k)) := by
  intro s
  have p : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
  have half : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = (1 / 2 : ℚ) :=
    of_decodes (by decide +kernel)
  have four : Fin64 (ExecFloat.Binary.ofNatBits 0x4010000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x4010000000000000 : Binary64) = (4 : ℚ) :=
    of_decodes (by decide +kernel)
  obtain ⟨e1, e2, e3⟩ := h
  have flo : Fin64 lo ∧ 1 / 2 ≤ val lo ∧ val lo ≤ v := by
    have key : ∀ (f : LtR lo (1 / 2)), False := fun f => by
      refine e3 _ half.1 (by rw [half.2]; push_cast; exact f) ?_
      rcases e2 with e | ⟨fh, le⟩
      · exact .inl e
      · refine .inr ⟨fh, ?_⟩
        rw [half.2]; push_cast; linarith only [le, v1]
    rcases e1 with e | ⟨fl, le⟩
    · exact (key (.inl e)).elim
    · exact ⟨fl, le_of_not_gt fun c => key (.inr ⟨fl, c⟩), le⟩
  have fhi : Fin64 hi ∧ v ≤ val hi ∧ val hi ≤ 4 := by
    have key : ∀ (f : GtR hi 4), False := fun f => by
      refine e3 _ four.1 ?_ (by rw [four.2]; push_cast; exact f)
      refine .inr ⟨flo.1, ?_⟩
      rw [four.2]; push_cast; linarith only [flo.2.2, v2]
    rcases e2 with e | ⟨fh, le⟩
    · exact (key (.inl e)).elim
    · exact ⟨fh, le, le_of_not_gt fun c => key (.inr ⟨fh, c⟩)⟩
  obtain ⟨fl, l1, l2⟩ := flo
  obtain ⟨fh, h1, h2⟩ := fhi
  have sl := tgScale_pos fl l1 (by linarith only [l2, v2]) k1 k2
  have sh := tgScale_pos fh (by linarith only [h1, v1]) h2 k1 k2
  -- no binary64 `2^k·v`, none strictly between the ends
  have back : ∀ z : Binary64, Fin64 z → 1 / 2 * 2 ^ k ≤ val z → val z ≤ 4 * 2 ^ k →
      ∃ z' : Binary64, Fin64 z' ∧ val z' * 2 ^ k = val z := by
    intro z fz z1 z2
    have pz : (2 : ℝ) ^ (-1022 : ℤ) ≤ val z := by
      have a : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two k1
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a (by norm_num)).trans z1)
      rw [show (-1022 : ℤ) = -1 + -1021 by norm_num, zpow_add₀ two_ne_zero, zpow_neg_one,
        one_div]
    have q : (0 : ℝ) < 2 ^ (-k) := zpow_pos two_pos _
    have c : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by
      rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
    have lo' : 1 / 2 ≤ val z * 2 ^ (-k) := by
      have := mul_le_mul_of_nonneg_right z1 q.le
      rwa [mul_assoc, c, mul_one] at this
    have hi' : val z * 2 ^ (-k) ≤ 4 := by
      have := mul_le_mul_of_nonneg_right z2 q.le
      rwa [mul_assoc, c, mul_one] at this
    obtain ⟨f, w⟩ := scale_word fz (-k) pz
      (le_trans (by
        refine (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -1 by norm_num)).trans ?_
        rw [zpow_neg_one, inv_eq_one_div]) lo')
      (lt_of_le_of_lt hi' (by
        refine lt_of_lt_of_le (show (4 : ℝ) < 2 ^ (3 : ℤ) by norm_num)
          (zpow_le_zpow_right₀ one_le_two (by norm_num))))
    refine ⟨_, f, ?_⟩
    rw [w, mul_assoc, mul_comm (2 ^ (-k)), c, mul_one]
  have nv : ∀ z : Binary64, Fin64 z → val z ≠ v * 2 ^ k := by
    intro z fz e
    obtain ⟨z', fz', e'⟩ := back z fz
      (e ▸ mul_le_mul_of_nonneg_right (by linarith only [v1]) p.le)
      (e ▸ mul_le_mul_of_nonneg_right (by linarith only [v2]) p.le)
    exact hn z' fz' (mul_right_cancel₀ p.ne' (e'.trans e))
  have between : ∀ z : Binary64, Fin64 z → val lo * 2 ^ k < val z → val z < val hi * 2 ^ k →
      False := by
    intro z fz a c
    obtain ⟨z', fz', e'⟩ := back z fz
      (le_trans (mul_le_mul_of_nonneg_right (by linarith only [l1]) p.le) a.le)
      (c.le.trans (mul_le_mul_of_nonneg_right (by linarith only [h2]) p.le))
    rw [← e'] at a c
    exact e3 z' fz' (.inr ⟨fl, lt_of_mul_lt_mul_right a p.le⟩)
      (.inr ⟨fh, lt_of_mul_lt_mul_right c p.le⟩)
  have lv : val lo * 2 ^ k ≤ v * 2 ^ k := mul_le_mul_of_nonneg_right l2 p.le
  have hv : v * 2 ^ k ≤ val hi * 2 ^ k := mul_le_mul_of_nonneg_right h1 p.le
  have big : (2 : ℝ) ^ (-1074 : ℤ) ≤ v * 2 ^ k := by
    have a : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two k1
    have c : (2 : ℝ) ^ (-1074 : ℤ) ≤ 3 / 4 * 2 ^ (-1021 : ℤ) := by
      rw [show (-1074 : ℤ) = -53 + -1021 by norm_num, zpow_add₀ two_ne_zero]
      exact mul_le_mul_of_nonneg_right (by norm_num [zpow_neg]) (zpow_nonneg zero_le_two _)
    exact c.trans (mul_le_mul v1 a (zpow_nonneg zero_le_two _) (by linarith only [v1]))
  have vpos : 0 < v * 2 ^ k := mul_pos (by linarith only [v1]) p
  cases b
  · have es : s = fun c => tgScale c (BitVec.ofInt 64 k) 0#64 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, es, show sgr false = 1 from rfl, one_mul]
    refine enclX_of_ne ⟨.inr ⟨sl.1, by rw [sl.2]; exact lv⟩, .inr ⟨sh.1, by rw [sh.2]; exact hv⟩,
      fun z fz a c => ?_⟩ nv (by rwa [abs_of_pos vpos])
    rcases a with a | ⟨-, a⟩
    · exact ninf_not_fin (a ▸ sl.1)
    rcases c with c | ⟨-, c⟩
    · exact pinf_not_fin (c ▸ sh.1)
    rw [sl.2] at a
    rw [sh.2] at c
    exact between z fz a c
  · have es : s = fun c => tgScale c (BitVec.ofInt 64 k) (sgw true) := rfl
    have nl := tgScale_sgw fl l1 (by linarith only [l2, v2]) k1 k2 true
    have nh := tgScale_sgw fh (by linarith only [h1, v1]) h2 k1 k2 true
    have m1 : sgr true = -1 := rfl
    rw [m1, neg_one_mul] at nl nh
    simp only [↓reduceIte, es, m1, neg_one_mul]
    refine enclX_of_ne ⟨.inr ⟨nh.1, by rw [nh.2]; exact neg_le_neg hv⟩,
      .inr ⟨nl.1, by rw [nl.2]; exact neg_le_neg lv⟩, fun z fz a c => ?_⟩ (fun z fz e => ?_)
      (by rwa [abs_neg, abs_of_pos vpos])
    · rcases a with a | ⟨-, a⟩
      · exact ninf_not_fin (a ▸ nh.1)
      rcases c with c | ⟨-, c⟩
      · exact pinf_not_fin (c ▸ nl.1)
      rw [nh.2] at a
      rw [nl.2] at c
      exact between (-z) (neg_fin fz) (by rw [val_neg fz]; linarith only [c])
        (by rw [val_neg fz]; linarith only [a])
    · exact nv (-z) (neg_fin fz) (by rw [val_neg fz, e, neg_neg])

/-! ## What the fast path gives -/

/-- The sum `(h, l)` of the fast path is within `2^-66` of `v`, `Γ x = ±2^k·v`. -/
private def Rep (x : Binary64) (p : (Binary64 × Binary64) × BitVec 64 × BitVec 64) : Prop :=
  Fin64 p.1.1 ∧ Fin64 p.1.2 ∧ ∃ (v : ℝ) (b : Bool) (k : ℤ),
    p.2.1 = BitVec.ofInt 64 k ∧ p.2.2 = sgw b ∧ Real.Gamma (val x) = sgr b * (v * 2 ^ k) ∧
    |val p.1.1 + val p.1.2 - v| ≤ |v| / 2 ^ 66 ∧ |val p.1.2| ≤ |val p.1.1| / 2 ^ 45 ∧
    1 / 2 ^ 40 ≤ |val p.1.1| ∧ |val p.1.1| ≤ 2 ^ 120 ∧
    |k| ≤ 2000 ∧ (-1021 ≤ k → k ≤ 1021 →
      (k = 0 ∧ b = false) ∨ (3 / 4 ≤ v ∧ v ≤ 3))

private theorem abs_h {h l v : ℝ} (hv : |h + l - v| ≤ |v| / 2 ^ 66) (hl : |l| ≤ |h| / 2 ^ 45) :
    |v| / 2 ≤ |h| ∧ |h| ≤ 2 * |v| := by
  have a := abs_sub_abs_le_abs_sub (h + l) v
  have b := abs_sub_abs_le_abs_sub v (h + l)
  rw [abs_sub_comm] at b
  have c := abs_add_le h l
  have d := abs_sub_abs_le_abs_add h l
  have n := abs_nonneg v
  have m := abs_nonneg h
  constructor <;> linarith only [hv, hl, a, b, c, d, n, m]

/-- A scaled path: `h ∈ [0.99, 2.01]`, the sum within `2^-66` of `G·2^-k`. -/
private theorem rep_scaled {x h l : Binary64} {b : Bool} {G : ℝ} {k : ℤ} (fh : Fin64 h)
    (fl : Fin64 l) (hG : Real.Gamma (val x) = sgr b * G)
    (lg : |lgam (val x)| ≤ 1000) (near : |(val h + val l) * 2 ^ k - G| ≤ G / 2 ^ 66)
    (h1 : 99 / 100 ≤ val h) (h2 : val h ≤ 201 / 100) (hl : |val l| ≤ 1 / 2 ^ 48)
    (G0 : 0 < G) : Rep x ((h, l), BitVec.ofInt 64 k, sgw b) := by
  have p : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
  set v := G / 2 ^ k with hv
  have ev : G = v * 2 ^ k := by rw [hv, div_mul_cancel₀ _ p.ne']
  have v0 : 0 < v := div_pos G0 p
  have near' : |val h + val l - v| ≤ v / 2 ^ 66 := by
    have e : (val h + val l) * 2 ^ k - G = (val h + val l - v) * 2 ^ k := by rw [ev]; ring
    rw [e, abs_mul, abs_of_pos p] at near
    have : G / 2 ^ 66 = v / 2 ^ 66 * 2 ^ k := by rw [ev]; ring
    rw [this] at near
    exact le_of_mul_le_mul_right near p
  obtain ⟨n1, n2⟩ := abs_le.1 near'
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have vlo : 3 / 4 ≤ v := by linarith only [n1, n2, l1, h1]
  have vhi : v ≤ 3 := by linarith only [n1, n2, l2, h2]
  have ah : |val h| = val h := abs_of_pos (by linarith only [h1])
  have kb : |k| ≤ 2000 := by
    have eG : |Real.Gamma (val x)| = G := by
      rw [hG, abs_mul, abs_of_pos G0, show |sgr b| = 1 by cases b <;> simp [sgr], one_mul]
    have L : |Real.log G| ≤ 1000 := by rw [← eG]; exact lg
    have e : Real.log G = Real.log v + k * Real.log 2 := by
      rw [ev, Real.log_mul v0.ne' p.ne', Real.log_zpow]
    have a : Real.log v ≤ 2 := by
      have := Real.log_le_sub_one_of_pos v0
      linarith only [this, vhi]
    have c : -1 ≤ Real.log v := by
      have := Real.one_sub_inv_le_log_of_pos v0
      have i : v⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ v0 two_pos]; linarith only [vlo]
      linarith only [this, i]
    have two := Real.log_two_gt_d9
    obtain ⟨L1, L2⟩ := abs_le.1 L
    rw [abs_le]
    constructor
    · by_contra hc
      have hk : (k : ℝ) ≤ -2001 := by exact_mod_cast (show k ≤ -2001 by omega)
      have := mul_le_mul_of_nonneg_right hk (Real.log_nonneg one_le_two)
      linarith only [this, e, a, L1, two]
    · by_contra hc
      have hk : (2001 : ℝ) ≤ k := by exact_mod_cast (show (2001 : ℤ) ≤ k by omega)
      have := mul_le_mul_of_nonneg_right hk (Real.log_nonneg one_le_two)
      linarith only [this, e, c, L2, two]
  refine ⟨fh, fl, v, b, k, rfl, rfl, by rw [hG, ev], by rwa [abs_of_pos v0], ?_,
    by rw [ah]; exact le_trans (by norm_num) h1, by rw [ah]; exact h2.trans (by norm_num),
    kb, fun _ _ => .inr ⟨vlo, vhi⟩⟩
  refine hl.trans ?_
  rw [ah]
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right h1 (by norm_num))

private theorem fast_rep (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop)
    (hni : ∀ j : ℤ, val x ≠ j) (hs : tgSkip x = false) : Rep x (tgFastP nf x) := by
  have htop : TMD.tgammaTop ≤ 172 := by unfold TMD.tgammaTop; norm_num
  have h106' : 1 / 2 ^ 106 ≤ |val x| := by
    rwa [show (2 : ℝ) ^ (-106 : ℤ) = 1 / 2 ^ 106 by norm_num] at h106
  have lg := lg_range fx h106' hlo (hhi.le.trans htop) hni
  have mo : Fin64 (fw 0xc021000000000000) ∧ val (fw 0xc021000000000000) = (-17 / 2 : ℚ) :=
    of_decodes (by decide +kernel)
  have po : Fin64 (fw 0x4021000000000000) ∧ val (fw 0x4021000000000000) = (17 / 2 : ℚ) :=
    of_decodes (by decide +kernel)
  have bo : Fin64 (fw 0xc066200000000000) ∧ val (fw 0xc066200000000000) = (-177 : ℚ) :=
    of_decodes (by decide +kernel)
  have lo177 : -177 < val x := by
    unfold tgSkip at hs
    rw [Bool.or_eq_false_iff, Bool.not_eq_false', lt_dec bo.1 fx, bo.2] at hs
    exact_mod_cast hs.2
  have d1 := lt_dec mo.1 fx
  have d2 := lt_dec fx po.1
  rw [mo.2] at d1
  rw [po.2] at d2
  push_cast at d1 d2
  unfold tgFastP
  by_cases c1 : decide (fw 0xc021000000000000 < x) = true
  swap
  · rw [ite_eq_right c1]
    have x1 : val x ≤ -17 / 2 := not_lt.1 (mt d1.2 c1)
    obtain ⟨fh, fl, near, a, c, d⟩ := tgFastRefl_spec nf fx x1 lo177 hni
    have x50 : |val x| ≤ 2 ^ 50 := by
      rw [abs_of_nonpos (by linarith only [x1])]
      exact le_trans (by linarith only [lo177]) (show (177 : ℝ) ≤ 2 ^ 50 by norm_num)
    obtain ⟨G0, sg⟩ := sgn_spec fx x50 (.inr hni)
    have neg : val x < 0 := by linarith only [x1]
    have sg' : tgSign x = sgw (decide (Real.Gamma (val x) < 0)) := by
      rw [← sg]; unfold tgSgn
      rw [ite_eq_left ((lt_zero_iff fx).2 neg)]
    dsimp only
    rw [sg']
    refine rep_scaled fh fl ?_ lg near a c d (abs_pos.2 G0)
    rcases lt_or_gt_of_ne G0 with g | g
    · rw [decide_eq_true g, abs_of_neg g]; simp [sgr]
    · rw [decide_eq_false (not_lt.2 g.le), abs_of_pos g]; simp [sgr]
  rw [ite_eq_left c1]
  have x1 : -17 / 2 < val x := d1.1 c1
  by_cases c2 : decide (x < fw 0x4021000000000000) = true
  swap
  · rw [ite_eq_right c2]
    have x2 : 17 / 2 ≤ val x := not_lt.1 (mt d2.2 c2)
    obtain ⟨fh, fl, near, a, c, d⟩ := tgFastStir_spec nf fx x2 hhi
    have G0 : 0 < Real.Gamma (val x) := Real.Gamma_pos_of_pos (by linarith only [x2])
    exact rep_scaled (b := false) fh fl (one_mul _).symm lg near a c d G0
  rw [ite_eq_left c2]
  have x2 : |val x| < 17 / 2 := abs_lt.2 ⟨by linarith only [x1], d2.1 c2⟩
  obtain ⟨fh, fl, near, hl⟩ := tgFastMid_spec nf fx h106 x2 hni
  have G1 := mid_ge x2 hni
  have G2 := mid_le x2 h106' (fun c j => int_dist fx c hni j) hni
  have nv : |val (tgFastMid nf x).1 + val (tgFastMid nf x).2 - Real.Gamma (val x)| ≤
      |Real.Gamma (val x)| / 2 ^ 66 := by rwa [one_div_mul_eq_div] at near
  have nl : |val (tgFastMid nf x).2| ≤ |val (tgFastMid nf x).1| / 2 ^ 45 := by
    rwa [one_div_mul_eq_div] at hl
  obtain ⟨a1, a2⟩ := abs_h nv nl
  refine ⟨fh, fl, Real.Gamma (val x), false, 0, rfl, rfl, ?_, nv, nl, ?_, ?_, by norm_num,
    fun _ _ => .inl ⟨rfl, rfl⟩⟩
  · rw [zpow_zero, mul_one]; exact (one_mul _).symm
  · exact le_trans (le_trans (by norm_num) (div_le_div_of_nonneg_right G1 zero_le_two)) a1
  · exact a2.trans (le_trans (mul_le_mul_of_nonneg_left G2 zero_le_two) (by norm_num))

private theorem range_of {k : ℤ} (hk : |k| ≤ 2000) (h : tgRange (BitVec.ofInt 64 k) = true) :
    -1021 ≤ k ∧ k ≤ 1021 := by
  obtain ⟨a, b⟩ := abs_le.1 hk
  have e : BitVec.ofInt 64 k + 1021#64 = BitVec.ofInt 64 (k + 1021) := by
    rw [BitVec.ofInt_add]; rfl
  unfold tgRange at h
  rw [e, BitVec.ult, decide_eq_true_iff, BitVec.toNat_ofInt,
    show (2043#64).toNat = 2043 from rfl] at h
  omega

/-- **`_cr`'s fast path.** -/
theorem tgCrM_spec (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop)
    (hni : ∀ j : ℤ, val x ≠ j) {a : Binary64} (ha : RN64 a (Real.Gamma (val x))) :
    RN64 (tgCrM nf x a) (Real.Gamma (val x)) := by
  unfold tgCrM
  by_cases hs : tgSkip x = true
  · rwa [ite_eq_left hs]
  rw [ite_eq_right hs]
  have R := fast_rep nf fx h106 hlo hhi hni (by simpa using hs)
  dsimp only
  split_ifs with t
  swap
  · exact ha
  rw [Bool.and_eq_true] at t
  obtain ⟨tr, tz⟩ := t
  obtain ⟨fh, fl, v, b, k, ek, eb, eG, near, hl, h1, h2, kb, cases⟩ := R
  rw [ek] at tr
  obtain ⟨k1, k2⟩ := range_of kb tr
  obtain ⟨fs, vs⟩ := tgZiv_spec fh fl near hl
    (le_trans (by norm_num [zpow_neg]) h1) (le_trans h2 (by norm_num)) tz
  rw [ek, eb]
  have key : Fin64 (tgScale ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) (BitVec.ofInt 64 k)
        (sgw b)) ∧
      val (tgScale ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) (BitVec.ofInt 64 k) (sgw b)) =
        Model.roundAt fmt (Real.Gamma (val x)) ∧ |Real.Gamma (val x)| < ovf64 := by
    have ov : (2 : ℝ) ^ 1023 < ovf64 := by
      rw [ovf64_def]
      have : (2 : ℝ) ^ 1024 = 2 * 2 ^ 1023 := by rw [show (1024 : ℕ) = 1023 + 1 from rfl, pow_succ']
      have c : (2 : ℝ) ^ 970 ≤ 2 ^ 1022 := pow_le_pow_right₀ one_le_two (by norm_num)
      have d : (2 : ℝ) ^ 1023 = 2 * 2 ^ 1022 := by
        rw [show (1023 : ℕ) = 1022 + 1 from rfl, pow_succ']
      have e : (0 : ℝ) < 2 ^ 1022 := by positivity
      linarith only [this, c, d, e]
    rcases cases k1 k2 with ⟨rfl, rfl⟩ | ⟨v1, v2⟩
    · rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show sgw false = 0#64 from rfl, tgScale_zero]
      have eG' : Real.Gamma (val x) = v := by
        rw [eG, zpow_zero, mul_one]; exact one_mul _
      refine ⟨fs, by rw [vs, eG'], ?_⟩
      have nv : |v| ≤ 2 ^ 130 := by
        have a := (abs_h near hl).1
        exact (show |v| ≤ 2 * |val (tgFastP nf x).1.1| by linarith only [a]).trans
          (le_trans (mul_le_mul_of_nonneg_left h2 zero_le_two) (by norm_num))
      rw [eG']
      exact lt_of_le_of_lt (nv.trans (pow_le_pow_right₀ one_le_two (by norm_num))) ov
    · have v0 : 0 < v := by linarith only [v1]
      have av : |v| = v := abs_of_pos v0
      rw [av] at near
      obtain ⟨n1, n2⟩ := abs_le.1 near
      have s1 : 1 / 2 ≤ val ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) := by
        rw [vs]
        have := Mathri.F64.roundAt_ge_pow (w := v) (j := -1) (by norm_num) (by
          exact le_trans (by norm_num [zpow_neg]) v1)
        exact le_trans (by norm_num [zpow_neg]) this
      have s2 : val ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) ≤ 4 := by
        rw [vs]
        have four : Fin64 (ExecFloat.Binary.ofNatBits 0x4010000000000000 : Binary64) ∧
            val (ExecFloat.Binary.ofNatBits 0x4010000000000000 : Binary64) = (4 : ℚ) :=
          of_decodes (by decide +kernel)
        have g := onGrid_val four.1
        rw [four.2] at g
        push_cast at g
        rw [← roundAt_of_onGrid g]
        exact Model.roundAt_mono _ (by linarith only [v2])
      obtain ⟨f, w⟩ := tgScale_sgw fs s1 s2 k1 k2 b
      have sc : (tgScale ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) (BitVec.ofInt 64 k) (sgw b)) =
          tgScale ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) (BitVec.ofInt 64 k) (sgw b) := rfl
      have p : (0 : ℝ) < 2 ^ k := zpow_pos two_pos _
      have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k| := by
        rw [abs_of_pos (mul_pos v0 p)]
        have a : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two k1
        have c : (2 : ℝ) ^ (-1022 : ℤ) ≤ 3 / 4 * 2 ^ (-1021 : ℤ) := by
          rw [show (-1022 : ℤ) = -1 + -1021 by norm_num, zpow_add₀ two_ne_zero]
          exact mul_le_mul_of_nonneg_right (by norm_num [zpow_neg]) (zpow_nonneg zero_le_two _)
        exact c.trans (mul_le_mul v1 a (zpow_nonneg zero_le_two _) v0.le)
      have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
        rw [av]
        exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -1 by norm_num))
          (le_trans (by norm_num [zpow_neg]) v1)
      have r := roundAt_mul_two_zpow k small big
      refine ⟨f, ?_, ?_⟩
      · rw [w, vs, eG, ← r]
        cases b
        · simp [sgr]
        · rw [show sgr true = -1 from rfl, neg_one_mul, neg_one_mul, Model.roundAt_neg]
          rfl
      · have e : |Real.Gamma (val x)| = v * 2 ^ k := by
          rw [eG, abs_mul, show |sgr b| = 1 by cases b <;> simp [sgr], one_mul,
            abs_of_pos (mul_pos v0 p)]
        rw [e]
        have a : (2 : ℝ) ^ k ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ one_le_two k2
        have c := mul_le_mul v2 a p.le (by norm_num)
        refine lt_of_le_of_lt (c.trans ?_) ov
        rw [show (1021 : ℤ) = ((1021 : ℕ) : ℤ) from rfl, zpow_natCast,
          show (1023 : ℕ) = 2 + 1021 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨fun _ => ⟨key.1, key.2.1⟩, fun h => absurd h (not_le.2 key.2.2)⟩

/-- **`_in`'s fast path.** -/
theorem tgInM_spec (nf : Bool) {x : Binary64} (fx : Fin64 x)
    (h106 : (2 : ℝ) ^ (-106 : ℤ) ≤ |val x|) (hlo : -184 < val x) (hhi : val x < TMD.tgammaTop)
    (hni : ∀ j : ℤ, val x ≠ j) {a : Binary64 × Binary64}
    (ha : EnclX a.1 a.2 (Real.Gamma (val x))) :
    EnclX (tgInM nf x a).1 (tgInM nf x a).2 (Real.Gamma (val x)) := by
  unfold tgInM
  by_cases hs : tgSkip x = true
  · rwa [ite_eq_left hs]
  rw [ite_eq_right hs]
  have R := fast_rep nf fx h106 hlo hhi hni (by simpa using hs)
  dsimp only
  by_cases t : (tgRange (tgFastP nf x).2.1 &&
      tgNear (tgFastP nf x).1.1 (tgFastP nf x).1.2) = true
  swap
  · rw [ite_eq_right t]; exact ha
  rw [ite_eq_left t]
  rw [Bool.and_eq_true] at t
  obtain ⟨tr, tn⟩ := t
  obtain ⟨fh, fl, v, b, k, ek, eb, eG, near, hl, h1, h2, kb, cases⟩ := R
  rw [ek] at tr
  obtain ⟨k1, k2⟩ := range_of kb tr
  set h := (tgFastP nf x).1.1 with hh
  set l := (tgFastP nf x).1.2 with hll
  have ah : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h| := le_trans (by norm_num [zpow_neg]) h1
  have fabs := Mathri.F64.abs_fin fh
  have vabs : val (ExecFloat.Binary.abs h) = |val h| := Mathri.F64.val_abs fh
  have vE : Fin64 tgE ∧ val tgE = (1 / 2 ^ 65 : ℚ) := of_decodes (by decide +kernel)
  have vE' : val tgE = 2 ^ (-65 : ℤ) := by rw [vE.2]; norm_num [zpow_neg]
  have prod : |val h| * 2 ^ (-65 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    refine (mul_le_mul h2 (zpow_le_zpow_right₀ one_le_two (show (-65 : ℤ) ≤ 0 by norm_num))
      (zpow_nonneg zero_le_two _) (by positivity)).trans ?_
    norm_num
  have fe : Fin64 (ExecFloat.Binary.abs h * tgE) :=
    mul_fin fabs vE.1 (by
      rw [vabs, vE', abs_of_nonneg (mul_nonneg (abs_nonneg _) (zpow_nonneg zero_le_two _))]
      exact prod)
  have ee : val (ExecFloat.Binary.abs h * tgE) = |val h| * 2 ^ (-65 : ℤ) := by
    have g : Model.roundAt fmt |val h| = |val h| := by
      rw [← vabs]; exact roundAt_of_onGrid (onGrid_val fabs)
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(|val h|)| := by
      rw [abs_abs]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) ah
    have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(|val h|) * 2 ^ (-65 : ℤ)| := by
      rw [abs_mul, abs_abs, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
      have h40 : (2 : ℝ) ^ (-40 : ℤ) ≤ |val h| := by
        rw [show (2 : ℝ) ^ (-40 : ℤ) = 1 / 2 ^ 40 by norm_num [zpow_neg]]; exact h1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h40 (zpow_nonneg zero_le_two _))
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [mul_val fe, vabs, vE', roundAt_mul_two_zpow _ n1 n2, g]
  have hl4 : |val l| ≤ |val h| / 4 :=
    hl.trans (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))
  have av : |v| ≤ |val h| * (1 + 1 / 2 ^ 40) := by
    have c := abs_sub_abs_le_abs_sub v (val h + val l)
    rw [abs_sub_comm] at c
    have d := abs_add_le (val h) (val l)
    have n := abs_nonneg v
    have m := abs_nonneg (val h)
    linarith only [near, hl, c, d, n, m]
  have width : |v| / 2 ^ 66 + 1 / 2 ^ 1074 ≤
      val (ExecFloat.Binary.abs h * tgE) * (1 - 1 / 2 ^ 52) := by
    rw [ee, show (2 : ℝ) ^ (-65 : ℤ) = 1 / 2 ^ 65 by norm_num [zpow_neg]]
    have tiny : (1 : ℝ) / 2 ^ 1074 ≤ |val h| / 2 ^ 80 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by positivity))
      norm_num
    have m := abs_nonneg (val h)
    linarith only [av, tiny, m]
  obtain ⟨fy, hy0, hn, hv, se⟩ := Mathri.Erf.erf_near fh fl fe near hl4 ah
    (le_trans h2 (by norm_num))
    (by rw [ee]; exact mul_nonneg (abs_nonneg _) (zpow_nonneg zero_le_two _)) width
    (by simpa only [tgNear, decide_eq_true_eq] using tn)
  have ok := endsOK_of_near fy hy0 hn hv se
  have E := enclX_ends ok
  have hn' := ok.2.2.2.2
  rw [ek, eb]
  rcases cases k1 k2 with ⟨rfl, rfl⟩ | ⟨v1, v2⟩
  · have eG' : Real.Gamma (val x) = v := by
      rw [eG, zpow_zero, mul_one]; exact one_mul _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, show sgw false = 0#64 from rfl,
      ite_eq_left (show (0#64 == 0#64) = true from rfl), eG']
    simp only [tgScale_zero]
    exact E
  · have S := enclX_scale E.1 hn' v1 v2 k1 k2 b
    rw [eG]
    cases b
    · rw [ite_eq_left (show (sgw false == 0#64) = true from rfl)]
      exact S
    · rw [ite_eq_right (show ¬(sgw true == 0#64) = true by decide)]
      exact S

end Mathri.Tgamma
