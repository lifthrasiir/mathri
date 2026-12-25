/-
The fast path of `mathri_rsqrt_in` with FMA, in round-to-nearest, on every positive normal `x`: the kernel
of `mathri_rsqrt_cr` (`Mathri.Rsqrt.F64.fastLetsIR`) on `y = x·4^-i` in `[1/2, 2)`, made from the word of
`x`, and the neighbour test (`Mathri.F64.NbrS`):

    p, tl                                 p + tl within 2^-101/√y of 1/√y (`fast_err`)
    w = half a unit of p, less a 2^-43rd part
    lo = (p + (tl - w))·2^-i;  hi = (p + (tl + w))·2^-i      (the exponent added to the word)
    [lo, hi] if they are neighbours in one binade, else slow(x)

The scaling costs four steps on words, beside the division, and spares a second program for the `x` whose
residuals would underflow, which a vector with lanes on both sides of the range would run too.

`slow` is a whole `rsqrt_in`, called cold: on the exact results (`x = 4^k`, where `lo = hi`), on about
one other input in `2^42`, next to a power of two, and on the other `x`.
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.Spec
public import Mathri.F64.NbrIR
public import Mathri.F64.Interval
public import Mathri.Promise.DualIn
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.Rsqrt.F64.Shell
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 2^-43`. -/
def wNbrR : BitVec 64 := 0x0350000000000400#64

/-- `y`, from the word of `x`. -/
def yW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits
  ((w &&& 0x001fffffffffffff#64) ||| 0x3fe0000000000000#64).toNat

/-- `-i` in the exponent field. -/
def kW (w : BitVec 64) : BitVec 64 := 0x1ff0000000000000#64 - ((w &&& 0x7fe0000000000000#64) >>> 1)

/-- `z` with `k` added to its word. -/
def addExp (z : Binary64) (k : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits (bits64 z + k).toNat

/-- The positive normal `x`, by the word. -/
def nRange (w : BitVec 64) : Prop :=
  (w - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat

instance (w : BitVec 64) : Decidable (nRange w) := inferInstanceAs (Decidable (_ < _))

/-- The ends for `y`. -/
def yEnds (y : Binary64) : Binary64 × Binary64 := nbrAB wNbrR (fP y) (fP y) (fTl y)

/-- The Lean model. -/
def fastInF (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if nRange (bits64 x) then
    nbrSelS (addExp (yEnds (yW (bits64 x))).1 (kW (bits64 x)),
      addExp (yEnds (yW (bits64 x))).2 (kW (bits64 x))) (slow x)
  else slow x

/-- The kernel and the test in the context `[k, y, w, x]`. -/
def inKerIR (slow : Fn1DI) (slowName : String) : Exp [.u64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [tl, q, p, s, t, k, y, w, x]
  fastLetsIR
  -- e: [e, tl, q, p, s, t, k, …]
  (.let_ (nbrHalfIR wNbrR (v# 2))
  -- lo: [lo, e, tl, q, p, s, t, k, …]
  (.let_ (.ofBits64 (.iadd (.bits64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))) (v# 6)))
  -- hi: [hi, lo, e, tl, q, p, s, t, k, y, w, x]
  (.let_ (.ofBits64 (.iadd (.bits64 (.add64 (v# 4) (.add64 (v# 2) (v# 1)))) (v# 7)))
    (nbrEndSIR (slow.cold slowName (v# 11))))))

/-- The program. -/
def fastInFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  -- w: [w, x]
  .let_ (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    -- y: [y, w, x]
    (.let_ (.ofBits64 (.or (.and (v# 0) (.word 0x001fffffffffffff#64)) (.word 0x3fe0000000000000#64)))
    -- k: [k, y, w, x]
    (.let_ (.isub (.word 0x1ff0000000000000#64) (.shr (.and (v# 1) (.word 0x7fe0000000000000#64)) 1))
      (inKerIR slow slowName)))
    (slow.cold slowName (v# 1)))⟩

private theorem inKer_eval (slow : Fn1DI) (slowName : String) (k w : BitVec 64) (y x : Binary64) :
    (inKerIR slow slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons k (.cons y (.cons w (.cons x .nil)))) =
      ((nbrSelS (addExp (yEnds y).1 k, addExp (yEnds y).2 k) (slow.run x)).1,
        (nbrSelS (addExp (yEnds y).1 k, addExp (yEnds y).2 k) (slow.run x)).2, ()) := by
  unfold inKerIR fastLetsIR nbrHalfIR
  simp only [Exp.evalP, Env.get]
  rw [nbrEndSIR_eval (z := slow.run x) _ _ _ rfl]
  rfl

private theorem pair_eta (p : Binary64 × Binary64) :
    (((p.1, p.2, ()) : Binary64 × Binary64 × Unit).1, ((p.1, p.2, ()) : Binary64 × Binary64 × Unit).2.1) =
      p := rfl

theorem fastInFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (fastInFn slow slowName name).run x = fastInF slow.run x := by
  unfold fastInFn fastInF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, inKer_eval, decide_eq_true_eq]
  by_cases h : nRange (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h)]
    unfold yW kW bits64
    exact pair_eta _
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-! ## Words -/

private theorem val_nw {n : ℕ} (h1 : 2 ^ 52 ≤ n) (h2 : n < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = wordAbs n := by
  have f := fin_of_word (n := n) (by omega)
  have b := bits_lt64 n (by omega)
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [b]; omega), b, wordVal, ite_eq_right (by omega)]

private theorem wordAbs_shift {a b : ℕ} {k : ℤ} (h1 : a % 2 ^ 52 = b % 2 ^ 52)
    (h2 : ((b / 2 ^ 52 : ℕ) : ℤ) = ((a / 2 ^ 52 : ℕ) : ℤ) + k) :
    wordAbs b = wordAbs a * 2 ^ k := by
  unfold wordAbs
  rw [h1, h2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem yw_toNat (w : BitVec 64) :
    ((w &&& 0x001fffffffffffff#64) ||| 0x3fe0000000000000#64).toNat =
      1022 * 2 ^ 52 + w.toNat % 2 ^ 53 := by
  rw [BitVec.toNat_or, BitVec.toNat_and,
    show (0x001fffffffffffff#64).toNat = 2 ^ 53 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x3fe0000000000000#64).toNat = 2 ^ 53 * 511 from rfl, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), show 2 ^ 53 * 511 = 1022 * 2 ^ 52 by norm_num]

private theorem kw_toNat {w : BitVec 64} (h : w.toNat < 2 ^ 63) :
    (kW w).toNat = (2 ^ 64 + 511 * 2 ^ 52 - w.toNat / 2 ^ 53 * 2 ^ 52) % 2 ^ 64 := by
  have e : w.toNat &&& ((2 ^ 10 - 1) <<< 53) = ((w.toNat >>> 53) &&& (2 ^ 10 - 1)) <<< 53 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : 53 ≤ i
    · simp only [hi, decide_true, Bool.true_and, Nat.add_sub_cancel' hi]
    · simp only [hi, decide_false, Bool.false_and, Bool.and_false]
  unfold kW
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_and,
    show (0x7fe0000000000000#64).toNat = (2 ^ 10 - 1) <<< 53 from rfl, e,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, show (0x1ff0000000000000#64).toNat = 511 * 2 ^ 52 from rfl]
  omega

private theorem nRange_iff {w : BitVec 64} (h : nRange w) :
    2 ^ 52 ≤ w.toNat ∧ w.toNat < 2047 * 2 ^ 52 := by
  unfold nRange at h
  rw [BitVec.toNat_sub, show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x7fe0000000000000#64).toNat = 2046 * 2 ^ 52 from rfl] at h
  have := w.isLt
  omega

/-- The test does not see an exponent added to both words. -/
private theorem nbrOKS_shift {lo hi : Binary64} {k : BitVec 64} (hk : k.toNat % 2 ^ 52 = 0)
    (h : nbrOKS (addExp lo k) (addExp hi k)) : nbrOKS lo hi := by
  have b : ∀ z : Binary64, bits64 (addExp z k) = bits64 z + k := fun z => by
    unfold addExp
    rw [bits64, bits_lt64 _ (bits64 z + k).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (((bits64 (addExp hi k) - bits64 (addExp lo k) + 1#64) &&& 0xfffffffffffffffd#64) |||
    ((bits64 (addExp lo k) ^^^ bits64 (addExp hi k)) >>> 52)) = 0#64 at h
  change (((bits64 hi - bits64 lo + 1#64) &&& 0xfffffffffffffffd#64) |||
    ((bits64 lo ^^^ bits64 hi) >>> 52)) = 0#64
  rw [b, b] at h
  generalize bits64 lo = a at *
  generalize bits64 hi = c at *
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h
  rw [add_sub_add_right_eq_sub] at h1
  refine BitVec.or_eq_zero_iff.2 ⟨h1, ?_⟩
  rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at h2 ⊢
  have h3 := congrArg BitVec.toNat h2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow] at h3 ⊢
  rw [BitVec.toNat_add, BitVec.toNat_add] at h3
  have := a.isLt; have := c.isLt; have := k.isLt
  clear h h1 h2 b
  omega

/-- Neighbouring positive words enclose strictly what is between their values. -/
private theorem enclX_words {n : ℕ} {v : ℝ} (h1 : 2 ^ 52 ≤ n) (h2 : n + 1 < 2047 * 2 ^ 52)
    (hl : wordAbs n < v) (hh : v < wordAbs (n + 1)) :
    EnclX (ExecFloat.Binary.ofNatBits n) (ExecFloat.Binary.ofNatBits (n + 1)) v := by
  obtain ⟨f1, v1⟩ := val_nw h1 (by omega)
  obtain ⟨f2, v2⟩ := val_nw (n := n + 1) (by omega) h2
  have b1 := bits_lt64 n (by omega)
  have b2 := bits_lt64 (n + 1) (by omega)
  have p : 0 < wordAbs n := (two_zpow_pos _).trans_le (wordAbs_bounds n).1
  have gap : ∀ z : Binary64, Fin64 z → wordAbs n < val z → val z < wordAbs (n + 1) → False :=
    fun z fz z1 z2 => by
      have z0 := word_pos fz (p.trans z1)
      have a := word_lt_of_val f1 fz (by rw [b1]; omega) (by omega) (by rw [v1]; exact z1)
      have b := word_lt_of_val fz f2 (by omega) (by rw [b2]; omega) (by rw [v2]; exact z2)
      rw [b1] at a; rw [b2] at b; omega
  refine ⟨⟨.inr ⟨f1, by rw [v1]; exact hl.le⟩, .inr ⟨f2, by rw [v2]; exact hh.le⟩, fun z fz k1 k2 => ?_⟩,
    fun _ z fz k => gap z fz (by rw [k]; exact hl) (by rw [k]; exact hh),
    fun _ _ k => absurd k (by rw [v1]; exact p.ne'),
    fun k => absurd (p.trans hl) (not_lt.2 k.le)⟩
  rcases k1 with k1 | ⟨-, k1⟩
  · exact absurd (k1 ▸ f1) (by decide)
  rcases k2 with k2 | ⟨-, k2⟩
  · exact absurd (k2 ▸ f2) (by decide)
  exact gap z fz (by rwa [← v1]) (by rwa [← v2])

/-- **Scaling the ends**: neighbours around `v` in `[2/3, 3/2]`, with the exponent moved by `k`. -/
private theorem enclX_scale {lo hi : Binary64} {v : ℝ} {k : BitVec 64} {j : ℕ} (hj : j ≤ 1023)
    (hk : k.toNat = (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) (h : EnclX lo hi v)
    (hn : nbrOKS lo hi) (v1 : 2 / 3 ≤ v) (v2 : v ≤ 3 / 2) :
    EnclX (addExp lo k) (addExp hi k) (v * 2 ^ (511 - (j : ℤ))) := by
  obtain ⟨he, hd⟩ := nbrOKS_words hn
  obtain ⟨⟨hl, hh, -⟩, hne, -, -⟩ := h
  have hlt := toNatBits_lt64 lo
  have hht := toNatBits_lt64 hi
  have bn : ExecFloat.Binary.toNatBits (ninf : Binary64) = 0xfff0000000000000 := bits_lt64 _ (by norm_num)
  have fl : Fin64 lo := by
    rcases hl with hl | hl
    · subst hl
      rcases hh with hh | hh
      · subst hh; rw [pinf_bits, bn] at he; norm_num at he
      · have := (fin_iff_word64 hi).1 hh.1; rw [bn] at he; omega
    · exact hl.1
  have fh : Fin64 hi := (fin_iff_word64 hi).2 (by have := (fin_iff_word64 lo).1 fl; omega)
  have ne : lo ≠ hi := by rintro rfl; omega
  have hl' : val lo < v := by
    rcases hl with hl | hl
    · exact absurd (hl ▸ fl) (by decide)
    · exact lt_of_le_of_ne hl.2 (hne ne lo fl)
  have hh' : v < val hi := by
    rcases hh with hh | hh
    · exact absurd (hh ▸ fh) (by decide)
    · exact lt_of_le_of_ne hh.2 (hne ne hi fh).symm
  obtain ⟨-, w1⟩ := word_pos fh (by linarith only [hh', v1])
  have vh := val_eq_wordVal fh (by omega)
  have vl := val_eq_wordVal fl (by omega)
  obtain ⟨n, hN⟩ : ∃ n, n = ExecFloat.Binary.toNatBits lo := ⟨_, rfl⟩
  obtain ⟨m, hM⟩ : ∃ m, m = ExecFloat.Binary.toNatBits hi := ⟨_, rfl⟩
  have e1 : addExp lo k = ExecFloat.Binary.ofNatBits (bits64 lo + k).toNat := rfl
  have e2 : addExp hi k = ExecFloat.Binary.ofNatBits (bits64 hi + k).toNat := rfl
  rw [e1, e2, BitVec.toNat_add, BitVec.toNat_add, bits64, bits64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hk]
  rw [← hN] at vl hlt he hd ⊢
  rw [← hM] at vh hht he hd w1 ⊢
  have hmn : m = n + 1 := by
    rcases hd with hd | hd
    · exact hd
    · have := (wordVal_lt (show m < n by omega)).le
      rw [← vl, ← vh] at this
      linarith only [this, hl', hh']
  have n1 : 1022 * 2 ^ 52 ≤ n := by
    by_contra hc
    have := wordVal_le (show m ≤ 1022 * 2 ^ 52 by omega)
    rw [← vh, wordVal, ite_eq_right (by norm_num), show wordAbs (1022 * 2 ^ 52) = 1 / 2 by
      unfold wordAbs; norm_num] at this
    linarith only [this, hh', v1]
  have n2 : n < 1024 * 2 ^ 52 := by
    by_contra hc
    have := wordVal_le (not_lt.1 hc)
    rw [← vl, wordVal, ite_eq_right (by norm_num), show wordAbs (1024 * 2 ^ 52) = 2 by
      unfold wordAbs; norm_num] at this
    linarith only [this, hl', v2]
  rw [wordVal, ite_eq_right (by omega)] at vl vh
  subst hmn
  have a1 : (n % 2 ^ 64 + (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) % 2 ^ 64 =
      n + 511 * 2 ^ 52 - j * 2 ^ 52 := by omega
  have a2 : ((n + 1) % 2 ^ 64 + (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64) % 2 ^ 64 =
      n + 511 * 2 ^ 52 - j * 2 ^ 52 + 1 := by omega
  rw [a1, a2]
  have hp := two_zpow_pos (511 - (j : ℤ))
  refine enclX_words (by omega) (by omega) ?_ ?_
  · rw [wordAbs_shift (a := n) (k := 511 - (j : ℤ)) (by omega) (by omega), ← vl]
    exact mul_lt_mul_of_pos_right hl' hp
  · rw [wordAbs_shift (a := n + 1) (k := 511 - (j : ℤ)) (by omega) (by omega), ← vh]
    exact mul_lt_mul_of_pos_right hh' hp

/-! ## The promise -/

/-- The ends for `y` in `[1/2, 2)`. -/
private theorem yEnds_encl {y : Binary64} (fy : Fin64 y) (h1 : 1 / 2 ≤ val y) (h2 : val y ≤ 2)
    (h : nbrOKS (yEnds y).1 (yEnds y).2) : EnclX (yEnds y).1 (yEnds y).2 (rsqrtR (val y)) := by
  have hpos : 0 < val y := by linarith only [h1]
  obtain ⟨fp, ft, e, bt, bp⟩ := fast_err fy
    ((show (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 by norm_num).trans h1)
    (h2.trans (show (2 : ℝ) ≤ 2 ^ (1000 : ℤ) by norm_num))
  obtain ⟨r1, r2⟩ := rsqrt_range fy hpos
  set Y := rsqrtR (val y)
  have hY0 : 0 < Y := (two_zpow_pos _).trans_le r1
  have bp' := abs_le.1 bp
  have p1 : Y * (1 - 1 / 2 ^ 40) ≤ val (fP y) := by linarith only [bp'.1, hY0]
  have p2 : val (fP y) ≤ Y * (1 + 1 / 2 ^ 40) := by linarith only [bp'.2, hY0]
  have p0 : 0 < val (fP y) := lt_of_lt_of_le (by linarith only [hY0]) p1
  have hap : |val (fP y)| = val (fP y) := abs_of_pos p0
  refine nbr_ab (D := 1024) (ε := 1 / 2 ^ 100) (κ := 1 / 2 ^ 51) (by decide)
    (by norm_num) (by norm_num) fp fp ft ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ h
  · rw [hap]
    have k : (2 : ℝ) ^ (-900 : ℤ) * 2 ≤ 2 ^ (-512 : ℤ) := by norm_num
    linarith only [k, r1, p1, hY0]
  · linarith only [abs_nonneg (val (fP y))]
  · rw [hap]
    have k : (2 : ℝ) ^ (537 : ℤ) * 2 ≤ 2 ^ (1001 : ℤ) := by norm_num
    linarith only [k, r2, p2, hY0]
  · rw [hap]; linarith only [bt, p1, hY0]
  · rw [hap]; linarith only [e, p1, hY0]
  · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-- In the range `x` is positive and normal, and `y = x·4^(511 - j)`. -/
private theorem range_spec {x : Binary64} (h : nRange (bits64 x)) :
    Fin64 x ∧ 0 < val x ∧ ∃ j : ℕ, j ≤ 1023 ∧
      (kW (bits64 x)).toNat = (2 ^ 64 + 511 * 2 ^ 52 - j * 2 ^ 52) % 2 ^ 64 ∧
      Fin64 (yW (bits64 x)) ∧ 1 / 2 ≤ val (yW (bits64 x)) ∧ val (yW (bits64 x)) < 2 ∧
      rsqrtR (val x) = rsqrtR (val (yW (bits64 x))) * 2 ^ (511 - (j : ℤ)) := by
  obtain ⟨h1, h2⟩ := nRange_iff h
  have hb : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [bits64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hk := kw_toNat (w := bits64 x) (by omega)
  have hy := yw_toNat (bits64 x)
  rw [hb] at h1 h2 hk hy
  obtain ⟨fx, vx⟩ := val_nw h1 h2
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at fx vx
  obtain ⟨n, hn⟩ : ∃ n, n = ExecFloat.Binary.toNatBits x := ⟨_, rfl⟩
  rw [← hn] at h1 h2 hk hy vx
  obtain ⟨fy, vy⟩ := val_nw (n := 1022 * 2 ^ 52 + n % 2 ^ 53) (by omega) (by omega)
  have ey : yW (bits64 x) = ExecFloat.Binary.ofNatBits (1022 * 2 ^ 52 + n % 2 ^ 53) := by
    unfold yW; rw [hy]
  rw [ey]
  have b := wordAbs_bounds (1022 * 2 ^ 52 + n % 2 ^ 53)
  have p : 0 < wordAbs n := (two_zpow_pos _).trans_le (wordAbs_bounds n).1
  refine ⟨fx, by rw [vx]; exact p, n / 2 ^ 53, by omega, hk, fy, ?_, ?_, ?_⟩
  · rw [vy]
    refine le_trans ?_ b.1
    rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [vy]
    refine b.2.trans_le ?_
    calc _ ≤ (2 : ℝ) ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 := by norm_num
  · have e : wordAbs (1022 * 2 ^ 52 + n % 2 ^ 53) =
        wordAbs n * 2 ^ (2 * (511 - ((n / 2 ^ 53 : ℕ) : ℤ))) := wordAbs_shift (by omega) (by omega)
    rw [vx, vy, e]
    unfold rsqrtR
    have hp := two_zpow_pos (511 - ((n / 2 ^ 53 : ℕ) : ℤ))
    rw [two_mul, zpow_add₀ (by norm_num), ← sq, Real.sqrt_mul p.le, Real.sqrt_sq hp.le, mul_inv,
      mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]

/-- **The fast path encloses strictly**, given a slow path that does. -/
theorem fastInFn_spec {slow : Fn1DI} (hS : RsqrtSpec64In slow.run) (slowName name : String) :
    RsqrtSpec64In (fastInFn slow slowName name).run := by
  rw [show (fastInFn slow slowName name).run = fastInF slow.run from
    funext (fastInFn_run slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have hslow : ∀ {x : Binary64}, ¬ nRange (bits64 x) → fastInF slow.run x = slow.run x := fun h => by
    unfold fastInF; rw [ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · by_cases h : nRange (bits64 x)
    · unfold fastInF
      rw [ite_eq_left h]
      obtain ⟨-, -, j, hj, hk, fy, y1, y2, hr⟩ := range_spec h
      refine nbrSelS_enclX (fun hn => ?_) (hin x hx hpos)
      have hn' := nbrOKS_shift (by rw [hk]; clear * - hj; omega) hn
      have hy0 : 0 < Real.sqrt (val (yW (bits64 x))) := Real.sqrt_pos.2 (by linarith only [y1])
      rw [hr]
      refine enclX_scale hj hk (yEnds_encl fy y1 y2.le hn') hn' ?_ ?_
      · unfold rsqrtR
        rw [le_inv_comm₀ (by norm_num) hy0, Real.sqrt_le_left (by norm_num)]
        norm_num; linarith only [y2]
      · unfold rsqrtR
        rw [inv_le_comm₀ hy0 (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by norm_num; linarith only [y1])
    · rw [hslow h]; exact hin x hx hpos
  · rw [hslow (by unfold nRange zero64; decide)]; exact e1
  · rw [hslow (by unfold nRange nzero64; decide)]; exact e2
  · rw [hslow (by unfold nRange inf64; decide)]; exact e3
  · rw [hslow (fun h => absurd (range_spec h).2.1 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [hslow (by unfold nRange ninf64; decide)]; exact e5
  · rw [hslow (fun h => sp64_nan_not_fin hx (range_spec h).1)]; exact e6 x hx

end Mathri.Rsqrt.F64
