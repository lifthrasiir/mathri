/-
Subnormal results of the binary64 kernel of the binary32 powers. For `V` below `2^-126` with some room,
`V + 2^-126` lies in the first binade of the normal numbers, whose spacing `2^-149` is that of the subnormal
ones: it rounds to `RN(V) + 2^-126`, and a binary32 `z` there and `z - 2^-126` differ by `2^23` in their words
(`sub32`). So the tests of `Mathri.Pow.F32.CR.Fma.FastGate` on a binary64 next to `V + 2^-126` serve `V`
(`subRN`, `subEnds`).
-/
module

public import Mathri.Pow.F32.CR.Fma.FastGate
public import Mathri.Pow.Spec
public import Mathri.F32.Cut
import Mathri.Pow.F32.IN.Ends
import Mathri.F32.Interval
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- `z - 2^-126` for a `z` from `2^-126` up to `2^-125`. -/
def sub32 (z : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) - 0x00800000#32).toNat

private theorem mag_le {v : ℝ} (h0 : v ≠ 0) (h : |v| < 2 ^ (-125 : ℤ)) : magnitude binaryRadix v ≤ -125 := by
  refine magnitude_le_of_abs_lt_bpow binaryRadix v _ h0 ?_
  rw [F32.bpow_two]; exact h

private theorem cexp_low {v : ℝ} (h0 : v ≠ 0) (h : |v| < 2 ^ (-125 : ℤ)) :
    cexp binaryRadix (Model.fexpOf F32.fmt) v = -149 := by
  have := mag_le h0 h
  unfold cexp Model.fexpOf fltExp
  rw [F32.fmt_minSub, F32.fmt_frac]
  push_cast
  exact max_eq_right (by omega)

private theorem even_add (x : ℝ) {n : ℤ} (hn : Even n) : nearestEven (x + n) = nearestEven x + n := by
  unfold nearestEven
  simp only [Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]
  have : Even (⌊x⌋ + n) ↔ Even ⌊x⌋ := by rw [Int.even_add]; simp [hn]
  simp only [this]
  split_ifs <;> ring

/-- **The rounding of `V + 2^-126`.** -/
theorem roundAt_add_min {V : ℝ} (h0 : 0 < V) (h1 : V < 2 ^ (-126 : ℤ)) :
    Model.roundAt F32.fmt (V + 2 ^ (-126 : ℤ)) = Model.roundAt F32.fmt V + 2 ^ (-126 : ℤ) := by
  have p := two_zpow_pos (-126)
  have e : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
  have c1 := cexp_low (v := V + 2 ^ (-126 : ℤ)) (by linarith only [h0, p] : (0 : ℝ) < _).ne'
    (by rw [abs_of_pos (by linarith only [h0, p]), e]; linarith only [h1])
  have c2 := cexp_low (v := V) h0.ne' (by rw [abs_of_pos h0, e]; linarith only [h1, p])
  show Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) nearestEven (V + 2 ^ (-126 : ℤ)) =
    Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) nearestEven V + 2 ^ (-126 : ℤ)
  unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
  simp only
  rw [c1, c2]
  simp only [F32.bpow_two]
  have q : (2 : ℝ) ^ (-(-149) : ℤ) * 2 ^ (-126 : ℤ) = ((2 ^ 23 : ℤ) : ℝ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have q' : ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (-149 : ℤ) = 2 ^ (-126 : ℤ) := by norm_num
  rw [add_mul, mul_comm ((2 : ℝ) ^ (-126 : ℤ)) ((2 : ℝ) ^ (-(-149) : ℤ)), q, even_add _ (by decide), Int.cast_add, add_mul,
    q']

/-- The word of a `z` from `2^-126` up to `2^-125`. -/
private theorem first_binade {z : Binary32} (fz : F32.Fin32 z) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ F32.val z)
    (h2 : F32.val z ≤ 2 ^ (-125 : ℤ)) : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits z ∧
      ExecFloat.Binary.toNatBits z ≤ 2 ^ 24 ∧ F32.val z = ExecFloat.Binary.toNatBits z * 2 ^ (-149 : ℤ) := by
  obtain ⟨-, w2⟩ := F32.word_pos fz ((two_zpow_pos _).trans_le h1)
  have hv := F32.val_eq_wordVal fz (by omega)
  have e1 : F32.wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) := by unfold F32.wordVal F32.wordAbs32; norm_num
  have e2 : F32.wordVal (2 ^ 24) = 2 ^ (-125 : ℤ) := by unfold F32.wordVal F32.wordAbs32; norm_num
  generalize ExecFloat.Binary.toNatBits z = W at *
  rw [hv, ← e1] at h1
  rw [hv, ← e2] at h2
  have a1 : 2 ^ 23 ≤ W := by by_contra hc; exact absurd (F32.wordVal_lt (not_le.1 hc)) (not_lt.2 h1)
  have a2 : W ≤ 2 ^ 24 := by by_contra hc; exact absurd (F32.wordVal_lt (not_le.1 hc)) (not_lt.2 h2)
  refine ⟨a1, a2, ?_⟩
  rcases Nat.lt_or_eq_of_le a2 with g | g
  · rw [hv]; unfold F32.wordVal F32.wordAbs32
    rw [ite_eq_right (by omega), show W / 2 ^ 23 = 1 by omega, show 2 ^ 23 + W % 2 ^ 23 = W by omega]
    norm_num
  · rw [hv, g, e2]; norm_num

set_option maxRecDepth 8000 in
/-- `sub32` subtracts `2^-126`, and `2^23` on the words. -/
private theorem sub32_spec {z : Binary32} (fz : F32.Fin32 z) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ F32.val z)
    (h2 : F32.val z ≤ 2 ^ (-125 : ℤ)) : sub32 z = ExecFloat.Binary.ofNatBits
      (ExecFloat.Binary.toNatBits z - 2 ^ 23) ∧ F32.Fin32 (sub32 z) ∧
        F32.val (sub32 z) = F32.val z - 2 ^ (-126 : ℤ) := by
  obtain ⟨a1, a2, hv⟩ := first_binade fz h1 h2
  have e : sub32 z = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z - 2 ^ 23) := by
    have h : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z) - 0x00800000#32).toNat =
        ExecFloat.Binary.toNatBits z - 2 ^ 23 := by
      clear hv fz
      generalize ExecFloat.Binary.toNatBits z = W at *
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    unfold sub32
    rw [h]
  rw [e, hv]
  generalize ExecFloat.Binary.toNatBits z = W at *
  have f := F32.fin_of_word (n := W - 2 ^ 23) (by omega)
  refine ⟨rfl, f, ?_⟩
  have hb := F32.bits_lt32 (W - 2 ^ 23) (by omega)
  rw [F32.val_eq_wordVal f (by rw [hb]; omega), hb]
  have c : ((W - 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) = W * 2 ^ (-149 : ℤ) - 2 ^ (-126 : ℤ) := by
    rw [Nat.cast_sub a1]; norm_num; ring
  rw [← c]
  unfold F32.wordVal
  split_ifs with g
  · rfl
  · rw [show W - 2 ^ 23 = 2 ^ 23 by omega]; unfold F32.wordAbs32; norm_num

private theorem pow_split : (2 : ℝ) ^ (-125 : ℤ) = 2 ^ (-126 : ℤ) + 2 ^ (-126 : ℤ) := by norm_num

/-- **The rounding of a subnormal `V`** from a binary64 `g` next to it, by the test on an `e` next to `V + 2^-126`: its conversion to binary32 raises the exceptions of the result. -/
theorem subRN {V : ℝ} (V0 : 0 < V) (V1 : V < 2 ^ (-126 : ℤ)) {g e : Binary64} (fg : Fin64 g) (g0 : 0 < val g)
    (g1 : val g < 2 ^ (-126 : ℤ)) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val e) (fe : Fin64 e)
    (he : |val e - (val g + 2 ^ (-126 : ℤ))| ≤ 1 / 2 ^ 38 * val e)
    (hR : |val e - (V + 2 ^ (-126 : ℤ))| ≤ 1 / 2 ^ 38 * val e)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) + 0x10008000#64) &&&
      0x1fffffff#64).toNat) :
    F32.Fin32 (rndF g) ∧ F32.val (rndF g) = Model.roundAt F32.fmt V := by
  obtain ⟨fz, vz⟩ := rnd_spec fg (by
    rw [abs_of_pos g0]; exact g1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨fz, vz.trans ?_⟩
  have a := (gate_spec fe h1 he hg).trans (gate_spec fe h1 hR hg).symm
  rw [roundAt_add_min g0 g1, roundAt_add_min V0 V1] at a
  exact add_right_cancel a

set_option maxRecDepth 8000 in
/-- **The neighbours of a subnormal `V`** from a binary64 `e` next to `V + 2^-126`. -/
theorem subEnds {V : ℝ} (V1 : V < 2 ^ (-126 : ℤ)) {e : Binary64} (fe : Fin64 e)
    (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val e) (h2 : val e ≤ 2 ^ (127 : ℤ))
    (hR : |val e - (V + 2 ^ (-126 : ℤ))| ≤ 1 / 2 ^ 38 * val e)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) + 0x8000#64) &&&
      0x1fffffff#64).toNat) : F32.EnclX (sub32 (F32.cutEnds e).1) (sub32 (F32.cutEnds e).2) V := by
  obtain ⟨fl, fh, M, J, hM, hJ, hl, hh, k1, k2⟩ := F32.cut_adj fe h1 h2 hR hg
  have hM' : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast hM
  have hJ0 := two_zpow_pos J
  have p149 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 23 * 2 ^ (-149 : ℤ) := by norm_num
  have p125 := pow_split
  have q := two_zpow_pos (-149)
  have J1 : J = -149 := by
    by_contra hc
    have a : (2 : ℝ) ^ (-148 : ℤ) ≤ 2 ^ J := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have b := mul_le_mul hM' a (two_zpow_pos _).le (le_trans (by norm_num) hM')
    rw [← hl, show (2 : ℝ) ^ (-148 : ℤ) = 2 * 2 ^ (-149 : ℤ) by norm_num] at b
    linarith only [b, k1, V1, p149]
  rw [J1] at hl hh
  have M2 : M + 1 ≤ 2 ^ 24 := by
    have : (M : ℝ) * 2 ^ (-149 : ℤ) < 2 ^ 24 * 2 ^ (-149 : ℤ) := by
      rw [← hl]; linarith only [k1, V1, p149]
    have : (M : ℝ) < 2 ^ 24 := lt_of_mul_lt_mul_right this q.le
    have : M < 2 ^ 24 := by exact_mod_cast this
    omega
  have M2' : (M : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast M2
  have l1 := mul_le_mul_of_nonneg_right hM' q.le
  have l2 := mul_le_mul_of_nonneg_right M2' q.le
  rw [← hl, ← p149] at l1
  rw [← hh] at l2
  have t : F32.val (F32.cutEnds e).2 ≤ 2 ^ (-125 : ℤ) := by linarith only [l2, p149, p125]
  obtain ⟨s1, f1, v1⟩ := sub32_spec fl l1 (by linarith only [k1, k2, t])
  obtain ⟨s2, f2, v2⟩ := sub32_spec fh (by linarith only [k1, k2, l1]) t
  obtain ⟨a1, a2, w1⟩ := first_binade fl l1 (by linarith only [k1, k2, t])
  obtain ⟨b1, b2, w2⟩ := first_binade fh (by linarith only [k1, k2, l1]) t
  have eW : ExecFloat.Binary.toNatBits (F32.cutEnds e).2 = ExecFloat.Binary.toNatBits (F32.cutEnds e).1 + 1 := by
    rw [hl] at w1
    rw [hh] at w2
    have c1 := mul_right_cancel₀ q.ne' w1
    have c2 := mul_right_cancel₀ q.ne' w2
    rw [c1] at c2
    exact_mod_cast c2.symm
  rw [eW, Nat.sub_add_comm a1] at s2
  rw [s1] at v1 ⊢
  rw [s2] at v2 ⊢
  exact enclX_step (by omega) (by rw [v1]; linarith only [k1]) (.inr (by rw [v2]; linarith only [k2]))

end Mathri.Pow.F32.Fast
