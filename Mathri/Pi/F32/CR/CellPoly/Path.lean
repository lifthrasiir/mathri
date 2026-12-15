/-
The reduced path of the CellPoly `sinpif` and `cospif` in any mode `m`: for a finite binary32 `x`
with `A = |x|` zero or in `[2^-29, 2^23)`, the reduced argument `r` (`pcRS`, `pcRC`) is a binary64
in `[0, 1/2]`, a multiple of `2^-52`, given by some `K` within 1 of `A`, and the sign word
(`pcSgS`, `pcSgC`) gives the sign of `f(x)` against `sin(πr)`:

    sin(πx) = sgn(pcSgS)·sin(πr),   cos(πx) = sgn(pcSgC)·sin(πr)

(`pcSin_path`, `pcCos_path`). The sign word is the XOR of the sign of `x`, the parity of `K` (the
low bit of `s`) and the sign of `u` (`sinpi`) or `v` (`cospi`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Red
import Mathri.F32.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The sign of a sign word: `-1` for `1`, else `1`. -/
noncomputable def pcSgn (sg : BitVec 32) : ℝ := if sg = 1#32 then -1 else 1

private theorem sgn_xor {a b : BitVec 32} (ha : a = 0#32 ∨ a = 1#32) (hb : b = 0#32 ∨ b = 1#32) :
    pcSgn (a ^^^ b) = pcSgn a * pcSgn b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [pcSgn]

private theorem xor_bit {a b : BitVec 32} (ha : a = 0#32 ∨ a = 1#32) (hb : b = 0#32 ∨ b = 1#32) :
    a ^^^ b = 0#32 ∨ a ^^^ b = 1#32 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem zero64 : Fin64 (ExecFloat.Binary.ofNatBits 0 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
  have h := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at h; exact h

/-- The word of `u < 0`. -/
private theorem lt0_bit {u : Binary64} (hu : Fin64 u) :
    (if u < (ExecFloat.Binary.ofNatBits 0 : Binary64) then 1#32 else 0#32) =
      (if val u < 0 then 1#32 else 0#32) := by
  simp only [lt_iff hu zero64.1, zero64.2]

private theorem lt0_sgn (v : ℝ) :
    pcSgn (if v < 0 then 1#32 else 0#32) = if v < 0 then -1 else 1 := by
  split_ifs <;> simp [pcSgn]

private theorem lt0_isbit (v : ℝ) :
    (if v < 0 then 1#32 else 0#32) = 0#32 ∨ (if v < 0 then 1#32 else 0#32) = 1#32 := by
  split_ifs <;> simp

/-- The parity word of `K`. -/
private theorem par_eq (m : Mode) (x : Binary32) {K : ℤ}
    (h : ExecFloat.Binary.toNatBits (pcS m x) % 2 = (K % 2).toNat) :
    pcPar m x = BitVec.ofNat 32 (K % 2).toNat := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (K % 2).toNat < 2 := by omega
  simp only [pcPar, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem par_isbit (K : ℤ) :
    BitVec.ofNat 32 (K % 2).toNat = 0#32 ∨ BitVec.ofNat 32 (K % 2).toNat = 1#32 := by
  rcases Int.emod_two_eq_zero_or_one K with h | h <;> rw [h] <;> simp

private theorem par_sgn (K : ℤ) : pcSgn (BitVec.ofNat 32 (K % 2).toNat) = (-1 : ℝ) ^ K := by
  rcases Int.emod_two_eq_zero_or_one K with h | h
  · rw [h, Even.neg_one_zpow (Int.even_iff.2 h)]; simp [pcSgn]
  · rw [h, Odd.neg_one_zpow (Int.odd_iff.2 h)]; simp [pcSgn]

/-- The sign bit of `x`'s word, and the sign of `x`. -/
private theorem xbit (x : Binary32) (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 0#32 ∧ 0 ≤ F32.val x) ∨
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32 ∧ F32.val x ≤ 0) := by
  have hw := F32.bits32_lt x
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x hx
  have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x / 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]
  rw [e]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with hb | hb
  · rw [Nat.div_eq_of_lt hb]; exact Or.inl ⟨rfl, h1 hb⟩
  · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]; exact Or.inr ⟨rfl, h2 hb⟩

private theorem xbit_isbit (x : Binary32) (hx : F32.Fin32 x) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 0#32 ∨
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32 := by
  rcases xbit x hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem xbit_sin (x : Binary32) (hx : F32.Fin32 x) :
    Real.sin (Real.pi * F32.val x) =
      pcSgn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31) *
        Real.sin (Real.pi * |F32.val x|) := by
  rcases xbit x hx with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  · rw [abs_of_nonneg h]; simp [pcSgn]
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]; simp [pcSgn]

/-- **`sinpi`'s path.** -/
theorem pcSin_path (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x|) (h23 : |F32.val x| < 2 ^ 23) :
    Fin64 (pcRS m x) ∧ 0 ≤ val (pcRS m x) ∧ val (pcRS m x) ≤ 1 / 2 ∧
      (∃ k : ℤ, val (pcRS m x) = k * 2 ^ (-52 : ℤ)) ∧
      (∃ K : ℤ, |(|F32.val x|) - K| ≤ 1 ∧
        val (pcRS m x) = 1 / 2 - abs (1 / 2 - |(|F32.val x|) - K|)) ∧
      Real.sin (Real.pi * F32.val x) =
        pcSgn (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) *
          Real.sin (Real.pi * val (pcRS m x)) := by
  obtain ⟨K, -, hK, hpar, n, hn, ht, huf, huv⟩ := pcRed_spec m hx hA h23
  obtain ⟨-, hvv, hrf, hrv, -, -, hk, -⟩ := pcFold_spec m hn huf huv
  rw [← ht] at huv
  have hr : val (pcRS m x) = 1 / 2 - abs (1 / 2 - |(|F32.val x|) - K|) := by rw [hrv, hvv, huv]
  have hu1 : |(|F32.val x|) - K| ≤ 1 := hK
  have ha1 := abs_nonneg ((|F32.val x|) - K)
  have hb := abs_nonneg (1 / 2 - |(|F32.val x|) - K|)
  have hb2 : abs (1 / 2 - |(|F32.val x|) - K|) ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hrf, by rw [hr]; linarith, by rw [hr]; linarith, hk, ⟨K, hK, hr⟩, ?_⟩
  have hxb := xbit_isbit x hx
  have hs := (pc_shift (|F32.val x|) ((|F32.val x|) - K) K (by ring)).1
  rw [pc_sin_fold hK, ← hr] at hs
  unfold pcSgS
  rw [lt0_bit huf, sgn_xor (xor_bit hxb (by rw [par_eq m x hpar]; exact par_isbit K))
      (lt0_isbit _), sgn_xor hxb (by rw [par_eq m x hpar]; exact par_isbit K), par_eq m x hpar,
    par_sgn, lt0_sgn, huv, xbit_sin x hx, hs]
  ring

/-- **`cospi`'s path.** -/
theorem pcCos_path (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x|) (h23 : |F32.val x| < 2 ^ 23) :
    Fin64 (pcRC m x) ∧ 0 ≤ val (pcRC m x) ∧ val (pcRC m x) ≤ 1 / 2 ∧
      (∃ k : ℤ, val (pcRC m x) = k * 2 ^ (-52 : ℤ)) ∧
      (∃ K : ℤ, |(|F32.val x|) - K| ≤ 1 ∧
        val (pcRC m x) = abs (1 / 2 - |(|F32.val x|) - K|)) ∧
      Real.cos (Real.pi * F32.val x) =
        pcSgn (pcSgC m x) * Real.sin (Real.pi * val (pcRC m x)) := by
  obtain ⟨K, -, hK, hpar, n, hn, ht, huf, huv⟩ := pcRed_spec m hx hA h23
  obtain ⟨hvf, hvv, -, -, -, hrv, -, hk⟩ := pcFold_spec m hn huf huv
  rw [← ht] at huv
  have hr : val (pcRC m x) = abs (1 / 2 - |(|F32.val x|) - K|) := by rw [hrv, hvv, huv]
  have ha1 := abs_nonneg ((|F32.val x|) - K)
  have hb := abs_nonneg (1 / 2 - |(|F32.val x|) - K|)
  have hb2 : abs (1 / 2 - |(|F32.val x|) - K|) ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨by rw [pcRC]; exact (pcAbs_spec hvf).1, by rw [hr]; exact hb, by rw [hr]; exact hb2,
    hk, ⟨K, hK, hr⟩, ?_⟩
  have hs := (pc_shift (|F32.val x|) ((|F32.val x|) - K) K (by ring)).2
  rw [pc_cos_fold ((|F32.val x|) - K)] at hs
  have hc : Real.cos (Real.pi * F32.val x) = Real.cos (Real.pi * |F32.val x|) := by
    rcases abs_choice (F32.val x) with e | e <;> rw [e]
    rw [mul_neg, Real.cos_neg]
  unfold pcSgC
  rw [lt0_bit hvf, sgn_xor (by rw [par_eq m x hpar]; exact par_isbit K) (lt0_isbit _),
    par_eq m x hpar, par_sgn, lt0_sgn, hvv, huv, hc, hs, hr]
  ring

private theorem xor3 {b1 b2 b3 : ℕ} (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) :
    BitVec.ofNat 32 b1 ^^^ BitVec.ofNat 32 b2 ^^^ BitVec.ofNat 32 b3 =
      BitVec.ofNat 32 ((b1 + b2 + b3) % 2) := by
  interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;> decide

/-- **`tanpi`'s path**: both reductions from one `K`, `|x|` rounded down or up, the sign words
of `sin(πx)` and `cos(πx)`, and `sinpi`'s sign word by the bits. -/
theorem pcTan_path (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hA : |F32.val x| = 0 ∨ 2 ^ (-29 : ℤ) ≤ |F32.val x|) (h24 : |F32.val x| < 2 ^ 24) :
    ∃ K : ℤ, |(|F32.val x|) - K| ≤ 1 ∧ |F32.val x| - K < 1 ∧
      Fin64 (pcRS m x) ∧ Fin64 (pcRC m x) ∧
      val (pcRS m x) = 1 / 2 - abs (1 / 2 - |(|F32.val x|) - K|) ∧
      val (pcRC m x) = abs (1 / 2 - |(|F32.val x|) - K|) ∧
      (∃ k : ℤ, val (pcRS m x) = k * 2 ^ (-52 : ℤ)) ∧
      (∃ k : ℤ, val (pcRC m x) = k * 2 ^ (-52 : ℤ)) ∧
      Real.sin (Real.pi * F32.val x) =
        pcSgn (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) *
          Real.sin (Real.pi * val (pcRS m x)) ∧
      Real.cos (Real.pi * F32.val x) = pcSgn (pcSgC m x) * Real.sin (Real.pi * val (pcRC m x)) ∧
      (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ^^^ pcSgC m x = 0#32 ∨
        pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ^^^ pcSgC m x = 1#32) ∧
      pcSgn (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ^^^ pcSgC m x) =
        pcSgn (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) * pcSgn (pcSgC m x) ∧
      pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
        BitVec.ofNat 32 ((ExecFloat.Binary.toNatBits x / 2 ^ 31 + (K % 2).toNat +
          (if |F32.val x| - K < 0 then 1 else 0)) % 2) := by
  obtain ⟨K, -, hK, hlt, hpar, n, hn, ht, huf, huv⟩ := pcRed_spec_lt m hx hA h24
  obtain ⟨hvf, hvv, hrf, hrv, hcf, hcv, hks, hkc⟩ := pcFold_spec m hn huf huv
  rw [← ht] at huv
  have hr : val (pcRS m x) = 1 / 2 - abs (1 / 2 - |(|F32.val x|) - K|) := by rw [hrv, hvv, huv]
  have hrc : val (pcRC m x) = abs (1 / 2 - |(|F32.val x|) - K|) := by rw [hcv, hvv, huv]
  have hxb' := xbit_isbit x hx
  have hsin : Real.sin (Real.pi * F32.val x) =
      pcSgn (pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) *
        Real.sin (Real.pi * val (pcRS m x)) := by
    have hs := (pc_shift (|F32.val x|) ((|F32.val x|) - K) K (by ring)).1
    rw [pc_sin_fold hK, ← hr] at hs
    unfold pcSgS
    rw [lt0_bit huf, sgn_xor (xor_bit hxb' (by rw [par_eq m x hpar]; exact par_isbit K))
        (lt0_isbit _), sgn_xor hxb' (by rw [par_eq m x hpar]; exact par_isbit K), par_eq m x hpar,
      par_sgn, lt0_sgn, huv, xbit_sin x hx, hs]
    ring
  have hcos : Real.cos (Real.pi * F32.val x) =
      pcSgn (pcSgC m x) * Real.sin (Real.pi * val (pcRC m x)) := by
    have hs := (pc_shift (|F32.val x|) ((|F32.val x|) - K) K (by ring)).2
    rw [pc_cos_fold ((|F32.val x|) - K)] at hs
    have hc : Real.cos (Real.pi * F32.val x) = Real.cos (Real.pi * |F32.val x|) := by
      rcases abs_choice (F32.val x) with e | e <;> rw [e]
      rw [mul_neg, Real.cos_neg]
    unfold pcSgC
    rw [lt0_bit hvf, sgn_xor (by rw [par_eq m x hpar]; exact par_isbit K) (lt0_isbit _),
      par_eq m x hpar, par_sgn, lt0_sgn, hvv, huv, hc, hs, hrc]
    ring
  have hw := F32.bits32_lt x
  have hxb : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x / 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega)]
  have hS : pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
      BitVec.ofNat 32 ((ExecFloat.Binary.toNatBits x / 2 ^ 31 + (K % 2).toNat +
        (if |F32.val x| - K < 0 then 1 else 0)) % 2) := by
    unfold pcSgS
    rw [lt0_bit huf, huv, par_eq m x hpar, hxb,
      show (if |F32.val x| - K < 0 then 1#32 else 0#32) =
        BitVec.ofNat 32 (if |F32.val x| - K < 0 then 1 else 0) by split_ifs <;> rfl]
    exact xor3 (by omega) (by omega) (by split_ifs <;> omega)
  have hSb : pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = 0#32 ∨
      pcSgS m x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = 1#32 := by
    rw [hS]
    rcases Nat.mod_two_eq_zero_or_one ((ExecFloat.Binary.toNatBits x / 2 ^ 31 + (K % 2).toNat +
        (if |F32.val x| - K < 0 then 1 else 0))) with e | e <;> rw [e]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hCb : pcSgC m x = 0#32 ∨ pcSgC m x = 1#32 := by
    unfold pcSgC
    rw [lt0_bit hvf, par_eq m x hpar]
    exact xor_bit (par_isbit K) (lt0_isbit _)
  refine ⟨K, hK, hlt, hrf, hcf, hr, hrc, hks, hkc, hsin, hcos,
    xor_bit hSb hCb, sgn_xor hSb hCb, hS⟩

end Mathri.Pi
