/-
The kernel of the CellPoly `sinf` and `cosf` (docs/cellpoly.md) against the function, for a finite
`x` with `|x| ≥ 2^-12` in any mode (`scpKer_spec`): `y` lies within
`(2^-48 - 2^-60)·|f(x)| + 2η` of `f(x)`.

`a/π + s0 = N + U` (`scpRed_out`, from `scpRedM_spec` or `scpPHM_spec`) gives
`f(x) = ±(-1)^N·sin(πU)` (`scpFun_eq`), the sign of `x` counting for sinf; the program flips the
sign of `q ≈ sin(πU)` (`scpTail_err`) by the same rule, on the bit 0 of the word `nb`. The
distance of binary32 values from the zeros of `sin` and `cos` (`Mathri.NoFma.hdist32`,
`hdistCos32`) keeps `π|U| ≥ 2^-30` (`scpU_lo`).
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Fn
public import Mathri.Sin.F32.CR.CellPoly.Core
import Mathri.Sin.F32.CR.CellPoly.Bits
import Mathri.Sin.F32.NoFma
import Mathri.Cos.F32.NoFma
import Mathri.F32.Sign
import Mathri.F64.Exact
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- The function: `cos` or `sin`. -/
noncomputable def scpFun (cos : Bool) (x : ℝ) : ℝ := if cos then Real.cos x else Real.sin x

/-- `f(x)` from the reduction `|x|/π + s0 = K + U`. -/
theorem scpFun_eq (cos : Bool) {x U : ℝ} {K : ℤ} (hU : U = |x| / Real.pi + scpS0 cos - K) :
    scpFun cos x = (if cos then 1 else if x < 0 then -1 else 1) * ((-1) ^ K * Real.sin (Real.pi * U)) := by
  have hp := Real.pi_pos.ne'
  have e : Real.sin (|x| + scpS0 cos * Real.pi) = (-1) ^ K * Real.sin (Real.pi * U) := by
    rw [← Real.sin_add_int_mul_pi]
    congr 1
    rw [hU]; field_simp; ring
  unfold scpFun scpS0 at *
  cases cos
  · simp only [Bool.false_eq_true, ite_false, zero_mul, add_zero] at e ⊢
    rw [← e]
    split_ifs with h
    · rw [abs_of_neg h, Real.sin_neg]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  · simp only [ite_true, one_mul] at e ⊢
    rw [← e, show 1 / 2 * Real.pi = Real.pi / 2 by ring, Real.sin_add_pi_div_two, Real.cos_abs]

/-- **`π|U| ≥ 2^-30`**: the distance of binary32 values from the zeros of `sin` (`kπ`, `k ≠ 0`)
and `cos` (odd multiples of `π/2`). -/
theorem scpU_lo (cos : Bool) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    {U : ℝ} {K : ℤ} (hU : U = |F32.val x| / Real.pi + scpS0 cos - K) :
    1 / 2 ^ 30 ≤ Real.pi * |U| := by
  have hp := Real.pi_pos
  set A := |F32.val x| with hA
  have e : Real.pi * |U| = |A - (K - scpS0 cos) * Real.pi| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, hU]; congr 1; field_simp; ring
  rw [e]
  have hsgn : ∀ k : ℝ, |A - k| = |F32.val x - (if F32.val x < 0 then -k else k)| := by
    intro k
    split_ifs with h
    · rw [hA, abs_of_neg h, show F32.val x - -k = -(-F32.val x - k) by ring, abs_neg]
    · rw [hA, abs_of_nonneg (not_lt.1 h)]
  unfold scpS0
  cases cos
  · simp only [Bool.false_eq_true, ite_false, sub_zero]
    by_cases hK : K = 0
    · rw [hK]; simp only [Int.cast_zero, zero_mul, sub_zero]
      rw [abs_of_nonneg (abs_nonneg _)]
      linarith only [hlo]
    · rw [hsgn]
      split_ifs
      · have := Mathri.NoFma.hdist32 x hx (-K) (by omega)
        push_cast at this; rw [neg_mul] at this; linarith only [this]
      · have := Mathri.NoFma.hdist32 x hx K hK; linarith only [this]
  · simp only [ite_true]
    rw [hsgn]
    have e2 : ((K : ℝ) - 1 / 2) * Real.pi = ((2 * K - 1 : ℤ) : ℝ) * (Real.pi / 2) := by
      push_cast; ring
    rw [e2]
    split_ifs
    · have := Mathri.NoFma.hdistCos32 x hx (-(2 * K - 1)) (by omega)
      rw [show (((-(2 * K - 1) : ℤ)) : ℝ) * (Real.pi / 2) = -(((2 * K - 1 : ℤ) : ℝ) * (Real.pi / 2))
        by push_cast; ring] at this
      exact this
    · exact Mathri.NoFma.hdistCos32 x hx (2 * K - 1) (by omega)

/-! ## The sign -/

theorem xor_bit (a s : BitVec 32) (hs : s = 0#32 ∨ s = 1#32) :
    ((a ^^^ s) &&& 1#32 = 1#32) ↔ ((a &&& 1#32 = 1#32) ↔ s = 0#32) := by
  rcases hs with rfl | rfl
  · simp
  · rw [Mathri.CellPoly.bv_xor_one]; simp

theorem and_one (a : BitVec 32) : (a &&& 1#32 = 1#32) ↔ a.toNat % 2 = 1 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_and, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod] at this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod, h]

/-- The sign word of sinf: `1` exactly for a negative `x`. -/
theorem scpSgn_spec (cos : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (scpSgn cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = 0#32 ∨
      scpSgn cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = 1#32) ∧
    (scpSgn cos (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = 0#32 ↔
      (cos = true ∨ 0 < F32.val x)) := by
  have hw := F32.bits32_lt x
  obtain ⟨hs1, hs2, -⟩ := F32.val_word_sign x hx
  unfold scpSgn
  cases cos
  · simp only [Bool.false_eq_true, ite_false, false_or]
    have ht : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31).toNat =
        ExecFloat.Binary.toNatBits x / 2 ^ 31 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt hw]
    by_cases hb : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [ht]; simp only [BitVec.toNat_ofNat]; omega
      rw [e]
      exact ⟨Or.inl rfl, by simp only [true_iff]; exact lt_of_le_of_ne (hs1 hb) (Ne.symm h0)⟩
    · have e : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) >>> 31 = 1#32 := by
        apply BitVec.eq_of_toNat_eq; rw [ht]; simp only [BitVec.toNat_ofNat]; omega
      rw [e]
      refine ⟨Or.inr rfl, ?_⟩
      have := hs2 (by omega)
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; linarith only [this, h]
  · simp

/-- The sign of `f(x)` against `sin(πU)`. -/
noncomputable def scpSign (cos : Bool) (x : ℝ) (K : ℤ) : ℝ :=
  (if cos then 1 else if x < 0 then -1 else 1) * (-1) ^ K

/-! ## The reduction, either path -/

/-- **The reduction**: the kernel is the tail on some `u` and `nb`, with `u` near
`U = |x|/π + s0 - K`, and the bit 0 of `nb` set exactly when `f(x) = -sin(πU)`. -/
theorem scpRed_out (m : Mode) (cos : Bool) (W : ScpWords) (hl0 : W.T0.length = 256)
    (hl1 : W.T1.length = 256) (hl2 : W.T2.length = 256) (hl3 : W.T3.length = 256)
    (hrows : ∀ b, 147 ≤ b → b ≤ 254 →
      crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    ∃ (K : ℤ) (u : Binary64) (nb : BitVec 32),
      scpKerM m cos W x = scpTailM m W.cs u nb ∧ Fin64 u ∧
      |(|F32.val x| / Real.pi + scpS0 cos - K)| ≤ 503907 / 1000000 ∧
      |val u - (|F32.val x| / Real.pi + scpS0 cos - K)| ≤
        (3 / 2 ^ 52 + 1 / 2 ^ 68) * |(|F32.val x| / Real.pi + scpS0 cos - K)| + 1 / 2 ^ 88 ∧
      (nb &&& 1#32 = 1#32 ↔ scpSign cos (F32.val x) K = -1) := by
  have h0 : F32.val x ≠ 0 := fun h => by rw [h, abs_zero] at hlo; norm_num at hlo
  obtain ⟨hs01, hs0⟩ := scpSgn_spec cos hx h0
  set ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  set sg := scpSgn cos ux
  have hw := F32.bits32_lt x
  have hab : (ux &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.word_abs_toNat _ hw
  have hbig : (BitVec.ofNat 32 wcpBig).toNat = 0x49800000 := rfl
  have hc := F32.word_cmp32 hx (c := 0x49800000) (by norm_num)
  have hwa : F32.wordAbs32 0x49800000 = 2 ^ 20 := by unfold F32.wordAbs32; norm_num
  rw [hwa] at hc
  -- the sign of f(x), in bits
  have hsign : ∀ (a : BitVec 32) (K : ℤ), (a.toNat : ℤ) % 2 = K % 2 →
      ((a ^^^ sg) &&& 1#32 = 1#32 ↔ scpSign cos (F32.val x) K = -1) := by
    intro a K haK
    rw [xor_bit a sg hs01, and_one]
    have hpar : (a.toNat % 2 = 1) ↔ K % 2 = 1 := by omega
    rw [hpar]
    unfold scpSign
    rcases Int.emod_two_eq_zero_or_one K with hK | hK
    · have e : ((-1 : ℝ)) ^ K = 1 := (Int.even_iff.2 hK).neg_one_zpow
      rw [e, mul_one]
      cases cos
      · simp only [Bool.false_eq_true, ite_false, false_or] at hs0 ⊢
        split_ifs with h
        · have : ¬ sg = 0#32 := fun h' => absurd (hs0.1 h') (not_lt.2 h.le)
          norm_num [hK, this]
        · have : sg = 0#32 := hs0.2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0))
          norm_num [hK, this]
      · have : sg = 0#32 := hs0.2 (Or.inl rfl)
        norm_num [hK, this]
    · have e : ((-1 : ℝ)) ^ K = -1 := (Int.odd_iff.2 hK).neg_one_zpow
      rw [e]
      cases cos
      · simp only [Bool.false_eq_true, ite_false, false_or] at hs0 ⊢
        split_ifs with h
        · have : ¬ sg = 0#32 := fun h' => absurd (hs0.1 h') (not_lt.2 h.le)
          norm_num [hK, this]
        · have : sg = 0#32 := hs0.2 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0))
          norm_num [hK, this]
      · have : sg = 0#32 := hs0.2 (Or.inl rfl)
        norm_num [hK, this]
  by_cases hb : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x49800000
  · -- the fast path
    have hlt := hc.1 hb
    obtain ⟨K, hpar, hfu, hUb, herr⟩ := scpRedM_spec m cos hx hlo hlt
    refine ⟨K, (scpRedM m cos x).1, (scpRedM m cos x).2.setWidth 32 ^^^ sg, ?_, hfu,
      hUb.trans (by norm_num), herr.trans (by unfold u; norm_num), ?_⟩
    · unfold scpKerM
      have hcond : (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat := by
        rw [hab, hbig]; exact hb
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd hcond h
    · apply hsign
      rw [BitVec.toNat_setWidth]
      omega
  · -- the Payne–Hanek path
    have hge : 2 ^ 20 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x49800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨N, hpar, hfu, hUb, herr⟩ := scpPHM_spec m cos Mathri.Real.piLo270_lt
      Mathri.Real.lt_piHi270 hl0 hl1 hl2 hl3 hrows hx hge
    refine ⟨N, (scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).1,
      (scpPHU m cos (crPHFM m W.T0 W.T1 W.T2 W.T3 ux)).2 ^^^ sg, ?_, hfu,
      hUb.trans (by norm_num), herr.trans ?_, ?_⟩
    · unfold scpKerM
      have hcond : ¬ (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wcpBig).toNat := by
        rw [hab, hbig]; exact hb
      dsimp only
      split_ifs with h
      · exact absurd h hcond
      · rfl
    · have := abs_nonneg (|F32.val x| / Real.pi + scpS0 cos - N)
      have e : 6 * u = 3 / 2 ^ 52 := by unfold u; norm_num
      rw [e]; nlinarith
    · exact hsign _ N (by rw [hpar]; omega)

theorem scpSign_cases (cos : Bool) (x : ℝ) (K : ℤ) :
    scpSign cos x K = 1 ∨ scpSign cos x K = -1 := by
  unfold scpSign
  rcases Int.even_or_odd K with h | h
  · rw [h.neg_one_zpow, mul_one]; split_ifs <;> simp
  · rw [h.neg_one_zpow]; split_ifs <;> simp

/-- The checks of the kernel's words, beside the instance's: the tables of the Payne–Hanek
reduction, the coefficients `cq` and the pieces `b :: rest` (`scpTail_err`). -/
structure ScpKerOK (W : ScpWords) (cq : List ℚ) (a : ScpAcc) (b : ℚ) (rest : List ℚ) : Prop where
  l0 : W.T0.length = 256
  l1 : W.T1.length = 256
  l2 : W.T2.length = 256
  l3 : W.T3.length = 256
  rows : ∀ b, 147 ≤ b → b ≤ 254 →
    crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true
  dec : List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ))
    (W.cs.map fun w => ExecFloat.Binary.ofNatBits w) cq
  pi : |Real.pi - a.p| ≤ a.ep
  poly : ∀ S : ℝ, 0 ≤ S → S ≤ (scpB : ℝ) ^ 2 →
    |scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) - scpTaylor a.p a.N S| ≤ a.d0 + a.d1 * S
  restNe : rest ≠ []
  pieces : scpPiecesOK cq a (b :: rest) = true
  b0 : b = 0
  last : scpB ^ 2 ≤ (b :: rest).getLast (by simp)

/-- **The kernel against `f(x)`**, for a finite `x` with `|x| ≥ 2^-12`, in any mode. -/
theorem scpKer_spec {W : ScpWords} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpKerOK W cq a b rest) (m : Mode) (cos : Bool) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (scpKerM m cos W x) ∧
      |val (scpKerM m cos W x) - scpFun cos (F32.val x)| ≤
        (1 / 2 ^ 48 - 1 / 2 ^ 60) * |scpFun cos (F32.val x)| + 2 * η ∧
      1 / 2 ^ 32 ≤ |scpFun cos (F32.val x)| := by
  obtain ⟨K, u, nb, heq, hfu, hUb, herr, hnb⟩ :=
    scpRed_out m cos W h.l0 h.l1 h.l2 h.l3 h.rows hx hlo
  set U := |F32.val x| / Real.pi + scpS0 cos - K with hU
  have hub : |val u| ≤ scpB := by
    have := abs_sub_abs_le_abs_sub (val u) U
    have h2 : (3 / 2 ^ 52 + 1 / 2 ^ 68 : ℝ) * |U| ≤ (3 / 2 ^ 52 + 1 / 2 ^ 68) * (503907 / 1000000) :=
      mul_le_mul_of_nonneg_left hUb (by norm_num)
    unfold scpB; push_cast
    linarith only [this, h2, herr, hUb]
  obtain ⟨hqf, hqe⟩ := scpTail_err m _ cq h.dec a h.pi h.poly b rest h.restNe h.pieces h.b0
    h.last hfu hub (hUb.trans (by norm_num)) (scpU_lo cos hx hlo hU) herr
  have hf : scpFun cos (F32.val x) = scpSign cos (F32.val x) K * Real.sin (Real.pi * U) := by
    rw [scpFun_eq cos hU, scpSign]; ring
  have hflo : 1 / 2 ^ 32 ≤ |scpFun cos (F32.val x)| := by
    rw [hf, abs_mul]
    have hs1 : |scpSign cos (F32.val x) K| = 1 := by
      rcases scpSign_cases cos (F32.val x) K with h | h <;> rw [h] <;> norm_num
    rw [hs1, one_mul]
    have h1 := (scp_sin_lower (U := U) (hUb.trans (by norm_num))).1
    have h2 := scpU_lo cos hx hlo hU
    have h3 := Real.pi_lt_four
    have h4 : 1 / 2 ^ 32 ≤ |U| := by nlinarith [abs_nonneg U]
    linarith only [h1, h4]
  refine (fun (H : Fin64 (scpKerM m cos W x) ∧ |val (scpKerM m cos W x) - scpFun cos (F32.val x)| ≤
      (1 / 2 ^ 48 - 1 / 2 ^ 60) * |scpFun cos (F32.val x)| + 2 * η) => ⟨H.1, H.2, hflo⟩) ?_
  rw [heq, hf]
  unfold scpTailM
  dsimp only
  split_ifs with hb
  · have hs := hnb.1 hb
    rw [hs]
    refine ⟨neg_fin hqf, ?_⟩
    rw [show val (-(ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m)
        (W.cs.map fun w => ExecFloat.Binary.ofNatBits w)) m)) =
        -val (ExecFloat.Binary.mul u (scpEstM m (ExecFloat.Binary.mul u u m)
        (W.cs.map fun w => ExecFloat.Binary.ofNatBits w)) m) from val_neg hqf]
    rw [show ∀ p q : ℝ, -p - -1 * q = -(p - q) from fun p q => by ring, abs_neg, neg_one_mul,
      abs_neg]
    exact hqe
  · have hs : scpSign cos (F32.val x) K = 1 :=
      (scpSign_cases cos (F32.val x) K).resolve_right (fun h' => hb (hnb.2 h'))
    rw [hs, one_mul]
    exact ⟨hqf, hqe⟩

end Mathri.Sin
