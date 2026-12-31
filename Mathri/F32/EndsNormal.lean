/-
Strict binary32 ends of a binary64 approximation in the same open 25-bit cell as the target.
In the normal range, dropping 29 fraction bits and adjusting the exponent bias gives the lower
magnitude. The next word is the upper magnitude. No floating-point conversion or comparison is
needed. The caller supplies the sign in a binary32 word, for instance the input of log1p.
-/
module

public import Mathri.F32.EndsEx
public import Mathri.F32.CellInSigned
public import Mathri.IR.ModeIn
import Mathri.F32.EndsX
import Mathri.F32.InShellSpec
import Mathri.F32.Word
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.F32

open Mathri.IR FloatLib.Floats

/-- The low 32 bits of a subtraction of `(1023 - 127) << 23` are an addition of `1 << 30`. -/
def normMag (b : BitVec 64) : BitVec 32 := (b >>> 29).setWidth 32 + 0x40000000#32

/-- Combine the exponent adjustment, sign and lower-end offset. The upper end
flips the offset bit, so both additions can run in parallel. -/
def normalEndsQ (u q : BitVec 32) : Ends32 :=
  let bias := if u.toNat < 2 ^ 31 then 0x40000000#32 else 0xc0000001#32
  endsW (q + bias) (q + (bias ^^^ 1#32))

/-- The two adjacent words, reversed on the negative side. -/
def normalEnds (u : BitVec 32) (v : Binary64) : Ends32 :=
  normalEndsQ u ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) >>> 29).setWidth 32)

/-- `normalEndsQ` on the shifted bits and the word giving the sign. -/
def normalEndsIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "Combine the exponent bias, sign and endpoint offsets.") <|
  .let_ "bias" (.ite (.ult (v# 1) (.word 0x80000000#32)) (.word 0x40000000#32) (.word 0xc0000001#32))
    (.tcons (.ofBits (.iadd (v# 1) (v# 0)))
      (.tcons (.ofBits (.iadd (v# 1) (.xor (v# 0) (.word 1#32)))) .tnil))

theorem normalEndsIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (q u : BitVec 32) (ρ : Env Γ) :
    normalEndsIR.evalM m pool (.cons q (.cons u ρ)) = normalEndsQ u q := by
  simp only [normalEndsIR, normalEndsQ, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

namespace NormalEnds

/-- Re-encode a normal positive binary32 magnitude as a binary64 word. -/
def widen (a : ℕ) : ℕ := (a + 896 * 2 ^ 23) * 2 ^ 29

theorem widen_value {a : ℕ} (h : 2 ^ 23 ≤ a) : F64.wordVal (widen a) = wordVal a := by
  have h1 : 2 ^ 52 ≤ widen a := by unfold widen; omega
  have h2 : widen a / 2 ^ 52 = a / 2 ^ 23 + 896 := by unfold widen; omega
  have h3 : widen a % 2 ^ 52 = (a % 2 ^ 23) * 2 ^ 29 := by unfold widen; omega
  rw [F64.wordVal, ite_eq_right (not_lt.mpr h1), wordVal, ite_eq_right (not_lt.mpr h), F64.wordAbs,
    wordAbs32, h2, h3, show ((a / 2 ^ 23 + 896 : ℕ) : ℤ) - 1075 =
      ((a / 2 ^ 23 : ℕ) : ℤ) - 150 + (-29) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  push_cast
  norm_num
  ring

theorem trunc_word {b : ℕ} (hl : widen (2 ^ 23) ≤ b % 2 ^ 63)
    (hh : b % 2 ^ 63 < widen 0x7f7fffff) :
    let w := (normMag (BitVec.ofNat 64 b)).toNat
    2 ^ 23 ≤ w ∧ w < 0x7f7fffff ∧ widen w ≤ b % 2 ^ 63 ∧ b % 2 ^ 63 < widen (w+1) := by
  dsimp only [normMag, widen] at *
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, show (0x40000000#32).toNat = 2 ^ 30 from rfl]
  omega

private theorem value {a : ℕ} (h : a < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits a : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits a : Binary32) = wordVal a := by
  have f := fin_of_word h
  have b := bits_lt32 a (by omega)
  exact ⟨f, by rw [val_eq_wordVal f (by rw [b]; omega), b]⟩

private theorem neg_word {a : ℕ} (h : a < 2 ^ 31) :
    (ExecFloat.Binary.ofNatBits (a + 2 ^ 31) : Binary32) = -ExecFloat.Binary.ofNatBits a := by
  rw [← ofNatBits_xor_sign, bits_lt32 a (by omega), toNat_xor_sign h]

private theorem order (u : BitVec 32) (v : Binary64)
    (h : (normMag (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v))).toNat < 0x7f7fffff) :
    let a := (normMag (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v))).toNat
    let l : Binary32 := ExecFloat.Binary.ofNatBits a
    let r : Binary32 := ExecFloat.Binary.ofNatBits (a + 1)
    normalEnds u v = if u.toNat < 2 ^ 31 then (l, r, ()) else (-r, -l, ()) := by
  let b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  let q := (b >>> 29).setWidth 32
  change normalEndsQ u q = _
  have add (c : BitVec 32) : normMag b + c = q + (0x40000000#32 + c) :=
    BitVec.add_assoc _ _ _
  unfold normalEndsQ
  split_ifs
  · change endsW (normMag b) (q + (0x40000000#32 + 1#32)) = _
    rw [← add, endsW_eq, BitVec.toNat_add, show (1#32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold b; omega)]
  · change endsW (q + (0x40000000#32 + 0x80000001#32))
      (q + (0x40000000#32 + 0x80000000#32)) = _
    rw [← add, ← add, endsW_eq, BitVec.toNat_add, BitVec.toNat_add,
      show (0x80000001#32).toNat = 1 + 2 ^ 31 from rfl, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
      Nat.mod_eq_of_lt (by unfold b; omega), Nat.mod_eq_of_lt (by unfold b; omega),
      ← Nat.add_assoc, neg_word (by unfold b; omega), neg_word (by unfold b; omega)]

/-- No binary32 equals or separates the two magnitudes. Truncate the significand and
adjust the exponent, then choose the order of the two ends from the sign bit. -/
theorem enclose_of_gap {u : BitVec 32} {v : Binary64} {f : ℝ}
    (hs : 2 ^ 31 ≤ u.toNat ↔ f < 0) (hv : F64.Fin64 v)
    (hmax : |F64.val v| ≤ maxR) (hf : 2 ^ (-126 : ℤ) ≤ |f|)
    (gap : ∀ z : Binary32, Fin32 z →
      (val z < |F64.val v| ∧ val z < |f|) ∨ (|F64.val v| < val z ∧ |f| < val z)) :
    EnclX (normalEnds u v).1 (normalEnds u v).2.1 f := by
  have gapW : ∀ a : ℕ, a < 0x7f800000 →
      (wordVal a < |F64.val v| ∧ wordVal a < |f|) ∨
      (|F64.val v| < wordVal a ∧ |f| < wordVal a) := by
    intro a ha
    obtain ⟨fa, va⟩ := value ha
    rw [← va]
    exact gap _ fa
  set b := ExecFloat.Binary.toNatBits v
  have vb : |F64.val v| = F64.wordVal (b % 2 ^ 63) := F64.abs_val_word hv
  have hl : widen (2 ^ 23) ≤ b % 2 ^ 63 := by
    by_contra! e
    have t := F64.wordVal_lt e
    rw [← vb, widen_value le_rfl] at t
    rcases gapW (2 ^ 23) (by norm_num) with a | a
    · exact lt_asymm t a.1
    · rw [show wordVal (2 ^ 23) = 2 ^ (-126 : ℤ) by norm_num [wordVal, wordAbs32]] at a
      exact (not_lt.mpr hf) a.2
  have hh : b % 2 ^ 63 < widen 0x7f7fffff := by
    by_contra! e
    have t := F64.wordVal_le e
    rw [← vb, widen_value (by norm_num)] at t
    rcases gapW 0x7f7fffff (by norm_num) with a | a
    · rw [show wordVal 0x7f7fffff = maxR by norm_num [wordVal, wordAbs32, maxR, posMax_eq]] at a
      exact (not_lt.mpr hmax) a.1
    · exact (not_lt.mpr t) a.1
  set w := (normMag (BitVec.ofNat 64 b)).toNat
  obtain ⟨hw, hw', hL, hR⟩ := trunc_word hl hh
  have hL' := F64.wordVal_le hL
  have hR' := F64.wordVal_lt hR
  rw [← vb, widen_value hw] at hL'
  rw [← vb, widen_value (a := w + 1) (by omega)] at hR'
  have l : wordVal w < |f| := (Or.resolve_right (gapW w (by omega)) fun e => (not_lt.mpr hL') e.1).2
  have r : |f| < wordVal (w + 1) :=
    (Or.resolve_left (gapW (w + 1) (by omega)) fun e => lt_asymm hR' e.1).2
  obtain ⟨fl, vl⟩ := value (a := w) (by omega)
  obtain ⟨fr, vr⟩ := value (a := w+1) (by omega)
  have pl : 0 < wordVal w := by
    have t := wordVal_lt (a := 0) (c := w) (by omega)
    simpa only [show wordVal 0 = 0 by norm_num [wordVal]] using t
  have N := next_spec fl (by rw [vl]; exact pl)
  rw [bits_lt32 _ (by omega)] at N
  have e : Encl (ExecFloat.Binary.ofNatBits w) (ExecFloat.Binary.ofNatBits (w+1)) |f| :=
    encl_up fl N.1 N.2 (by rw [vl]; exact l.le)
      (fun z fz hz => le_trans (by rw [vr]; exact r.le) (N.2 z fz hz).2)
  refine enclX_abs ?_ (lt_of_lt_of_le (by norm_num) hf) ?_
  · rw [order u v hw']
    split_ifs with H
    · have hp := not_lt.mp (mt hs.mpr (not_le.mpr H))
      rwa [abs_of_nonneg hp] at e
    · have hn := hs.mp (not_lt.mp H)
      have t := encl_neg e
      rwa [abs_of_neg hn, neg_neg] at t
  · intro _ z fz hz
    have ne : ∀ w : Binary32, Fin32 w → val w ≠ |f| :=
      fun w fw => (gap w fw).elim (fun h => ne_of_lt h.2) (fun h => ne_of_gt h.2)
    rw [← hz] at ne
    rcases le_or_gt 0 (val z) with hp | hp
    · exact ne z fz (abs_of_nonneg hp).symm
    · apply ne (-z) (neg_fin fz)
      rw [val_neg fz, abs_of_neg hp]

/-- Both numbers occupy the same open cell. Any finite binary32 is on the same side of both.
Use the smallest normal and largest finite magnitude to justify the bit conversion. -/
theorem enclose {u : BitVec 32} {v : Binary64} {f : ℝ} {n : ℕ}
    (hs : 2 ^ 31 ≤ u.toNat ↔ f < 0) (hv : F64.Fin64 v)
    (hmax : |F64.val v| ≤ maxR) (hf : 2 ^ (-126 : ℤ) ≤ |f|)
    (hv1 : g25 n < |F64.val v|) (hv2 : |F64.val v| < g25 (n + 1)) (hf1 : g25 n < |f|)
    (hf2 : |f| < g25 (n + 1)) :
    EnclX (normalEnds u v).1 (normalEnds u v).2.1 f := by
  exact enclose_of_gap hs hv hmax hf (gap_of_cell hv1 hv2 hf1 hf2)

end NormalEnds
end Mathri.F32
