/-
Multiplication toward zero in any directed mode, for a nonnegative factor. The products
by c and -c round in opposite directions in round-up and round-down. Take the smaller
magnitude and restore the sign of x. This also works for signed zero and subnormals.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.Word
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The smaller of the two products after negating the second result. -/
def mulLower (m : Mode) (c a : Binary64) : Binary64 :=
  let p := ExecFloat.Binary.mul a c m
  let q := -ExecFloat.Binary.mul a (-c) m
  if decide (p < q) then p else q

/-- Multiply by a positive constant, rounding toward zero. -/
def truncMul (m : Mode) (c x : Binary64) : Binary64 :=
  a64Sgn (mulLower m c (ExecFloat.Binary.abs x)) x

/-- The factor and its opposite occupy separate entries in the constant pool.
Flip the product sign with the integer mask. A floating negation can move to
an operand, giving the wrong result when the rounding direction matters. -/
def mulLowerIR {Γ : List Ty} (w : Nat) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Multiply toward zero in any directed mode. Take the smaller of a*c and -(a*(-c)).") <|
  .let_ "p" (.mul64 (v# 0) (.f64 w)) <|
  .let_ "q" (.ofBits64 (.xor (.bits64 (.opq64
    (.mul64 (v# 1) (.f64 (bits64 (-(ExecFloat.Binary.ofNatBits w : Binary64))).toNat))))
    (.word wSgn64))) <|
  .ite (.lt64 (v# 1) (v# 0)) (v# 1) (v# 0)

/-- The signed product, from `x` on the stack. -/
def truncMulIR (w : Nat) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "a" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64))) <|
  .let_ "r" (mulLowerIR w) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 2) (.word wSgn64)))

theorem mulLowerIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (w : Nat)
    (a : Binary64) (ρ : Env Γ) :
    (mulLowerIR w).evalM m pool (.cons a ρ) = mulLower m (ExecFloat.Binary.ofNatBits w) a := by
  have h (c : Binary64) : (ExecFloat.Binary.ofNatBits (bits64 c).toNat : Binary64) = c := by
    rw [bits64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 c),
      ExecFloat.Binary.ofNatBits_toNatBits]
  simp only [mulLowerIR, Exp.evalM, Env.get, mulLower, h, wSgn64, sp64_xor_neg]

theorem truncMulIR_evalM (m : Mode) (pool : Nat → Binary32) (w : Nat) (x : Binary64) :
    (truncMulIR w).evalM m pool (.cons x .nil) =
      truncMul m (ExecFloat.Binary.ofNatBits w) x := by
  rw [truncMul, abs_eq_word, ← sp64_absW]
  simp only [truncMulIR, Exp.evalM, Env.get, mulLowerIR_evalM, a64Sgn, absW, bits64]

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem lower_round (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {z : ℝ} (hz : 0 ≤ z) :
    ∃ d : Mode, min (Model.roundAt fmt z m) (Model.roundAt fmt z m.negate) =
      Model.roundAt fmt z d ∧ Model.roundAt fmt z d ≤ z := by
  have hd : Model.roundAt fmt z .down ≤ z :=
    (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  have hu : z ≤ Model.roundAt fmt z .up :=
    (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  rcases hm with rfl | rfl | rfl
  · exact ⟨.down, min_eq_left (hd.trans hu), hd⟩
  · exact ⟨.down, min_eq_right (hd.trans hu), hd⟩
  · exact ⟨.towardZero, min_self _,
      ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz).2.1⟩

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem lower_err (m : Mode) (v : ℝ) :
    |Model.roundAt fmt v m - v| ≤ Mathri.F64.ulp v := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ v

/-- The smaller product rounds toward the lower endpoint. -/
theorem mulLower_model {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c a : Binary64} (fc : Fin64 c) (fa : Fin64 a)
    (h0 : 0 ≤ val a * val c) (hb : val a * val c ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (mulLower m c a) ∧ ∃ d : Mode,
      val (mulLower m c a) = Model.roundAt fmt (val a * val c) d ∧
      Model.roundAt fmt (val a * val c) d ≤ val a * val c := by
  obtain ⟨fp, vp⟩ := mulM_spec m fa fc (by rwa [abs_of_nonneg h0])
  obtain ⟨fq, vq⟩ := mulM_spec m fa (neg_fin fc) (by
    rwa [val_neg fc, mul_neg, abs_neg, abs_of_nonneg h0])
  have e : Fin64 (mulLower m c a) ∧ val (mulLower m c a) =
      min (Model.roundAt fmt (val a * val c) m) (Model.roundAt fmt (val a * val c) m.negate) := by
    rw [val_neg fc, mul_neg, Model.roundAt_neg fmt _ m] at vq
    have vq' := val_neg fq
    rw [vq, neg_neg] at vq'
    rw [← vp, ← vq']
    simp only [mulLower, decide_eq_true_eq, lt_iff fp (neg_fin fq)]
    split
    next h => exact ⟨fp, (min_eq_left h.le).symm⟩
    next h => exact ⟨neg_fin fq, (min_eq_right (not_lt.1 h)).symm⟩
  obtain ⟨d, he, hd⟩ := lower_round m hm h0
  exact ⟨e.1, d, e.2.trans he, hd⟩

/-- If the exact product overestimates `v` by at most one ulp, rounding it down
puts the answer between the downward rounding of `v` and the product itself. -/
theorem mulLower_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c a : Binary64} (fc : Fin64 c) (fa : Fin64 a)
    (h0 : 0 ≤ val a * val c) (hb : val a * val c ≤ 2 ^ (1023 : ℤ))
    {v : ℝ} (h1 : v ≤ val a * val c) (h2 : val a * val c ≤ v + ulp v) :
    Fin64 (mulLower m c a) ∧ |val (mulLower m c a) - v| ≤ ulp v := by
  obtain ⟨f, d, he, hd⟩ := mulLower_model hm fc fa h0 hb
  refine ⟨f, ?_⟩
  rw [he, abs_le]
  constructor
  · linarith only [(abs_le.1 (lower_err d v)).1, Model.roundAt_mono fmt h1 d]
  · linarith only [hd, h2]

/-- The signed version for an odd function. The bounds need only hold at `|x|`. -/
theorem truncMul_spec {F : ℝ → ℝ} (hneg : ∀ y, F (-y) = -F y)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c x : Binary64} (fc : Fin64 c) (fx : Fin64 x)
    (h0 : 0 ≤ |val x| * val c) (hb : |val x| * val c ≤ 2 ^ (1023 : ℤ))
    (h1 : F |val x| ≤ |val x| * val c)
    (h2 : |val x| * val c ≤ F |val x| + ulp (F |val x|)) :
    Fin64 (truncMul m c x) ∧ |val (truncMul m c x) - F (val x)| ≤ ulp (F (val x)) := by
  obtain ⟨fy, hy⟩ := mulLower_spec hm fc (abs_fin fx) (v := F |val x|)
    (by rwa [val_abs fx]) (by rwa [val_abs fx]) (by rwa [val_abs fx]) (by rwa [val_abs fx])
  rw [truncMul, sp64_sgn]
  split
  next hp =>
    rw [abs_of_nonneg ((val_word_sign x fx).1 hp)] at hy
    exact ⟨fy, hy⟩
  next hn =>
    refine ⟨neg_fin fy, ?_⟩
    rw [abs_of_nonpos ((val_word_sign x fx).2.1 (not_lt.1 hn)), hneg, ulp_neg] at hy
    rw [val_neg fy, neg_sub_left, abs_neg]
    rwa [sub_neg_eq_add, add_comm] at hy

end Mathri.F64
