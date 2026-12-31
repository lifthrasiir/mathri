/-
A directed product for a small argument. Suppose the exact product of the two
magnitudes is strictly below the target and within one ulp. The word after the
product rounded toward zero is faithful, including in the subnormal range.
-/
module

public import Mathri.F64.TruncMul
public import Mathri.F64.Word
import Mathri.F64.Directed
import Mathri.F64.ModeDD
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Special
import Mathri.F64.Ovf
import Mathri.Promise

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- Restore the sign of x after the successor on the nonnegative half-line. -/
def raised (m : Mode) (c x : Binary64) : Binary64 :=
  let z := ExecFloat.Binary.abs (mulLower m c (ExecFloat.Binary.abs x))
  a64Sgn (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + if absW x = 0#64 then 0 else 1)) x

/-- Both operations reproduce each signed zero. This finite check is discharged per coefficient. -/
def KeepsZero (c : Binary64) : Prop :=
  ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero →
    (ExecFloat.Binary.mul (d64 0) c m = d64 0 ∧ raised m c (d64 0) = d64 0) ∧
    (ExecFloat.Binary.mul (d64 0x8000000000000000) c m = d64 0x8000000000000000 ∧
     raised m c (d64 0x8000000000000000) = d64 0x8000000000000000)

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem err (m : Mode) (v : ℝ) :
    |Model.roundAt fmt v m - v| ≤ Mathri.F64.ulp v := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ v

/-- The word after a rounded-down product is strictly above the product and at most
the round-up of v. This works even if rounding the product gave zero. -/
private theorem advance {z : Binary64} (fz : Fin64 z) (sz : ExecFloat.Binary.toNatBits z < 2 ^ 63)
    {d : Mode} {p v : ℝ} (vz : val z = Model.roundAt fmt p d) (hz : val z ≤ p)
    (h : p < v) (h' : v ≤ p + ulp v) (b : v ≤ 1) :
    let y : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + 1)
    Fin64 y ∧ |val y - v| ≤ ulp v := by
  have hz0 := (val_word_sign z fz).1 sz
  have hi : v ≤ Model.roundAt fmt v .up := by
    exact (FloatLib.Floats.Formats.Flocq.round_ceil_point (β := FloatLib.Numerics.binaryRadix) (fexp := Model.fexpOf fmt) v).2.1
  have hu := hz.trans_lt (h.trans_le hi)
  obtain ⟨u, fu, vu⟩ := exists_of_grid (onGrid_roundAtM .up v) (by
    rw [abs_of_pos (hz0.trans_lt hu)]
    have a := Model.roundAt_mono fmt b .up
    have g : OnGrid 1 := by simpa using onGrid_int 1 (by norm_num)
    rw [roundAtM_of_onGrid .up g] at a
    refine a.trans ?_
    rw [maxR, posMax_eq]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [← vu] at hu
  obtain ⟨-, su⟩ := word_pos fu (hz0.trans_lt hu)
  have hu' := word_lt_of_val fz fu sz (by omega) hu
  have fy := fin_of_word (show ExecFloat.Binary.toNatBits z + 1 < 0x7ff0000000000000 by omega)
  have wy := bits_lt64 (ExecFloat.Binary.toNatBits z + 1) (by omega)
  have vy := val_eq_wordVal fy (by rw [wy]; omega)
  rw [wy] at vy
  let y : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + 1)
  have yl : val z < val y := by
    rw [val_eq_wordVal fz sz, show val y = _ from vy]
    exact wordVal_lt (by omega)
  have yh : val y ≤ val u := by
    rw [show val y = _ from vy, val_eq_wordVal fu (by omega)]
    exact wordVal_le (by omega)
  have hpy : p < val y := by
    by_contra! hh
    have k := Model.roundAt_mono fmt hh d
    rw [roundAtM_of_onGrid d (onGrid_val fy), ← vz] at k
    exact (not_le_of_gt yl) k
  change Fin64 y ∧ |val y - v| ≤ ulp v
  rw [vu] at yh
  exact ⟨fy, abs_le.mpr ⟨by linarith only [hpy, h'], by
    linarith only [yh, (abs_le.mp (err .up v)).2]⟩⟩

def raisedIR {Γ : List Ty} (w : Nat) : Exp (.f64 :: Γ) .f64 :=
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "a" (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64))) <|
  .let_ "r" (mulLowerIR w) <|
  .let_ "next" (.ofBits64 (.iadd (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    (.ite (.eq (.and (v# 2) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.word 0#64) (.word 1#64)))) <|
  .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn64)))

private theorem step_word (z x : Binary64) :
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&& 0x7fffffffffffffff#64) +
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) = 0#64
       then 0#64 else 1#64)).toNat =
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs z) + if absW x = 0#64 then 0 else 1 := by
  change (absW z + if absW x = 0#64 then 0#64 else 1#64).toNat = _
  rw [BitVec.toNat_add, sp64_absW, toNatBits_abs64]
  split <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem raisedIR_evalM (m : Mode) (pool : Nat → Binary32) (w : Nat) (x : Binary64) {Γ : List Ty} (ρ : Env Γ) :
    (raisedIR w).evalM m pool (.cons x ρ) = raised m (d64 w) x := by
  have h : ExecFloat.Binary.abs x = ExecFloat.Binary.ofNatBits (absW x).toNat := by
    rw [sp64_absW, abs_eq_word]
  rw [raised, h]
  simp only [raisedIR, Exp.evalM, Env.get, mulLowerIR_evalM, a64Sgn, decide_eq_true_eq]
  rw [step_word]

theorem raised_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {c x : Binary64} {t : ℝ} (fc : Fin64 c) (pc : 0 < val c) (fx : Fin64 x)
    (hne : val x ≠ 0) (h : |val x| * val c < |t|) (h' : |t| ≤ |val x| * val c + ulp |t|)
    (b : |t| ≤ 1) (hp : 0 ≤ val x → 0 ≤ t) (hn : val x ≤ 0 → t ≤ 0) :
    Fin64 (raised m c x) ∧ |val (raised m c x) - t| ≤ ulp t := by
  have f := abs_fin fx
  have v := val_abs fx
  have p : 0 ≤ val (ExecFloat.Binary.abs x) * val c := by
    rw [v]; exact mul_nonneg (abs_nonneg _) pc.le
  obtain ⟨fz, d, vz, hz⟩ := mulLower_model hm fc f p (by
    rw [v]; exact (h.le.trans b).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have z0 := Model.roundAt_mono fmt p d
  rw [roundAtM_of_onGrid d onGrid_zero, ← vz] at z0
  have va := val_abs fz
  rw [abs_of_nonneg z0] at va
  rw [v] at vz hz
  obtain ⟨fy, ey⟩ := advance (abs_fin fz) (by rw [toNatBits_abs64]; omega)
    (va.trans vz) (le_of_eq_of_le (va.trans vz) hz) h h' b
  have ne : absW x ≠ 0#64 := by
    rw [Ne, ← BitVec.toNat_inj, sp64_absW]
    exact word_nonzero fx hne
  dsimp only [raised]
  rw [ite_eq_right ne]
  rw [sp64_sgn]
  split
  next s =>
    rw [abs_of_nonneg (hp ((val_word_sign x fx).1 s))] at ey
    exact ⟨fy, ey⟩
  next s =>
    rw [abs_of_nonpos (hn ((val_word_sign x fx).2.1 (not_lt.mp s))), ulp_neg] at ey
    refine ⟨neg_fin fy, ?_⟩
    have eq (r a : ℝ) : |-r - a| = |r - -a| := by rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, sub_neg_eq_add]
    rw [val_neg fy, eq]
    exact ey

/-- One rounding error in addition to the error of the exact product. -/
theorem direct_mul_spec (m : Mode) {c x : Binary64} {t : ℝ} (fc : Fin64 c) (fx : Fin64 x)
    (b : |t| ≤ 1) (h : |val x * val c| ≤ |t|) {k : ℝ}
    (he : |val x * val c - t| ≤ k * ulp t) :
    Fin64 (ExecFloat.Binary.mul x c m) ∧
      |val (ExecFloat.Binary.mul x c m) - t| ≤ (1 + k) * ulp t := by
  obtain ⟨f, v⟩ := mulM_spec m fx fc (h.trans (b.trans (one_le_zpow₀ (by norm_num) (by norm_num))))
  refine ⟨f, ?_⟩
  rw [v, add_mul, one_mul]
  exact (abs_sub_le _ (val x * val c) _).trans (add_le_add
    ((err m _).trans (Model.ulpAt_mono fmt h)) he)

end Mathri.F64
