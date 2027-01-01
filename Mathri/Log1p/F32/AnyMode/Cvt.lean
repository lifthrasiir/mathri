/-
The exponent of `log1pf_pN` (`Mathri.Log1p.l1p32RedIR`), `kk - 128` from the conversion of `kk`, is exact in any rounding
mode (`kf1M_spec`; a zero may be `-0`).
-/
module

public import Mathri.Log2.F32.PnFn
public import Mathri.IR.Mode
public import Mathri.F32.Ops
import Mathri.F32.ModeErr
import Mathri.F32.Grid
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (d32 w128f)

/-- `kk - 128`. -/
def kf1M (m : IR.Mode) (kk : BitVec 32) : Binary32 :=
  (Exp.sub (.cvt (.zext (v# 0))) (.f32 w128f) : Exp [.u32] .f32).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons kk .nil)

/-- The conversion of a 64-bit integer in the mode `m`. -/
private def cvtM (m : IR.Mode) (a : BitVec 64) : Binary32 :=
  ExecFloat.Binary.ofModel (ExecDType.convertFromInt FloatFormat.binary32
    (⟨a⟩ : FloatLib.Numerics.Representations.FixedInt 64) m)

set_option maxRecDepth 8000 in
private theorem cvt_dec (m : IR.Mode) :
    ∀ q : Fin 257, F32.decodes (ExecFloat.Binary.toNatBits (cvtM m (BitVec.ofNat 64 q.val))) (q.val : ℚ) = true := by
  cases m <;> decide +kernel

/-- `kk - 128` is exact in every mode. -/
theorem kf1M_spec (m : IR.Mode) {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (h : q ≤ 256) :
    Fin32 (kf1M m kk) ∧ val (kf1M m kk) = (((q : ℤ) - 128 : ℤ) : ℝ) := by
  have e : kk.setWidth 64 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hq]
  obtain ⟨f1, v1⟩ := F32.of_decodes (cvt_dec m ⟨q, by omega⟩)
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at f1 v1
  obtain ⟨f2, v2⟩ := F32.of_decodes (w := w128f) (q := 128) (by decide +kernel)
  have h1 : (q : ℝ) ≤ 256 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  push_cast at v1 v2
  have ek : kf1M m kk = ExecFloat.Binary.sub (cvtM m (kk.setWidth 64)) (d32 w128f) m := rfl
  rw [ek, e]
  obtain ⟨f, -, v⟩ := subM_step m f1 f2 (by
    rw [v1, v2, abs_le]; constructor <;> linarith only [h0, h1])
  refine ⟨f, ?_⟩
  rw [v1, v2] at v
  have eq : (q : ℝ) - 128 = (((q : ℤ) - 128 : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by push_cast; ring
  exact (v (by rw [eq]; exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))).trans
    (by push_cast; ring)

end Mathri.Log1p
