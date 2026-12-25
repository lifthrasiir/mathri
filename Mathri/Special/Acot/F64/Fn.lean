/-
The binary64 `acot` as a MathriIR program over a binary64 `atan2` (`T`): `acot x` is
`atan2(±1, |x|)` with the sign of `x`, which keeps the full accuracy of `atan2` where `1/x` would
round, and whose special values are those of `acot`. **It keeps `atan2`'s accuracy** (`acotF_spec`).
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Special.Acot.Spec
public import Mathri.Atan2.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Acot

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)

/-- `atan2(±1, |x|)`. -/
def acotF (T : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  T (a64Sgn (d64 0x3ff0000000000000) x) (d64 (absW x).toNat)

/-- The program on the kernel `T`. -/
def acotFn (T : Fn2D) (name : String) : Fn1D :=
  ⟨name, call2 "atan2_nf" T (sgn64 (.f64 0x3ff0000000000000) (v# 0)) (abs64 (v# 0))⟩

theorem acotFn_run (T : Fn2D) (name : String) (x : Binary64) :
    (acotFn T name).run x = acotF T.run x := by
  unfold Fn1D.run acotFn
  rw [call2_eval, sgn64_eval, abs64_eval]
  rfl

/-- `atan2(±1, |v|)` with the sign of `v ≠ 0`. -/
theorem atan2R_acot {v s : ℝ} (hv : v ≠ 0) (h : (0 ≤ v ∧ s = 1) ∨ (v ≤ 0 ∧ s = -1)) :
    atan2R s |v| = acotR v := by
  unfold atan2R acotR
  rw [ite_eq_left (abs_pos.2 hv)]
  congr 1
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [abs_of_nonneg h, one_div]
  · rw [abs_of_nonpos h, neg_div_neg_eq, one_div]

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem acotF_spec {T : Binary64 → Binary64 → Binary64} {p : ℤ} (hT : Mathri.Atan2.Atan2Spec64 T p) :
    AcotSpec64 (acotF T) p := by
  obtain ⟨h, hn, -, h0, hi, -⟩ := hT
  refine ⟨fun x hx hx0 => ?_, ?_, ?_, ?_, ?_, fun x hx => hn _ _ (Or.inr (absW_nan hx))⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
    have hs : Fin64 (a64Sgn (d64 0x3ff0000000000000) x) ∧
        ((0 ≤ val x ∧ val (a64Sgn (d64 0x3ff0000000000000) x) = 1) ∨
          (val x ≤ 0 ∧ val (a64Sgn (d64 0x3ff0000000000000) x) = -1)) := by
      rw [sp64_sgn]
      split_ifs with c
      · exact ⟨w1.1, Or.inl ⟨s1 c, w1.2⟩⟩
      · exact ⟨neg_fin w1.1, Or.inr ⟨s2 (by omega), by rw [val_neg w1.1, w1.2]⟩⟩
    have := h _ _ hs.1 fa (by rcases hs.2 with c | c <;> rw [c.2] <;> norm_num)
      (by rw [va]; exact abs_ne_zero.2 hx0)
    rw [va, atan2R_acot hx0 hs.2] at this
    exact this
  · exact (h0 _ _ (by decide +kernel) (by
      rw [show a64Sgn (d64 0x3ff0000000000000) zero64 = d64 0x3ff0000000000000 by decide +kernel, w1.2]
      norm_num) (by decide +kernel) (by
      rw [show d64 (absW zero64).toNat = zero64 by decide +kernel]; exact zero64_spec.2)).trans
      (by decide +kernel)
  · exact (h0 _ _ (by decide +kernel) (by
      rw [show a64Sgn (d64 0x3ff0000000000000) (ExecFloat.Binary.ofNatBits 0x8000000000000000) =
        -(d64 0x3ff0000000000000) by decide +kernel, val_neg w1.1, w1.2]
      norm_num) (by decide +kernel) (by
      rw [show d64 (absW (ExecFloat.Binary.ofNatBits 0x8000000000000000)).toNat = zero64 by
        decide +kernel]
      exact zero64_spec.2)).trans (by decide +kernel)
  · exact (hi _ _ (by decide +kernel) (by
      rw [show a64Sgn (d64 0x3ff0000000000000) inf64 = d64 0x3ff0000000000000 by decide +kernel, w1.2]
      norm_num) (by decide +kernel)).trans (by decide +kernel)
  · exact (hi _ _ (by decide +kernel) (by
      rw [show a64Sgn (d64 0x3ff0000000000000) ninf64 = -(d64 0x3ff0000000000000) by decide +kernel,
        val_neg w1.1, w1.2]
      norm_num) (by decide +kernel)).trans (by decide +kernel)

end Mathri.Special.Acot
