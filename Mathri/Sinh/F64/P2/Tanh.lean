/-
The binary64 `tanh_p2` (`Mathri.Sinh.h2TanhFn`) is within 4 ulp (`h2TanhFn_spec`): on
`[2^-27, 9/16)` in magnitude the Padé approximant (`h2ThPade_spec`, 3 ulp), on `[9/16, 19)`
`exp_p1`'s fast path on `2|x|` (`h2ThExp_spec`, 3 ulp), each with the sign of `x` put back
(`h2Sgn_spec`); elsewhere `f0`, `p0` in practice, faithful.
-/
module

public import Mathri.Sinh.F64.P2.Odd
public import Mathri.Sinh.F64.P2.Sinh
public import Mathri.Sinh.F64.P2.TanhExp
public import Mathri.Sinh.F64.P2.TanhPade
public import Mathri.Sinh.Spec
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem h2_w916 : w916B.toNat = 0x3fe2000000000000 := rfl
theorem h2_wordAbs916 : wordAbs 0x3fe2000000000000 = 9 / 16 := by unfold wordAbs; norm_num
theorem h2_wordAbs19 : wordAbs 0x4033000000000000 = 19 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The shell** of `tanh`. -/
theorem h2TanhG_spec {lo hi f0 : Binary64 → Binary64}
    (hlo : ∀ a : Binary64, Fin64 a → 1 / 2 ^ 27 ≤ val a → val a < 9 / 16 →
      Fin64 (lo a) ∧ |val (lo a) - Real.tanh (val a)| ≤ 4 * ulp (Real.tanh (val a)))
    (hhi : ∀ a : Binary64, Fin64 a → 9 / 16 ≤ val a → val a < 19 →
      Fin64 (hi a) ∧ |val (hi a) - Real.tanh (val a)| ≤ 4 * ulp (Real.tanh (val a)))
    (h0 : TanhSpec64 f0 0) : TanhSpec64 (h2OddG w916B w19B lo hi f0) 2 := by
  obtain ⟨h0f, h0i, h0ni, h0n, h0z⟩ := h0
  have hoff : ∀ x : Binary64, ¬ (0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4033000000000000) →
      h2OddG w916B w19B lo hi f0 x = f0 x := fun x h =>
    h2OddG_off _ _ _ _ _ _ (by rw [show w19B.toNat = 0x4033000000000000 from rfl]; exact h)
  have hnf : ∀ x : Binary64, ¬ Fin64 x → h2OddG w916B w19B lo hi f0 x = f0 x := fun x hx =>
    hoff x (by have := h2_nonfin_word hx; omega)
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx hz => ?_⟩
  · by_cases h : 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4033000000000000
    · obtain ⟨h1, h2⟩ := h
      rw [h2OddG_on w916B w19B lo hi f0 x h1
        (by rw [show w19B.toNat = 0x4033000000000000 from rfl]; exact h2)]
      have fa := abs_fin hx
      have va := val_abs hx
      have hlo27 := word_ge hx (c := 0x3e40000000000000) (by norm_num) (by omega)
      rw [h2_wordAbsLo27] at hlo27
      have h19 := (word_cmp hx (c := 0x4033000000000000) (by norm_num)).1 h2
      rw [h2_wordAbs19] at h19
      have hr : Fin64 (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < w916B.toNat
          then lo (ExecFloat.Binary.abs x) else hi (ExecFloat.Binary.abs x)) ∧
          |val (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < w916B.toNat
            then lo (ExecFloat.Binary.abs x) else hi (ExecFloat.Binary.abs x)) -
            Real.tanh (|val x|)| ≤ 4 * ulp (Real.tanh (|val x|)) := by
        rw [h2_w916]
        split_ifs with hh
        · have := (word_cmp hx (c := 0x3fe2000000000000) (by norm_num)).1 hh
          rw [h2_wordAbs916] at this
          rw [← va]; exact hlo _ fa (by rw [va]; exact hlo27) (by rw [va]; exact this)
        · have := word_ge hx (c := 0x3fe2000000000000) (by norm_num) hh
          rw [h2_wordAbs916] at this
          rw [← va]; exact hhi _ fa (by rw [va]; exact this) (by rw [va]; exact h19)
      obtain ⟨fr, hr⟩ := hr
      have := h2Sgn_spec (F := Real.tanh) Real.tanh_neg hx fr hr
      exact ⟨this.1, by norm_num; exact this.2⟩
    · rw [hoff x h]
      obtain ⟨f1, h1⟩ := h0f x hx
      exact ⟨f1, h2_weaken (by norm_num) h1⟩
  · rw [hnf _ (by decide)]; exact h0i
  · rw [hnf _ (by decide)]; exact h0ni
  · rw [hnf x (fun hf => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf))]
    exact h0n x hx
  · have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hne
      exact (val_word_sign x hx).2.2.1 hne hz
    rw [hoff x (by omega)]; exact h0z x hx hz

/-- **`tanh_p2`** is within 4 ulp, with `f0` faithful. -/
theorem h2TanhFn_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    {p0 p1 p2 p3 d1 d2 d3 d4 : ℚ} (hI : Mathri.Exp.Ef64P1Inst W.V inv M l2l c3 c4)
    (hT : H2ThInst W p0 p1 p2 p3 d1 d2 d3 d4) {f0 : Mathri.IR.Fn1D} (h0 : TanhSpec64 f0.run 0)
    (name : String) : TanhSpec64 (h2TanhFn W f0 name).run 2 := by
  have e : (h2TanhFn W f0 name).run = h2OddG w916B w19B (h2ThPadeF W) (h2ThExpF W) f0.run :=
    funext (h2TanhFn_run W f0 name)
  rw [e]
  refine h2TanhG_spec (fun a fa a0 a1 => ?_) (fun a fa a0 a1 => ?_) h0
  · obtain ⟨f1, h1⟩ := h2ThPade_spec hT fa a0 a1
    exact ⟨f1, h1.trans (by have := h2_ulp_nonneg (Real.tanh (val a)); linarith only [this])⟩
  · obtain ⟨f1, h1⟩ := h2ThExp_spec hI fa a0 a1
    exact ⟨f1, h1.trans (by have := h2_ulp_nonneg (Real.tanh (val a)); linarith only [this])⟩

end Mathri.Sinh
