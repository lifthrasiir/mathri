/-
The shell of the binary32 `exp2m1` programs (`Mathri.Exp2m1.shellF`), for any `neg`, `big` and
`fin`: which of them a finite input gets (`shellF_mid`, `shellF_neg`, `shellF_big`)
and the special inputs (`shellF_special`).
-/
module

public import Mathri.Exp2m1.F32.Fn
public import Mathri.Exp2m1.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.Exp2.F32.Spec

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (inf32 ninf32 zero32)

theorem vHi : F32.Fin32 (ExecFloat.Binary.ofNatBits wHi : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wHi : Binary32) = 128 := by
  have := F32.of_decodes (w := wHi) (q := 128) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem vM25 : F32.Fin32 (ExecFloat.Binary.ofNatBits wM25 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wM25 : Binary32) = -25 := by
  have := F32.of_decodes (w := wM25) (q := -25) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

variable (neg big : Binary32) (fin : Binary32 → Binary32)

private theorem finw {x : Binary32} (hx : F32.Fin32 x) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat := Mathri.Exp2.e2_finlt hx

theorem shellF_mid {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -25 ≤ F32.val x) (hhi : F32.val x < 128) : shellF neg big fin x = fin x := by
  unfold shellF; dsimp only
  obtain ⟨hHf, hHv⟩ := vHi
  obtain ⟨hLf, hLv⟩ := vM25
  rw [ite_eq_left (finw hx),
    ite_eq_left ((F32.lt_iff hx hHf).2 (by rw [hHv]; exact hhi)),
    ite_eq_right (fun h' => by have := (F32.lt_iff hx hLf).1 h'; rw [hLv] at this; linarith)]

theorem shellF_neg {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < -25) :
    shellF neg big fin x = neg := by
  unfold shellF; dsimp only
  obtain ⟨hHf, hHv⟩ := vHi
  obtain ⟨hLf, hLv⟩ := vM25
  rw [ite_eq_left (finw hx),
    ite_eq_left ((F32.lt_iff hx hHf).2 (by rw [hHv]; linarith)),
    ite_eq_left ((F32.lt_iff hx hLf).2 (by rw [hLv]; exact h))]

theorem shellF_big {x : Binary32} (hx : F32.Fin32 x) (h : 128 ≤ F32.val x) :
    shellF neg big fin x = big := by
  unfold shellF; dsimp only
  obtain ⟨hHf, hHv⟩ := vHi
  rw [ite_eq_left (finw hx),
    ite_eq_right (fun h' => by have := (F32.lt_iff hx hHf).1 h'; rw [hHv] at this; linarith)]

/-- `big` matters only from `128` up. -/
theorem shellF_congr_big {x : Binary32} {big' : Binary32} (h : F32.Fin32 x → F32.val x < 128) :
    shellF neg big fin x = shellF neg big' fin x := by
  by_cases hx : F32.Fin32 x
  · have h1 := h hx
    rcases lt_or_ge (F32.val x) (-25) with h2 | h2
    · rw [shellF_neg _ _ _ hx h2, shellF_neg _ _ _ hx h2]
    · rw [shellF_mid _ _ _ hx h2 h1, shellF_mid _ _ _ hx h2 h1]
  · have h1 : ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
        (0x7f800000#32).toNat := fun hc => hx (F32.fin_of_magword (by
      rw [F32.word_abs_toNat _ (F32.bits32_lt x)] at hc; exact hc))
    unfold shellF; dsimp only
    rw [ite_eq_right h1, ite_eq_right h1]

/-- The non-finite inputs: NaN to NaN, `+∞` to `+∞`, `-∞` to `-1`. -/
theorem shellF_special :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (shellF neg big fin x) = true) ∧
    shellF neg big fin inf32 = inf32 ∧ shellF neg big fin ninf32 = none32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold shellF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold shellF inf32; simp +decide only [ite_true, ite_false]
  · unfold shellF ninf32 none32; simp +decide only [ite_true, ite_false]

theorem shellF_zero : shellF neg big fin zero32 = fin zero32 ∧
    shellF neg big fin nzero32 = fin nzero32 := by
  have z : F32.Fin32 zero32 ∧ F32.val zero32 = 0 := by
    have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by unfold zero32; rw [this.2]; norm_num⟩
  have nz : F32.Fin32 nzero32 ∧ F32.val nzero32 = 0 := by
    have := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
    exact ⟨this.1, by unfold nzero32; rw [this.2]; norm_num⟩
  exact ⟨shellF_mid _ _ _ z.1 (by rw [z.2]; norm_num) (by rw [z.2]; norm_num),
    shellF_mid _ _ _ nz.1 (by rw [nz.2]; norm_num) (by rw [nz.2]; norm_num)⟩

end Mathri.Exp2m1
