/-
The trivial results of the binary64 `exp2m1`, correctly rounded, by the rounding test of
`Mathri.F64.quickEnds` in front of the slow path:

* `2^-950 ≤ |x| < 2^-64`: `x·log 2`, where both roundings agree;
* `x ≥ 1024`: `2^600·2^600`, `+∞`;
* `x ≤ -1024`: `-1 - 2^-55`, which rounds to `-1`.
-/
module

public import Mathri.F64.QuickLin
public import Mathri.F64.QuickEnds
public import Mathri.Exp2m1.Spec
import Mathri.Exp2m1.F64.CR.Spec
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `ch = RN(log 2)`, `lo` and `hi` around `log 2 - ch`; `2^600` and `-1` for a large `x`; `2^-950`,
`2^-64` and `1024`. -/
def exp2m1Lin : LinQ :=
  { ch := 0x3fe62e42fefa39ef, lo := 0x3c7ab49e3b35803f, hi := 0x3c7ac49e3b3d8040,
    hP := 0x6570000000000000, uP := 0x6570000000000000, hN := wOne64, uN := 0xbff0000000000000,
    L := 0x0490000000000000, S := 0x3bf0000000000000, B := 0x4090000000000000 }

theorem exp2m1Lin_ok : exp2m1Lin.Ok := ⟨by decide, by decide, by decide⟩

private theorem vch : Fin64 (d64 exp2m1Lin.ch) ∧
    val (d64 exp2m1Lin.ch) = 6243314768165359 / 9007199254740992 := by
  have := of_decodes (w := exp2m1Lin.ch) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vlo : Fin64 (d64 exp2m1Lin.lo) ∧
    val (d64 exp2m1Lin.lo) = 7516941085671487 / 2 ^ 108 := by
  have := of_decodes (w := exp2m1Lin.lo) (q := 7516941085671487 / 2 ^ 108) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem vhi : Fin64 (d64 exp2m1Lin.hi) ∧
    val (d64 exp2m1Lin.hi) = 117727082378753 / 2 ^ 102 := by
  have := of_decodes (w := exp2m1Lin.hi) (q := 117727082378753 / 2 ^ 102) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem log2_lo : (6243314768165359 : ℝ) / 9007199254740992 + 7516941085671487 / 2 ^ 108 +
    1 / 2 ^ 65 ≤ Real.log 2 := by
  have h := Mathri.Real.ln2_256.1
  unfold Mathri.Real.ln2N256 at h
  push_cast at h
  norm_num at h ⊢
  linarith only [h]

private theorem log2_hi : Real.log 2 + 1 / 2 ^ 65 ≤
    (6243314768165359 : ℝ) / 9007199254740992 + 117727082378753 / 2 ^ 102 := by
  have h := Mathri.Real.ln2_256.2
  unfold Mathri.Real.ln2N256 at h
  push_cast at h
  norm_num at h ⊢
  linarith only [h]

/-- `2^X - 1` against `X·log 2` for a tiny `X`. -/
theorem exp2m1_tiny {X : ℝ} (h : |X| < 1 / 2 ^ 64) :
    |(2 : ℝ) ^ X - 1 - Real.log 2 * X| ≤ |X| * (15 / 16 / 2 ^ 65) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have aX := abs_nonneg X
  have hz : |X * Real.log 2| ≤ |X| * (6932 / 10000) := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : 0 < Real.log 2)]
    exact mul_le_mul_of_nonneg_left (by linarith only [l2]) aX
  have hz1 : |X * Real.log 2| ≤ 1 := by
    refine hz.trans ?_
    norm_num at h ⊢; linarith only [h, aX]
  have hb := Real.exp_bound hz1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at hb
  norm_num at hb
  rw [Mathri.Real.two_rpow_eq]
  have e : Real.exp (X * Real.log 2) - 1 - Real.log 2 * X =
      Real.exp (X * Real.log 2) - (1 + X * Real.log 2) := by ring
  rw [e]
  refine hb.trans ?_
  have h2 : (|X| * |Real.log 2|) ^ 2 ≤ |X| * (6932 / 10000) * ((1 / 2 ^ 64) * (6932 / 10000)) := by
    rw [← abs_mul, sq]
    exact mul_le_mul hz (hz.trans (mul_le_mul_of_nonneg_right h.le (by norm_num))) (abs_nonneg _)
      (by positivity)
  norm_num at h2 ⊢; linarith only [h2, aX]

/-- **What the block returns** on the inputs it takes. -/
theorem exp2m1Lin_at {x : Binary64} (h : LinTakes exp2m1Lin x) :
    Fin64 x ∧ val x ≠ 0 ∧ (val x < 1024 → Fin64 (linY exp2m1Lin x) ∧
        val (linY exp2m1Lin x) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1)) ∧
      (1024 ≤ val x → linY exp2m1Lin x = inf64) := by
  obtain ⟨hx, c⟩ := linTakes_spec exp2m1Lin_ok (by decide) h
  have wL : wordAbs exp2m1Lin.L = 1 / 2 ^ 950 := by unfold wordAbs exp2m1Lin; norm_num
  have wS : wordAbs exp2m1Lin.S = 1 / 2 ^ 64 := by unfold wordAbs exp2m1Lin; norm_num
  have wB : wordAbs exp2m1Lin.B = 1024 := by unfold wordAbs exp2m1Lin; norm_num
  rcases c with ⟨t, h0, h1⟩ | ⟨f, hB⟩
  · rw [wL] at h0
    rw [wS] at h1
    have h1' : |val x| ≤ 1 := h1.le.trans (by norm_num)
    have r := linY_tiny (p := exp2m1Lin) exp2m1Lin_ok (c := Real.log 2) (v := (2 : ℝ) ^ val x - 1) vch vlo vhi
      (by norm_num) (by norm_num) (by norm_num) log2_lo log2_hi hx t h0 h1' (exp2m1_tiny h1) h.2
    refine ⟨hx, fun e => ?_, fun _ => r, fun hc => ?_⟩
    · rw [e, abs_zero] at h0; norm_num at h0
    · have := (abs_le.1 h1').2; linarith only [this, hc]
  · rw [wB] at hB
    have e := linY_far exp2m1Lin_ok f
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by decide) f.1
    have hsgn := sign_word hx h0
    refine ⟨hx, fun ev => by rw [ev, abs_zero] at hB; norm_num at hB, ?_⟩
    by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [abs_of_pos (hsgn.1 hp)] at hB
      refine ⟨fun hc => by linarith only [hc, hB], fun _ => ?_⟩
      rw [e, ite_eq_left hp]
      decide +kernel
    · have hn := hsgn.2 (by have := toNatBits_lt64 x; omega)
      rw [abs_of_neg hn] at hB
      refine ⟨fun _ => ?_, fun hc => by linarith only [hc, hn]⟩
      rw [e, ite_eq_right hp, show ExecFloat.Binary.fma (d64 exp2m1Lin.hN) (d64 exp2m1Lin.uN)
        (d64 exp2m1Lin.uN * d64 exp2m1Lin.lo) = d64 0xbff0000000000000 by decide +kernel]
      have m := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
      refine ⟨m.1, m.2.trans ?_⟩
      rw [roundAt_e2_lo (by linarith only [hB])]; norm_num

theorem exp2m1Ends_ok : EndsOk exp2m1Lin wInf64 wMOne64 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A correctly rounded `exp2m1` stays one** with the block in front of its slow path. -/
theorem exp2m1Lin_sound {f : Fn1D} (name : String) (h : Exp2m1Spec64CR f.run) :
    Exp2m1Spec64CR (quickEndsFn exp2m1Lin wInf64 wMOne64 name f).run := by
  have key := quickEnds_run exp2m1Ends_ok name f
  have nt : ∀ x, ¬ Fin64 x ∨ val x = 0 → (quickEndsFn exp2m1Lin wInf64 wMOne64 name f).run x = f.run x := by
    intro x hx
    refine (key x).resolve_right fun c => ?_
    have r := exp2m1Lin_at c.1
    exact hx.elim (absurd r.1) (absurd · r.2.1)
  have z0 : val zero64 = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this.2
  have z1 : val nzero64 = 0 := by
    have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel); exact_mod_cast this.2
  obtain ⟨hm, hhi, hnan, hinf, hninf, h0, h0'⟩ := h
  refine ⟨fun x hx hl => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact hm x hx hl
    · rw [e]; exact (exp2m1Lin_at c).2.2.1 hl
  · rcases key x with e | ⟨c, e⟩
    · rw [e]; exact hhi x hx hv
    · rw [e]; exact (exp2m1Lin_at c).2.2.2 hv
  · rw [nt x (.inl (F64.nan_not_fin hx))]; exact hnan x hx
  · rw [nt inf64 (.inl (by decide))]; exact hinf
  · rw [nt ninf64 (.inl (by decide))]; exact hninf
  · rw [nt zero64 (.inr z0)]; exact h0
  · rw [nt nzero64 (.inr z1)]; exact h0'

end Mathri.Exp2m1
