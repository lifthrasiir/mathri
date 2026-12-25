/-
`mathri_erfinv_p2`: the binary64 `erf⁻¹` within 4 ulp, with no axiom and no FMA (the same program
in both ladders).

`|x| < 1/2` takes the center, else the tail takes `1 - |x|`, exact, and `x`'s sign goes back in.
-/
module

public import Mathri.Special.Erfinv.F64.Tail
public import Mathri.Special.Erfinv.Promise
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Erfinv.F64.P2.Gen

open Mathri.Special.Erfinv Mathri.F64 FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- The model. -/
def F (x : Binary64) : Binary64 := erfinvF Data.T Data.Z logIR x

private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa_half : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num

/-- `1 - |x|` is exact from `1/2` on. -/
private theorem one_sub {x : Binary64} (fx : Fin64 x)
    (h0 : 0x3fe0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) :
    Fin64 (f64w wOne64 - d64 (absW x).toNat) ∧
      val (f64w wOne64 - d64 (absW x).toNat) = 1 - |val x| ∧ 1 / 2 ≤ |val x| ∧ |val x| < 1 := by
  obtain ⟨fa, -, va, vx⟩ := sp64_abs fx (by omega)
  have l0 := word_ge fx (c := 0x3fe0000000000000) (by norm_num) (by omega)
  have l1 := (word_cmp fx (c := 0x3ff0000000000000) (by norm_num)).1 h1
  rw [wa_half] at l0
  rw [wa_one] at l1
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  have hv : val (d64 (absW x).toNat) = |val x| := by rw [va, vx]
  have hf : Fin64 (f64w wOne64 - d64 (absW x).toNat) := sub_fin f1 fa (by
    rw [v1, hv]; push_cast
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    rw [abs_of_pos (by linarith only [l1])]; linarith only [l0, this])
  refine ⟨hf, ?_, l0, l1⟩
  have hg : OnGrid (1 - |val x|) := by
    -- `|x| = M·2^-53` with `2^52 ≤ M < 2^53`
    have hE : ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 = 1022 := by omega
    obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 63 % 2 ^ 52 := ⟨_, rfl⟩
    have hx : |val x| = (M : ℝ) * 2 ^ (-53 : ℤ) := by
      rw [vx]; unfold wordAbs; rw [hE, ← hM]; norm_num
    have hM1 : 2 ^ 52 ≤ M := by omega
    have hM2 : M < 2 ^ 53 := by
      have := Nat.mod_lt (ExecFloat.Binary.toNatBits x % 2 ^ 63) (show 0 < 2 ^ 52 by norm_num); omega
    refine ⟨2 ^ 53 - (M : ℤ), -53, ?_, ?_, by norm_num⟩
    · rw [hx]; push_cast; rw [sub_mul]; norm_num
    · rw [abs_lt]; constructor <;> omega
  rw [sub_exact hf (by rw [v1, hv]; push_cast; exact hg), v1, hv]; push_cast; ring

/-- The sign goes back in. -/
private theorem sgn_close {x r : Binary64} (fx : Fin64 x) (fr : Fin64 r) (hx1 : |val x| < 1)
    (h : |val r - erfInv (|val x|)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (|val x|))) :
    Fin64 (a64Sgn r x) ∧ |val (a64Sgn r x) - erfInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (val x)) := by
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
  rw [sp64_sgn]
  split_ifs with hs
  · rw [abs_of_nonneg (s1 hs)] at h; exact ⟨fr, h⟩
  · have hneg := s2 (by omega)
    refine ⟨neg_fin fr, ?_⟩
    have e : erfInv (val x) = -erfInv (|val x|) := by
      rw [abs_of_nonpos hneg, erfInv_neg (by exact hx1), neg_neg]
    rw [val_neg fr, e, ulp_neg, show -val r - -erfInv (|val x|) = -(val r - erfInv (|val x|)) by ring, abs_neg]
    exact h

theorem F_close {x : Binary64} (fx : Fin64 x) (h : |val x| < 1) :
    Fin64 (F x) ∧ |val (F x) - erfInv (val x)| ≤ 2 ^ (2 : ℤ) * ulp (erfInv (val x)) := by
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := by
    by_contra hge
    have := word_ge fx (c := 0x3ff0000000000000) (by norm_num) hge
    rw [wa_one] at this; linarith only [this, h]
  unfold F erfinvF
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fe0000000000000
  · rw [ite_eq_left h0]
    have := (word_cmp fx (c := 0x3fe0000000000000) (by norm_num)).1 h0
    rw [wa_half] at this
    obtain ⟨f1, e1⟩ := cen_err fx this.le
    exact ⟨f1, close_cen e1⟩
  · rw [ite_eq_right h0, ite_eq_left hw]
    obtain ⟨f1, v1, l0, l1⟩ := one_sub fx (by omega) hw
    obtain ⟨f2, hy, -, e2⟩ := tail_err f1 (by rw [v1]; linarith only [l1]) (by rw [v1]; linarith only [l0])
    have e : erfcInv (val (f64w wOne64 - d64 (absW x).toNat)) = erfInv (|val x|) := by
      rw [v1]; unfold erfcInv; rw [sub_sub_cancel]
    rw [e] at hy e2
    refine sgn_close fx f2 h (close_tail ?_)
    rw [abs_of_pos (by linarith only [hy] : 0 < erfInv (|val x|))]; exact e2

private theorem F_nan {x : Binary64} (h : 0x3ff0000000000000 < ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    ExecFloat.Binary.isNaN (F x) = true := by
  unfold F erfinvF
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact sp64_isNaN_nan

theorem F_ends : ErfinvEnds64 F := by
  have hone : ∀ x : Binary64, Fin64 x → |val x| = 1 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by
    intro x fx h
    obtain ⟨a, -, c⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_one] at a c
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x3ff0000000000000 with h' | h' | h'
    · exact absurd (a h') (by rw [h]; exact lt_irrefl _)
    · exact h'
    · exact absurd (c h') (by rw [h]; exact lt_irrefl _)
  refine ⟨fun x fx h => ?_, fun x fx h => ?_, fun x fx h => ?_, fun x fx h => F_nan ?_, ?_, ?_,
    fun x hx => F_nan ?_⟩
  · unfold F erfinvF
    rw [ite_eq_left (by rw [sp64_zero fx h]; norm_num)]
    exact cen_zero fx h
  · have h1 := hone x fx (by rw [h, abs_one])
    have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hge
      have := (val_word_sign x fx).2.1 (by omega); rw [h] at this; norm_num at this
    unfold F erfinvF
    rw [h1, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    unfold wSgn64
    rw [sp64_sign_mask _ (toNatBits_lt64 x), ite_eq_left hs]
    rfl
  · have h1 := hone x fx (by rw [h, abs_neg, abs_one])
    have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      intro hlt
      have := (val_word_sign x fx).1 hlt; rw [h] at this; norm_num at this
    unfold F erfinvF
    rw [h1, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
    unfold wSgn64
    rw [sp64_sign_mask _ (toNatBits_lt64 x), ite_eq_right hs]
    rfl
  · by_contra hge
    obtain ⟨a, b, -⟩ := word_cmp fx (c := 0x3ff0000000000000) (by norm_num)
    rw [wa_one] at a b
    rcases lt_or_eq_of_le (not_lt.1 hge) with h' | h'
    · linarith only [a h', h]
    · linarith only [b h', h]
  · exact F_nan (by rw [sp64_inf_val]; norm_num)
  · exact F_nan (by rw [sp64_ninf_val]; norm_num)
  · have := sp64_nan_word hx; omega

/-- The program's term. -/
def body : IR.Exp [.f64] .f64 := erfinvBody Data.T Data.Z logIR

theorem run_eq (x : Binary64) : (⟨"mathri_erfinv_p2", body⟩ : IR.Fn1D).run x = F x :=
  erfinvBody_eval Data.T Data.Z logIR x

/-- `mathri_erfinv_p2`. -/
def p2 : CertifiedErfinv where
  fn := ⟨"mathri_erfinv_p2", body⟩
  p := 2
  theorem_ := "Mathri.Special.Erfinv.F64.P2.Gen.p2"
  sound := by
    rw [show (⟨"mathri_erfinv_p2", body⟩ : IR.Fn1D).run = F from funext run_eq]
    exact ⟨fun _ fx h => F_close fx h, F_ends⟩

end Mathri.Special.Erfinv.F64.P2.Gen
