/-
**The two-stage binary64 `atan2` and `atan2pi` are correctly rounded**, given what the tables hold
(`Z2Inst`), the error bound of the kernel and a correctly rounded function for the operands outside the
first stage's range and the rejected ones: `z2_exact` (finite nonzero operands, where a run does not
fail), `z2_nofail`, `z2_ends` (zeros, infinities and NaN).
-/
module

public import Mathri.Atan2.F64.CR.ZWord
public import Mathri.Atan2.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The rounding test for the kernels' error. -/
private theorem z2_test {s L : Binary64} {f : ℝ} (h : ZNear (19 / 10 / 2 ^ 64) s L f)
    (hacc : bits64 (ztT s L (d64 wCy)) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCy) (q := 1 + 1 / 2 ^ 9) (by decide +kernel)
  have vc : val (d64 wCy) = 1 + 1 / 2 ^ 9 := by rw [hd.2]; push_cast; ring
  exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
    (by rw [vc]; norm_num) hacc

/-- A kernel's error bound. -/
def Z2KerOK (κ : ℝ) (k : Z2Ker) : Prop :=
  ∀ (σ Cs f : ℝ) (t h l c cl as bs a b : Binary64), Z2Arg κ σ Cs f t h l c cl as bs a b →
    ZNear (19 / 10 / 2 ^ 64) (k t h l c cl as bs a b).1 (k t h l c cl as bs a b).2 f

/-- The first stage takes finite nonzero operands only. -/
private theorem z2_in_fin {x : Binary64}
    (h : ((absW x) - 0x2000000000000000#64).toNat < 0x4000000000000000) : Fin64 x ∧ val x ≠ 0 := by
  rw [BitVec.toNat_sub, sp64_absW] at h
  simp only [BitVec.toNat_ofNat] at h
  have hw := toNatBits_lt64 x
  have f : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; omega
  exact ⟨f, fun h0 => by have := sp64_zero f h0; omega⟩

/-- `A2Ends` depends on the special operands only. -/
private theorem A2Ends.congr {B : Type} {nan fin : B → Bool} {v : B → ℝ} {bits : B → ℕ} {ofW : ℕ → B}
    {K : A2Words} {f g : B → B → B} (hn : ∀ x, nan x = true → fin x = false)
    (h : ∀ y x, (fin y = false ∨ fin x = false ∨ v y = 0 ∨ v x = 0) → f y x = g y x)
    (hg : A2Ends nan fin v bits ofW K g) : A2Ends nan fin v bits ofW K f := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun y x h0 => ?_, fun y x h0 h1 h2 => ?_, fun y x h0 h1 h2 h3 => ?_, fun y x h0 h1 h2 => ?_,
    fun y x h0 h1 => ?_⟩
  · rw [h y x (h0.elim (fun e => Or.inl (hn _ e)) (fun e => Or.inr (Or.inl (hn _ e))))]
    exact g1 y x h0
  · rw [h y x (Or.inr (Or.inr (Or.inl h1)))]; exact g2 y x h0 h1 h2
  · rw [h y x (Or.inr (Or.inr (Or.inr h3)))]; exact g3 y x h0 h1 h2 h3
  · rw [h y x (Or.inr (Or.inl h2.1))]; exact g4 y x h0 h1 h2
  · rw [h y x (Or.inl h0.1)]; exact g5 y x h0 h1

section
variable {W : Z2W} {κ : ℝ} {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker}
  {cold name name' : String} {rest : Exp [.f64, .f64] .f64}

/-- **Correct rounding** where a run does not fail. -/
theorem z2_exact (hI : Z2Inst W κ) (hK : Z2KOK K k) (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false)
    (hk : Z2KerOK κ k) {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0)
    (hr : (⟨name', rest⟩ : Fn2D).fails y x = false → Fin64 ((⟨name', rest⟩ : Fn2D).run y x) ∧
      val ((⟨name', rest⟩ : Fn2D).run y x) = Model.roundAt fmt (κ * atan2R (val y) (val x)))
    (hf : (⟨name, atan2ZIR z2Corr W K cold rest⟩ : Fn2D).fails y x = false) :
    Fin64 ((⟨name, atan2ZIR z2Corr W K cold rest⟩ : Fn2D).run y x) ∧
      val ((⟨name, atan2ZIR z2Corr W K cold rest⟩ : Fn2D).run y x) =
        Model.roundAt fmt (κ * atan2R (val y) (val x)) := by
  rcases atan2ZIR_run z2Corr W hK hKf cold rest name name' y x with ⟨⟨h1, h2⟩, h3, -⟩ | ⟨h1, h2⟩
  · rw [h3]
    obtain ⟨σ, Cs, t, h, l, c, cl, as, bs, a, b, hA, hE⟩ := z2_arg hI hy hx hy0 hx0 h1
    rw [hE k] at h2 ⊢
    exact z2_test (hk _ _ _ _ _ _ _ _ _ _ _ _ hA) h2
  · rw [h1]; exact hr (by rw [← h2]; exact hf)

theorem z2_nofail (hK : Z2KOK K k) (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false)
    (hr : ∀ y x, (⟨name', rest⟩ : Fn2D).fails y x = false) (y x : Binary64) :
    (⟨name, atan2ZIR z2Corr W K cold rest⟩ : Fn2D).fails y x = false := by
  rcases atan2ZIR_run z2Corr W hK hKf cold rest name name' y x with ⟨-, -, h⟩ | ⟨-, h⟩
  · exact h
  · rw [h]; exact hr y x

/-- **Zeros, infinities and NaN** take the other function. -/
theorem z2_ends (hK : Z2KOK K k) (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false) {A : A2Words}
    (hr : A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits A (⟨name', rest⟩ : Fn2D).run) :
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits A (⟨name, atan2ZIR z2Corr W K cold rest⟩ : Fn2D).run := by
  refine A2Ends.congr (fun x hx => by
    have := sp64_nan_not_fin hx; exact Bool.eq_false_iff.2 this) (fun y x h => ?_) hr
  rcases atan2ZIR_run z2Corr W hK hKf cold rest name name' y x with ⟨⟨⟨h1, -⟩, -⟩, -, -⟩ | ⟨h1, -⟩
  · rw [BitVec.toNat_or] at h1
    obtain ⟨fx, x0⟩ := z2_in_fin (Nat.left_le_or.trans_lt h1)
    obtain ⟨fy, y0⟩ := z2_in_fin (Nat.right_le_or.trans_lt h1)
    rcases h with h | h | h | h
    · exact absurd fy (by unfold Fin64; rw [h]; decide)
    · exact absurd fx (by unfold Fin64; rw [h]; decide)
    · exact absurd h y0
    · exact absurd h x0
  · exact h1

end

end Mathri.Atan2
