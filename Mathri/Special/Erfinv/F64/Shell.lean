/-
The shell of `erfcinv` and `ndtri` (`Mathri.Special.Erfinv.invF`) from its parts: a function on `(0, C)`
with a zero at `M`, poles at `±0` and `C`, NaN elsewhere, whose words `a < b < c` cut the domain at
`A < B < C`.
-/
module

public import Mathri.Special.Erfinv.F64.Fn
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.F64 FloatLib.Floats

/-- The cuts: normal words and their values. -/
structure Cuts (a b c : ℕ) (A B C : ℝ) : Prop where
  ha : 2 ^ 52 ≤ a
  hab : a < b
  hbc : b < c
  hc : c < 0x7ff0000000000000
  va : wordAbs a = A
  vb : wordAbs b = B
  vc : wordAbs c = C

variable {a b c z o : ℕ} {A B C : ℝ} {tl mid tr : Binary64 → Binary64}

/-- On `(0, C)`: `P` holds of the result if it does of each part on its own piece. -/
theorem invF_dom (h : Cuts a b c A B C) {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x)
    (h1 : val x < C) (P : Binary64 → Prop) (p1 : val x < A → P (tl x))
    (p2 : A ≤ val x → val x ≤ B → P (mid x)) (p3 : B < val x → P (tr x)) :
    P (invF a b c z o tl mid tr x) := by
  obtain ⟨ha, hab, hbc, hc, va, vb, vc⟩ := h
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hge
    exact absurd ((val_word_sign x fx).2.1 (by omega)) (not_le.2 h0)
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
  have hne : ExecFloat.Binary.toNatBits x ≠ 0 := by
    intro e
    exact absurd ((val_word_sign x fx).2.2.2 (by rw [e]; norm_num)) h0.ne'
  have hx : |val x| = val x := abs_of_pos h0
  have cA := word_cmp fx (c := a) ha
  have cB := word_cmp fx (c := b) (by omega)
  have cC := word_ge fx (c := c) (by omega)
  rw [hm, hx, va] at cA
  rw [hm, hx, vb] at cB
  rw [hm, hx, vc] at cC
  have hlt : ExecFloat.Binary.toNatBits x < c := by
    by_contra hge; exact absurd (cC hge) (not_le.2 h1)
  unfold invF
  dsimp only
  by_cases k1 : ExecFloat.Binary.toNatBits x < a
  · rw [ite_eq_left k1, ite_eq_right hne]; exact p1 (cA.1 k1)
  · rw [ite_eq_right k1]
    by_cases k2 : ExecFloat.Binary.toNatBits x < b + 1
    · rw [ite_eq_left k2]
      refine p2 ?_ ?_
      · rcases lt_or_eq_of_le (not_lt.1 k1) with k | k
        · exact (cA.2.2 k).le
        · exact (cA.2.1 k.symm).ge
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 k2) with k | k
        · exact (cB.1 k).le
        · exact (cB.2.1 k).le
    · rw [ite_eq_right k2, ite_eq_left hlt]; exact p3 (cB.2.2 (by omega))

/-- The poles and the NaNs. -/
theorem invF_ends (h : Cuts a b c A B C) :
    (∀ x : Binary64, Fin64 x → val x = 0 → invF a b c z o tl mid tr x = d64 z) ∧
    (∀ x : Binary64, Fin64 x → val x = C → invF a b c z o tl mid tr x = d64 o) ∧
    (∀ x : Binary64, Fin64 x → val x < 0 ∨ C < val x →
      ExecFloat.Binary.isNaN (invF a b c z o tl mid tr x) = true) ∧
    ExecFloat.Binary.isNaN (invF a b c z o tl mid tr (ExecFloat.Binary.ofNatBits 0x7ff0000000000000)) = true ∧
    ExecFloat.Binary.isNaN (invF a b c z o tl mid tr (ExecFloat.Binary.ofNatBits 0xfff0000000000000)) = true ∧
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (invF a b c z o tl mid tr x) = true) := by
  obtain ⟨ha, hab, hbc, hc, va, vb, vc⟩ := h
  have hC : 0 < C := by rw [← vc]; exact wordAbs_pos _
  have nan : ∀ x : Binary64, c < ExecFloat.Binary.toNatBits x → ExecFloat.Binary.toNatBits x ≠ 2 ^ 63 →
      ExecFloat.Binary.isNaN (invF a b c z o tl mid tr x) = true := by
    intro x h1 h2
    unfold invF
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right h2]
    exact sp64_isNaN_nan
  refine ⟨fun x fx h0 => ?_, fun x fx h0 => ?_, fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · have hw := sp64_zero fx h0
    have hlt := toNatBits_lt64 x
    unfold invF
    dsimp only
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with k | k
    · rw [k, ite_eq_left (by omega), ite_eq_left rfl]
    · rw [k, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl]
  · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
      by_contra hge
      have := (val_word_sign x fx).2.1 (by omega); linarith only [this, h0, hC]
    have cC := word_cmp fx (c := c) (by omega)
    rw [vc, h0, abs_of_pos hC, Nat.mod_eq_of_lt hs] at cC
    have k : ExecFloat.Binary.toNatBits x = c := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) c with k | k | k
      · exact absurd (cC.1 k) (lt_irrefl _)
      · exact k
      · exact absurd (cC.2.2 k) (lt_irrefl _)
    unfold invF
    dsimp only
    rw [k, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · obtain ⟨s1, s2, -, s4⟩ := val_word_sign x fx
    rcases h0 with h0 | h0
    · have hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := fun k => by linarith only [s1 k, h0]
      exact nan x (by omega) (fun k => by have := s4 (by rw [k]; norm_num); linarith only [this, h0])
    · have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
        by_contra hge; linarith only [s2 (by omega), h0, hC]
      have cC := word_cmp fx (c := c) (by omega)
      rw [vc, abs_of_pos (hC.trans h0), Nat.mod_eq_of_lt hs] at cC
      refine nan x ?_ (by omega)
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.1 hge) with k | k
      · linarith only [cC.1 k, h0]
      · linarith only [cC.2.1 k, h0]
  · exact nan _ (by rw [sp64_inf_val]; omega) (by rw [sp64_inf_val]; norm_num)
  · exact nan _ (by rw [sp64_ninf_val]; omega) (by rw [sp64_ninf_val]; norm_num)
  · have := sp64_nan_word hx
    exact nan x (by omega) (by omega)

end Mathri.Special.Erfinv
