/-
The cells of an odd or even function at the inputs of both signs, from an axiom on the positive ones
(`Mathri.TMD.HypCell`): `symNear` lists the negatives of the listed inputs too, and `symCell` is what the
axiom says of `|F(x)|`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.TMD
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Sinh.Tab

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The inputs of a list of positive words, and their negatives with the same cells. -/
def symNear (near : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  near ++ near.map fun p => (p.1 + 2 ^ 31, p.2)

private theorem lookup_none {l : List (ℕ × ℕ)} {w : ℕ} (h : ∀ p ∈ l, p.1 ≠ w) :
    l.lookup w = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simpa using fun e : w = p.1 => h p hp e.symm

private theorem lookup_shift (l : List (ℕ × ℕ)) (w : ℕ) :
    (l.map fun p => (p.1 + 2 ^ 31, p.2)).lookup (w + 2 ^ 31) = l.lookup w := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : w = a
    · subst h; simp [List.lookup]
    · have h1 : (w == a) = false := by simpa using h
      have h2 : (w + 2 ^ 31 == a + 2 ^ 31) = false := by simpa using h
      simp only [List.map_cons, List.lookup, h1, h2]
      exact ih

private theorem symNear_lookup {near : List (ℕ × ℕ)} (hk : (near.all fun p => p.1 < 2 ^ 31) = true)
    {w : ℕ} (hw : w < 2 ^ 32) : (symNear near).lookup w = near.lookup (w % 2 ^ 31) := by
  have hk' : ∀ p ∈ near, p.1 < 2 ^ 31 := fun p hp => by
    simpa using List.all_eq_true.1 hk p hp
  unfold symNear
  rw [List.lookup_append]
  rcases Nat.lt_or_ge w (2 ^ 31) with h | h
  · rw [Nat.mod_eq_of_lt h, lookup_none (l := near.map _) (fun p hp => ?_), Option.or_none]
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    simp only; omega
  · obtain ⟨v, rfl⟩ : ∃ v, w = v + 2 ^ 31 := ⟨w - 2 ^ 31, by omega⟩
    rw [lookup_none (l := near) (fun p hp => by have := hk' p hp; omega), Option.none_or,
      lookup_shift, show (v + 2 ^ 31) % 2 ^ 31 = v by omega]

/-- **The cell of `F(x)`** for an input of either sign, from the axiom on the positive ones: `F` is odd or
even. -/
theorem symCell {F : ℝ → ℝ} (hF : ∀ x, |F x| = F |x|) {lo hi : ℕ} {near : List (ℕ × ℕ)}
    (hk : (near.all fun p => p.1 < 2 ^ 31) = true) (hax : Mathri.TMD.HypCell F lo hi near)
    {x : Binary32} (hx : F32.Fin32 x) (h1 : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi) :
    match (symNear near).lookup (ExecFloat.Binary.toNatBits x) with
    | some n => F32.g25 n < |F (F32.val x)| ∧ |F (F32.val x)| < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < |F (F32.val x)| - 1 / 2 ^ 48 * |F (F32.val x)| ∧
        |F (F32.val x)| + 1 / 2 ^ 48 * |F (F32.val x)| < F32.g25 (n + 1) := by
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := (F32.toNatBits_abs x).trans (F32.ax_toNat x)
  have h := hax (ExecFloat.Binary.abs x) (by rw [hb]; exact h1) (by rw [hb]; exact h2)
  rw [hb, F32.val_abs hx, ← hF] at h
  rw [symNear_lookup hk (F32.bits32_lt x)]
  exact h

end Mathri.Sinh.Tab
