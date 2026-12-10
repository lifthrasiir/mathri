/-
Compiled word programs never fail: `compileL k Γ p o` has no `fail` node (`Mathri.IR.Exp.hasFail`)
when its continuation `k` adds none, so its runs never fail (`Mathri.IR.Exp.failsP_of_hasFail`).
A program that fails around a word program (`fail` in its own code) needs this of the word
program.
-/
import Mathri.IR.LinInline

namespace Mathri.IR.LinE

open Mathri.IR Mathri.IR.Lin

theorem wordAt_nf (Γ : List Ty) (j : ℕ) : (wordAt Γ j).hasFail = false := by
  unfold wordAt; split <;> rfl

theorem ref_nf (Γ : List Ty) (m i : ℕ) : (Lin.ref Γ m i).hasFail = false := by
  unfold Lin.ref; split
  · exact wordAt_nf _ _
  · rfl

theorem WE.exp_nf (Γ : List Ty) (m : ℕ) (e : WE) : (e.exp Γ m).hasFail = false := by
  induction e <;> simp_all [WE.exp, Exp.hasFail, ref_nf, wordAt_nf]

theorem tupE_nf (Γ : List Ty) (m : ℕ) (σ : ℕ → WE) (idxs : List ℕ) :
    (tupE Γ m σ idxs).hasFail = false := by
  induction idxs <;> simp_all [tupE, Exp.hasFail, WE.exp_nf]

theorem compileI_nf (pol : List Step → ℕ → WE → Bool) :
    ∀ (p : List Step) {t : Ty} (inl : ℕ → WE → Bool) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t),
      (∀ Γ' m' σ', (k Γ' m' σ').hasFail = false) →
      ∀ (Γ : List Ty) (m n : ℕ) (σ : ℕ → WE), (compileI pol inl k Γ m n σ p).hasFail = false
  | [], _, _, _, hk, Γ, m, _, σ => by
      rw [compileI]; exact hk Γ m σ
  | .bind e :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      split
      · exact compileI_nf pol p inl k hk Γ m (n + 1) _
      · simp only [Exp.hasFail, WE.exp_nf, compileI_nf pol p inl k hk, Bool.or_false]
  | .old (.ins i) :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]; exact compileI_nf pol (.bind i.toWE :: p) inl k hk Γ m n σ
  | .old (.call name hint body outs args) :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      simp only [Exp.hasFail, tupE_nf, compileI_nf pol p inl k hk,
        compileI_nf pol (body.map .old) _ _ (fun Γ' m' σ' => tupE_nf Γ' m' σ' outs), Bool.or_false]
termination_by p => sz p
decreasing_by
  all_goals first
    | exact sz_lt_bind _ _ | exact sz_lt_ins _ _ | exact sz_lt_body _ _ _ _ _ _ | exact sz_lt_tail _ _

/-- **A compiled word program has no `fail` node** if its continuation adds none. -/
theorem compileL_nf {t : Ty} (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t)
    (hk : ∀ Γ' e, e.hasFail = false → (k Γ' e).hasFail = false) (Γ : List Ty) (p : List Lin.Step)
    (o : ℕ) : (compileL k Γ p o).hasFail = false :=
  compileI_nf _ _ _ _ (fun _ _ _ => hk _ _ (WE.exp_nf _ _ _)) _ _ _ _

end Mathri.IR.LinE
