/-
Compiled word programs never fail: `Lin.compile k Γ p o` has no `fail` node (`Mathri.IR.Exp.hasFail`)
when its continuation `k` adds none, so its runs never fail (`Mathri.IR.Exp.failsP_of_hasFail`).
A program that fails around a word program (`fail` in its own code) needs this of the word
program.
-/
module

public import Mathri.IR.LinInline

@[expose] public section

namespace Mathri.IR.Lin

open Mathri.IR

private theorem wordAt_nf (Γ : List Ty) (j : ℕ) : (wordAt Γ j).hasFail = false := by
  unfold wordAt; split <;> rfl

private theorem ref_nf (Γ : List Ty) (m i : ℕ) : (Lin.ref Γ m i).hasFail = false := by
  unfold Lin.ref; split
  · exact wordAt_nf _ _
  · rfl

private theorem WE.exp_nf (Γ : List Ty) (m : ℕ) (e : WE) : (e.exp Γ m).hasFail = false := by
  induction e with
  | sel c a b ihc iha ihb => cases c <;> simp_all [WE.exp, Exp.hasFail, ref_nf, wordAt_nf]
  | _ => simp_all [WE.exp, Exp.hasFail, ref_nf, wordAt_nf]

private theorem tupE_nf (Γ : List Ty) (m : ℕ) (σ : ℕ → WE) (idxs : List ℕ) :
    (tupE Γ m σ idxs).hasFail = false := by
  induction idxs <;> simp_all [tupE, Exp.hasFail, WE.exp_nf]

private theorem compileI_nf (pol : List Step → Pol) :
    ∀ (p : List Step) {t : Ty} (inl : Pol) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t),
      (∀ Γ' m' σ', (k Γ' m' σ').hasFail = false) →
      ∀ (Γ : List Ty) (m n : ℕ) (σ : ℕ → WE), (compileI pol inl k Γ m n σ p).hasFail = false
  | [], _, _, _, hk, Γ, m, _, σ => by
      rw [compileI]; exact hk Γ m σ
  | .ins i _ :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      split
      · exact compileI_nf pol p inl k hk Γ m (n + 1) _
      · simp only [Exp.hasFail, WE.exp_nf, compileI_nf pol p inl k hk, Bool.or_false]
  | .call name hint body outs args _ _ :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      simp only [Exp.hasFail, tupE_nf, compileI_nf pol p inl k hk,
        compileI_nf pol body _ _ (fun Γ' m' σ' => tupE_nf Γ' m' σ' outs), Bool.or_false]
  | .note _ :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      simp only [Exp.hasFail, compileI_nf pol p inl k hk]
termination_by p => sizeOf p
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

/-- **A compiled word program has no `fail` node** if its continuation adds none. -/
theorem compile_nf {t : Ty} (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t)
    (hk : ∀ Γ' e, e.hasFail = false → (k Γ' e).hasFail = false) (Γ : List Ty) (p : List Step)
    (o : ℕ) : (compile k Γ p o).hasFail = false := by
  rw [compile, compileT_eq]
  exact compileI_nf _ _ _ _ (fun _ _ _ => hk _ _ (WE.exp_nf _ _ _)) _ _ _ _

end Mathri.IR.Lin
