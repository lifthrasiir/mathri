/-
Word programs in any rounding mode: an expression without a rounded operation (`Exp.noRnd`) means
the same in every mode (`Exp.evalM_of_noRnd`), and a compiled word program has none
(`Lin.compile_noRnd`) when its continuation adds none. So `Lin.compile_spec`, stated for `evalP`,
holds for `evalM m` too.
-/
module

public import Mathri.IR.LinInline
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- Whether an expression has no operation that rounds (binary32 or binary64 arithmetic,
conversions, square roots) and no test of the mode (`isRn`), in a called function's body
included. -/
def Exp.noRnd {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .fma _ _ _ | .cvt _ | .ext _ | .rnd _ | .add64 _ _
  | .sub64 _ _ | .mul64 _ _ | .div64 _ _ | .cvt64 _ | .fma64 _ _ _ | .sqrt _ | .sqrt64 _
  | .isRn => false
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ => true
  | .xor a b | .and a b | .or a b | .iadd a b | .isub a b | .imul a b | .umulhi a b | .shlv a b
  | .shrv a b
  | .ult a b | .eq a b | .lt a b | .lt64 a b | .tcons a b | .let_ _ a b | .unpack a b _
  | .call _ _ a b _ | .flag _ a b => a.noRnd && b.noRnd
  | .ite c a b => c.noRnd && a.noRnd && b.noRnd
  | .neg a | .abs a | .bits a | .ofBits a | .shl a _ | .shr a _ | .zext a | .trunc a | .table _ _ a
  | .bits64 a | .ofBits64 a | .neg64 a | .opq64 a | .expect a _ | .prim _ a | .note _ a
  | .fail a => a.noRnd

-- One tactic block serves every constructor: for the rounded ones the first `simp` closes the goal.
set_option linter.unusedTactic false in
/-- **Without a rounded operation, every mode means the same.** -/
theorem Exp.evalM_of_noRnd (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (h : e.noRnd = true) (ρ : Env Γ) : e.evalM m pool ρ = e.evalP pool ρ := by
  induction e with
  | _ =>
    simp only [Exp.noRnd, Bool.and_eq_true, Bool.false_eq_true] at h
    all_goals simp only [Exp.evalM, Exp.evalP, *]

namespace Lin

private theorem wordAt_nr (Γ : List Ty) (j : ℕ) : (wordAt Γ j).noRnd = true := by
  unfold wordAt; split <;> rfl

private theorem ref_nr (Γ : List Ty) (m i : ℕ) : (Lin.ref Γ m i).noRnd = true := by
  unfold Lin.ref; split
  · exact wordAt_nr _ _
  · rfl

private theorem WE.exp_nr (Γ : List Ty) (m : ℕ) (e : WE) : (e.exp Γ m).noRnd = true := by
  induction e with
  | sel c a b ihc iha ihb => cases c <;> simp_all [WE.exp, Exp.noRnd, ref_nr, wordAt_nr]
  | _ => simp_all [WE.exp, Exp.noRnd, ref_nr, wordAt_nr]

private theorem tupE_nr (Γ : List Ty) (m : ℕ) (σ : ℕ → WE) (idxs : List ℕ) :
    (tupE Γ m σ idxs).noRnd = true := by
  induction idxs <;> simp_all [tupE, Exp.noRnd, WE.exp_nr]

private theorem compileI_nr (pol : List Step → Pol) :
    ∀ (p : List Step) {t : Ty} (inl : Pol) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t),
      (∀ Γ' m' σ', (k Γ' m' σ').noRnd = true) →
      ∀ (Γ : List Ty) (m n : ℕ) (σ : ℕ → WE), (compileI pol inl k Γ m n σ p).noRnd = true
  | [], _, _, _, hk, Γ, m, _, σ => by
      rw [compileI]; exact hk Γ m σ
  | .ins i _ :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      split
      · exact compileI_nr pol p inl k hk Γ m (n + 1) _
      · simp only [Exp.noRnd, WE.exp_nr, compileI_nr pol p inl k hk, Bool.and_true]
  | .call name hint body outs args _ _ :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      simp only [Exp.noRnd, tupE_nr, compileI_nr pol p inl k hk,
        compileI_nr pol body _ _ (fun Γ' m' σ' => tupE_nr Γ' m' σ' outs), Bool.and_true]
  | .note _ :: p, _, inl, k, hk, Γ, m, n, σ => by
      rw [compileI]
      simp only [Exp.noRnd, compileI_nr pol p inl k hk]
termination_by p => sizeOf p
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

/-- **A compiled word program has no rounded operation** if its continuation adds none. -/
theorem compile_noRnd {t : Ty} (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t)
    (hk : ∀ Γ' e, e.noRnd = true → (k Γ' e).noRnd = true) (Γ : List Ty) (p : List Step)
    (o : ℕ) : (compile k Γ p o).noRnd = true := by
  rw [compile, compileT_eq]
  exact compileI_nr _ _ _ _ (fun _ _ _ => hk _ _ (WE.exp_nr _ _ _)) _ _ _ _

end Lin

end Mathri.IR
