/-
Compiling word programs with inlining (prototype).

`Mathri.IR.Lin.compile` binds every word, so a program prints one operation per line. `compileI`
binds a word only when a policy says so; any other word becomes an expression over the bound ones
(`σ`), substituted where it is read. Constants, copies and words read once then print inline, and a
program prints as expressions over its shared words.

The policy is any function: `compileI_spec` holds for every choice, so the choice (`stdPol`: from
how often each word is read) is no part of the proof.
-/
import Mathri.IR.LinExp

namespace Mathri.IR.LinE

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

/-! ## Expressions over the bound words -/

namespace WE

/-- Every word reference is below `m`. -/
def RefsLt (m : ℕ) : WE → Prop
  | .ref i => i < m
  | .inp _ | .const _ => True
  | .add a b | .sub a b | .mul a b | .and a b | .or a b | .xor a b | .ltu a b =>
      a.RefsLt m ∧ b.RefsLt m
  | .shl a _ | .shr a _ | .tab _ a => a.RefsLt m
  | .sel c a b => c.RefsLt m ∧ a.RefsLt m ∧ b.RefsLt m

theorem RefsLt.mono {m m' : ℕ} (hm : m ≤ m') {e : WE} (h : e.RefsLt m) : e.RefsLt m' := by
  induction e with
  | ref _ => exact Nat.lt_of_lt_of_le h hm
  | inp _ | const _ => trivial
  | sel _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | shl _ _ ih | shr _ _ ih | tab _ _ ih => exact ih h
  | _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- Words appended after the ones an expression reads do not change it. -/
theorem sem_append (ρ₀ : Env Γ₀) {bs : List (BitVec 64)} (ws : List (BitVec 64)) :
    ∀ {e : WE}, e.RefsLt bs.length → e.sem ρ₀ (bs ++ ws) = e.sem ρ₀ bs
  | .ref _, h => List.getD_append _ _ _ _ h
  | .inp _, _ | .const _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .and a b, h | .or a b, h | .xor a b, h => by
      simp only [sem, sem_append ρ₀ ws h.1, sem_append ρ₀ ws h.2]
  | .ltu a b, h => by simp only [sem, sem_append ρ₀ ws h.1, sem_append ρ₀ ws h.2]
  | .shl a _, h | .shr a _, h => by simp only [sem, sem_append ρ₀ ws (e := a) h]
  | .tab _ a, h => by simp only [sem, sem_append ρ₀ ws (e := a) h]
  | .sel c a b, h => by
      simp only [sem, sem_append ρ₀ ws h.1, sem_append ρ₀ ws h.2.1, sem_append ρ₀ ws h.2.2]

/-- Each word reference `ref i` replaced by `σ i`. -/
def subst (σ : ℕ → WE) : WE → WE
  | .ref i => σ i
  | .inp k => .inp k
  | .const w => .const w
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .or a b => .or (a.subst σ) (b.subst σ)
  | .xor a b => .xor (a.subst σ) (b.subst σ)
  | .shl a s => .shl (a.subst σ) s
  | .shr a s => .shr (a.subst σ) s
  | .ltu a b => .ltu (a.subst σ) (b.subst σ)
  | .sel c a b => .sel (c.subst σ) (a.subst σ) (b.subst σ)
  | .tab ws i => .tab ws (i.subst σ)

theorem subst_refsLt {σ : ℕ → WE} {m : ℕ} (hσ : ∀ i, (σ i).RefsLt m) : ∀ e : WE, (e.subst σ).RefsLt m
  | .ref i => hσ i
  | .inp _ | .const _ => trivial
  | .add a b | .sub a b | .mul a b | .and a b | .or a b | .xor a b | .ltu a b =>
      ⟨subst_refsLt hσ a, subst_refsLt hσ b⟩
  | .shl a _ | .shr a _ | .tab _ a => subst_refsLt hσ a
  | .sel c a b => ⟨subst_refsLt hσ c, subst_refsLt hσ a, subst_refsLt hσ b⟩

theorem subst_sem {ρ₀ : Env Γ₀} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (hσ : ∀ i, (σ i).sem ρ₀ bs = vs.getD i 0) : ∀ e : WE, (e.subst σ).sem ρ₀ bs = e.sem ρ₀ vs
  | .ref i => hσ i
  | .inp _ | .const _ => rfl
  | .add a b | .sub a b | .mul a b | .and a b | .or a b | .xor a b | .ltu a b => by
      simp only [subst, sem, subst_sem hσ a, subst_sem hσ b]
  | .shl a _ | .shr a _ | .tab _ a => by simp only [subst, sem, subst_sem hσ a]
  | .sel c a b => by simp only [subst, sem, subst_sem hσ c, subst_sem hσ a, subst_sem hσ b]

/-- Leaves cost nothing to repeat: constants, inputs and bound words. -/
def leaf : WE → Bool
  | .ref _ | .inp _ | .const _ => true
  | _ => false

/-- The number of nodes. -/
def size : WE → ℕ
  | .ref _ | .inp _ | .const _ => 1
  | .add a b | .sub a b | .mul a b | .and a b | .or a b | .xor a b | .ltu a b => a.size + b.size + 1
  | .shl a _ | .shr a _ | .tab _ a => a.size + 1
  | .sel c a b => c.size + a.size + b.size + 1

/-- The word references, with repetitions. -/
def refs : WE → List ℕ
  | .ref i => [i]
  | .inp _ | .const _ => []
  | .add a b | .sub a b | .mul a b | .and a b | .or a b | .xor a b | .ltu a b => a.refs ++ b.refs
  | .shl a _ | .shr a _ | .tab _ a => a.refs
  | .sel c a b => c.refs ++ a.refs ++ b.refs

end WE

/-- An instruction of `Mathri.IR.Lin` as an expression. -/
def _root_.Mathri.IR.Lin.Ins.toWE : Ins → WE
  | .const w => .const w
  | .add i j => .add (.ref i) (.ref j)
  | .sub i j => .sub (.ref i) (.ref j)
  | .mul i j => .mul (.ref i) (.ref j)
  | .and i j => .and (.ref i) (.ref j)
  | .or i j => .or (.ref i) (.ref j)
  | .xor i j => .xor (.ref i) (.ref j)
  | .shl i s => .shl (.ref i) s
  | .shr i s => .shr (.ref i) s
  | .ltu i j => .ltu (.ref i) (.ref j)
  | .sel c i j => .sel (.ref c) (.ref i) (.ref j)
  | .tab ws i => .tab ws (.ref i)
  | .inp k => .inp k

theorem _root_.Mathri.IR.Lin.Ins.toWE_sem (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) (i : Ins) :
    i.toWE.sem ρ₀ vs = i.sem ρ₀ vs := by
  cases i <;> rfl

/-! ## The compiler -/

/-- `σ` with the word `n` set to `e`. -/
def upd (σ : ℕ → WE) (n : ℕ) (e : WE) : ℕ → WE := fun i => if i = n then e else σ i

/-- A callee's words: its arguments, bound at levels `0 … n - 1`. -/
def argσ (n : ℕ) : ℕ → WE := fun i => if i < n then .ref i else .const 0

/-- `σ` with the `len` words from `n` on bound at levels `m, m + 1, …`. -/
def outσ (σ : ℕ → WE) (n m len : ℕ) : ℕ → WE := fun i =>
  if n ≤ i ∧ i < n + len then .ref (m + (i - n)) else σ i

/-- The words `idxs` as a tuple. -/
def tupE (Γ : List Ty) (m : ℕ) (σ : ℕ → WE) :
    (idxs : List ℕ) → Exp Γ (.tup (List.replicate idxs.length .u64))
  | [] => .tnil
  | i :: is => .tcons ((σ i).exp Γ m) (tupE Γ m σ is)

/-- The size of a program, for the compiler's recursion into callees. -/
noncomputable def sz : List Step → ℕ
  | [] => 0
  | .bind _ :: p => 1 + sz p
  | .old s :: p => 1 + sizeOf s + sz p

theorem sz_old (l : List Lin.Step) : sz (l.map .old) + 1 = sizeOf l := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.map_cons, sz, List.cons.sizeOf_spec]; omega

theorem sz_lt_bind (e : WE) (p : List Step) : sz p < sz (.bind e :: p) := by
  simp only [sz]; omega

theorem sz_lt_ins (i : Ins) (p : List Step) : sz (.bind i.toWE :: p) < sz (.old (.ins i) :: p) := by
  have : sizeOf (Lin.Step.ins i) = 1 + sizeOf i := rfl
  simp only [sz]; omega

theorem sz_lt_body (name : String) (hint : Inline) (body : List Lin.Step) (outs args : List ℕ)
    (p : List Step) : sz (body.map .old) < sz (.old (.call name hint body outs args) :: p) := by
  have h1 := sz_old body
  simp only [sz, Lin.Step.call.sizeOf_spec]; omega

theorem sz_lt_tail (s : Lin.Step) (p : List Step) : sz p < sz (.old s :: p) := by
  simp only [sz]; omega

/-- The chain of a program in `Γ`, with `m` words bound and `n` computed, `σ` giving each word as
an expression over the bound ones, continued by `k`. A word is bound when `inl` says no; a callee
is compiled with its own decisions `pol body`. -/
def compileI {t : Ty} (pol : List Step → ℕ → WE → Bool) (inl : ℕ → WE → Bool)
    (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) :
    (Γ : List Ty) → (m n : ℕ) → (σ : ℕ → WE) → List Step → Exp Γ t
  | Γ, m, _, σ, [] => k Γ m σ
  | Γ, m, n, σ, .bind e :: p =>
      if inl n (e.subst σ) then compileI pol inl k Γ m (n + 1) (upd σ n (e.subst σ)) p
      else .let_ ((e.subst σ).exp Γ m) (compileI pol inl k (.u64 :: Γ) (m + 1) (n + 1) (upd σ n (.ref m)) p)
  | Γ, m, n, σ, .old (.ins i) :: p => compileI pol inl k Γ m n σ (.bind i.toWE :: p)
  | Γ, m, n, σ, .old (.call name hint body outs args) :: p =>
      .unpack (.call name hint
          (compileI pol (pol (body.map .old)) (fun Γ' m' σ' => tupE Γ' m' σ' outs) _ args.length
            args.length (argσ args.length) (body.map .old))
          (tupE Γ m σ args))
        (compileI pol inl k (wordsCtx outs.length Γ) (m + outs.length) (n + outs.length)
          (outσ σ n m outs.length) p)
termination_by _ _ _ _ p => sz p
decreasing_by
  all_goals first
    | exact sz_lt_bind _ _ | exact sz_lt_ins _ _ | exact sz_lt_body _ _ _ _ _ _ | exact sz_lt_tail _ _

/-! ## The chain means the run -/

/-- What `σ` says: `n` words computed, each the value of its expression over the `m` bound ones. -/
def Inv (ρ₀ : Env Γ₀) (m n : ℕ) (σ : ℕ → WE) (bs vs : List (BitVec 64)) : Prop :=
  vs.length = n ∧ (∀ i, (σ i).RefsLt m) ∧ ∀ i, (σ i).sem ρ₀ bs = vs.getD i 0

theorem getD_snoc_ne {vs : List (BitVec 64)} {x : BitVec 64} {i : ℕ} (h : i ≠ vs.length) :
    (vs ++ [x]).getD i 0 = vs.getD i 0 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem inv_nil (ρ₀ : Env Γ₀) : Inv ρ₀ 0 0 (fun _ => .const 0) [] [] :=
  ⟨rfl, fun _ => trivial, fun _ => by simp [WE.sem]⟩

/-- A word inlined: its expression joins `σ`. -/
theorem inv_inl {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (h : Inv ρ₀ m n σ bs vs) (e : WE) :
    Inv ρ₀ m (n + 1) (upd σ n (e.subst σ)) bs (vs ++ [e.sem ρ₀ vs]) := by
  obtain ⟨hl, hr, hs⟩ := h
  refine ⟨by simp [hl], fun i => ?_, fun i => ?_⟩
  · unfold upd; split
    · exact WE.subst_refsLt hr e
    · exact hr i
  · unfold upd; split
    · subst i; rw [WE.subst_sem hs, ← hl]; simp
    · rw [hs i, getD_snoc_ne (by omega)]

/-- A word bound at level `m`. -/
theorem inv_bind {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (hb : bs.length = m) (h : Inv ρ₀ m n σ bs vs) (x : BitVec 64) :
    Inv ρ₀ (m + 1) (n + 1) (upd σ n (.ref m)) (bs ++ [x]) (vs ++ [x]) := by
  obtain ⟨hl, hr, hs⟩ := h
  refine ⟨by simp [hl], fun i => ?_, fun i => ?_⟩
  · unfold upd; split
    · show m < m + 1; omega
    · exact WE.RefsLt.mono (by omega) (hr i)
  · unfold upd; split
    · subst i; simp [WE.sem, ← hb, ← hl]
    · rw [WE.sem_append ρ₀ [x] (hb ▸ hr i), hs i, getD_snoc_ne (by omega)]

/-- The words `len` words bound by a call. -/
theorem inv_out {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (hb : bs.length = m) (h : Inv ρ₀ m n σ bs vs) (os : List (BitVec 64)) :
    Inv ρ₀ (m + os.length) (n + os.length) (outσ σ n m os.length) (bs ++ os) (vs ++ os) := by
  obtain ⟨hl, hr, hs⟩ := h
  refine ⟨by simp [hl], fun i => ?_, fun i => ?_⟩
  · unfold outσ; split
    · show m + (i - n) < m + os.length; omega
    · exact WE.RefsLt.mono (by omega) (hr i)
  · unfold outσ; split
    · rename_i hi
      simp only [WE.sem]
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      congr 1; omega
    · rename_i hi
      rw [WE.sem_append ρ₀ os (hb ▸ hr i), hs i]
      by_cases hin : i < n
      · rw [List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

/-- A callee's start: its arguments, bound. -/
theorem inv_arg (ws : List (BitVec 64)) : Inv (Env.nil : Env []) ws.length ws.length (argσ ws.length) ws ws := by
  refine ⟨rfl, fun i => ?_, fun i => ?_⟩
  · unfold argσ; split
    · assumption
    · trivial
  · unfold argσ; split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]; rfl

theorem tupE_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE}
    {Γ : List Ty} {ρ : Env Γ} {bs vs : List (BitVec 64)} (hr : Rel ρ₀ m ρ bs) (h : Inv ρ₀ m n σ bs vs) :
    ∀ idxs : List ℕ, (tupE Γ m σ idxs).evalP pool ρ = tupOf vs idxs
  | [] => rfl
  | i :: is => by
      simp only [tupE, Exp.evalP, tupOf, WE.exp_eval pool hr, h.2.2 i, tupE_eval pool hr h is]

/-- The word `i`, as the compiler left it. -/
theorem σ_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE}
    {Γ : List Ty} {ρ : Env Γ} {bs vs : List (BitVec 64)} (hr : Rel ρ₀ m ρ bs) (h : Inv ρ₀ m n σ bs vs)
    (i : ℕ) : ((σ i).exp Γ m).evalP pool ρ = vs.getD i 0 := by
  rw [WE.exp_eval pool hr, h.2.2 i]

theorem run_ins (ρ₀ : Env Γ₀) (i : Ins) (p : List Step) (vs : List (BitVec 64)) :
    run ρ₀ (.old (.ins i) :: p) vs = run ρ₀ (.bind i.toWE :: p) vs := by
  simp only [run, Step.out, Lin.Step.out, Ins.toWE_sem]

/-- **The chain means the run**, whatever the decisions. -/
theorem compileI_spec (pool : Nat → FloatLib.Floats.Binary32) (pol : List Step → ℕ → WE → Bool) :
    ∀ (p : List Step) {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {t : Ty} (Q : t.denote → Prop)
      (inl : ℕ → WE → Bool) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t)
      (Γ : List Ty) (m n : ℕ) (σ : ℕ → WE) (ρ : Env Γ) (bs vs : List (BitVec 64)),
      Rel ρ₀ m ρ bs → Inv ρ₀ m n σ bs vs →
      (∀ (Γ' : List Ty) (m' n' : ℕ) (σ' : ℕ → WE) (ρ' : Env Γ') (bs' : List (BitVec 64)),
        Rel ρ₀ m' ρ' bs' → Inv ρ₀ m' n' σ' bs' (run ρ₀ p vs) → Q ((k Γ' m' σ').evalP pool ρ')) →
      Q ((compileI pol inl k Γ m n σ p).evalP pool ρ)
  | [], _, _, _, _, _, _, Γ, m, n, σ, ρ, bs, vs, hr, hi, hk => by
      rw [compileI]; exact hk Γ m n σ ρ bs hr hi
  | .bind e :: p, _, ρ₀, _, Q, inl, k, Γ, m, n, σ, ρ, bs, vs, hr, hi, hk => by
      rw [compileI]
      split
      · exact compileI_spec pool pol p ρ₀ Q inl k Γ m (n + 1) _ ρ bs _ hr (inv_inl hi e) hk
      · simp only [Exp.evalP]
        rw [WE.exp_eval pool hr, WE.subst_sem hi.2.2]
        have hb : bs.length = m := hr.1
        exact compileI_spec pool pol p ρ₀ Q inl k _ (m + 1) (n + 1) _ _ _ _ (rel_cons hr _)
          (inv_bind hb hi _) hk
  | .old (.ins i) :: p, _, ρ₀, _, Q, inl, k, Γ, m, n, σ, ρ, bs, vs, hr, hi, hk => by
      rw [compileI]
      exact compileI_spec pool pol (.bind i.toWE :: p) ρ₀ Q inl k Γ m n σ ρ bs vs hr hi
        (fun Γ' m' n' σ' ρ' bs' hr' hi' => hk Γ' m' n' σ' ρ' bs' hr' (by rwa [run_ins]))
  | .old (.call name hint body outs args) :: p, _, ρ₀, _, Q, inl, k, Γ, m, n, σ, ρ, bs, vs, hr, hi,
      hk => by
      rw [compileI]
      simp only [Exp.evalP]
      rw [tupE_eval pool hr hi]
      -- the callee: from its arguments' words, the tuple of its run's words `outs`
      set ws := args.map (vs.getD · 0) with hws
      have hc := rel_pushT (ρ₀ := (Env.nil : Env [])) vs args (rel_nil .nil)
      simp only [Nat.zero_add, List.nil_append] at hc
      have hwl : ws.length = args.length := by simp [hws]
      have hib : Inv (Env.nil : Env []) args.length args.length (argσ args.length) ws ws :=
        hwl ▸ inv_arg ws
      have hcallee := compileI_spec pool pol (body.map .old) (Env.nil : Env [])
        (· = tupOf (Lin.run (Γ₀ := []) .nil body ws) outs) (pol (body.map .old))
        (fun Γ' m' σ' => tupE Γ' m' σ' outs) _ args.length args.length (argσ args.length) _ ws ws
        hc hib (fun Γ' m' n' σ' ρ' bs' hr' hi' => by
          rw [run_old] at hi'
          exact tupE_eval pool hr' hi' outs)
      rw [hcallee]
      have hb : bs.length = m := hr.1
      have hrel := rel_pushT (Lin.run (Γ₀ := []) .nil body ws) outs hr
      have hinv := inv_out hb hi (outs.map ((Lin.run (Γ₀ := []) .nil body ws).getD · 0))
      simp only [List.length_map] at hinv
      refine compileI_spec pool pol p ρ₀ Q inl k _ (m + outs.length) (n + outs.length) _ _ _ _ hrel hinv
        (fun Γ' m' n' σ' ρ' bs' hr' hi' => hk Γ' m' n' σ' ρ' bs' hr' ?_)
      simpa [run, Step.out, Lin.Step.out, hws] using hi'
termination_by p => sz p
decreasing_by
  all_goals first
    | exact sz_lt_bind _ _ | exact sz_lt_ins _ _ | exact sz_lt_body _ _ _ _ _ _ | exact sz_lt_tail _ _

/-! ## The program -/

/-- A program's chain in `Γ`, with the decisions `pol p`, continued by `k`. -/
def compileT {t : Ty} (pol : List Step → ℕ → WE → Bool) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t)
    (Γ : List Ty) (p : List Step) : Exp Γ t :=
  compileI pol (pol p) k Γ 0 0 (fun _ => .const 0) p

theorem compileT_spec (pool : Nat → FloatLib.Floats.Binary32) (pol : List Step → ℕ → WE → Bool)
    {Γ : List Ty} (ρ : Env Γ) {t : Ty} (Q : t.denote → Prop)
    (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) (p : List Step)
    (hk : ∀ (Γ' : List Ty) (m' n' : ℕ) (σ' : ℕ → WE) (ρ' : Env Γ') (bs' : List (BitVec 64)),
      Rel ρ m' ρ' bs' → Inv ρ m' n' σ' bs' (run ρ p []) → Q ((k Γ' m' σ').evalP pool ρ')) :
    Q ((compileT pol k Γ p).evalP pool ρ) :=
  compileI_spec pool pol p ρ Q (pol p) k Γ 0 0 _ ρ [] [] (rel_nil ρ) (inv_nil ρ) hk

/-! ## The decisions -/

/-- How often each word is read by the steps of `p`. -/
def useCounts (p : List Step) : Array ℕ := Id.run do
  let mut u : Array ℕ := Array.replicate (width p) 0
  for s in p do
    let rs := match s with
      | .bind e => e.refs
      | .old (.ins i) => i.toWE.refs
      | .old (.call _ _ _ _ args) => args
    for r in rs do
      u := u.modify r (· + 1)
  return u

/-- The standard decisions: inline leaves, and expressions of at most `cap` nodes read at most once. -/
def stdPol (p : List Step) (cap : ℕ := 40) : ℕ → WE → Bool :=
  let u := useCounts p
  fun n e => e.leaf || (u.getD n 0 ≤ 1 && e.size ≤ cap)

/-! ## Programs of `Mathri.IR.Lin` -/

/-- A program of `Mathri.IR.Lin` compiled with the standard decisions, continued by `k` on its
word `o`. -/
def compileL {t : Ty} (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t) (Γ : List Ty)
    (p : List Lin.Step) (o : ℕ) : Exp Γ t :=
  compileT stdPol (fun Γ' m σ => k Γ' ((σ o).exp Γ' m)) Γ (p.map .old)

/-- **The chain means the run**: `k` sees an expression worth the run's word `o`. -/
theorem compileL_spec (pool : Nat → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {t : Ty}
    (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t) (p : List Lin.Step) (o : ℕ) (Q : t.denote → Prop)
    (hk : ∀ (Γ' : List Ty) (ρ' : Env Γ') (e : Exp Γ' .u64),
      e.evalP pool ρ' = (Lin.run ρ p []).getD o 0 → Q ((k Γ' e).evalP pool ρ')) :
    Q ((compileL k Γ p o).evalP pool ρ) :=
  compileT_spec pool _ ρ Q _ _ fun Γ' _ _ _ ρ' _ hr hi =>
    hk Γ' ρ' _ (by rw [σ_eval pool hr hi, run_old])

end Mathri.IR.LinE
