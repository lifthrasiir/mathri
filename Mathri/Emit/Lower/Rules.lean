/-
The rules of `Mathri.Emit.Lower` that look at one node and its parts: tests for equality and zero, signs
moved in a float register, the word of `|x|`, the low bits of a word, and names for the operands of a comparison.
-/
module

public import Mathri.Emit.Lower.Select
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR FloatLib.Floats

variable {Γ : List Ty}

/-- A rule that keeps the meaning. -/
def Good (f : Rule) : Prop :=
  ∀ (cold : Bool) {Γ : List Ty} {t : Ty} (e : Exp Γ t), (f cold e).Same e

/-! ## Equality -/

/-- `(x ^ y) < 1`, as word programs test equality, is `x = y`, and `a < 1` is `a = 0`. -/
def eqRule : Rule := fun _ _ _ e =>
  match e with
  | @Exp.ult _ n a b =>
    if isW 1 b && decide (1 < n) then match a with
      | .xor x y => .eq x y
      | a => .eq a (.word 0)
    else .ult a b
  | e => e

private theorem lt_one {n : Nat} (hn : 1 < n) (a : BitVec n) :
    decide (a.toNat < (BitVec.ofNat n 1).toNat) = decide (a = 0#n) := by
  have h1 : (BitVec.ofNat n 1).toNat = 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
  rw [h1]
  refine decide_eq_decide.2 ⟨fun h => BitVec.eq_of_toNat_eq (by simpa using h), fun h => by simp [h]⟩

theorem eqRule_good : Good eqRule := by
  intro cold Γ t e
  unfold eqRule
  split
  · rename_i n a b
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hb : ∀ pool ρ, b.failsP pool ρ = false := by
        intro pool ρ; cases b <;> first | rfl | simp [isW] at h
      split
      · rename_i x y
        refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
        · simp only [Exp.evalM]
          rw [isW_spec h.1]
          exact (decide_eq_decide.2 BitVec.xor_eq_zero_iff.symm).trans
            (lt_one h.2 (x.evalM m pool ρ ^^^ y.evalM m pool ρ)).symm
        · simp only [Exp.failsP, hb, Bool.or_false]
      · refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
        · simp only [Exp.evalM]
          rw [isW_spec h.1, lt_one h.2]; rfl
        · simp only [Exp.failsP, hb]
    · exact .refl _
  · exact .refl _

/-! ## Signs, in the register the value is in -/

/-- `x` and `w` in the word `bits x ^ w` of a binary32. -/
def signF (a : Exp Γ .u32) : Exp Γ .f32 :=
  match a with
  | .xor b w => match b with
    | .bits x => match w with
      | .and w m => if isW 0x80000000 m then .prim Prim.flipsignf (args2 x w)
          else .prim Prim.xorf (args2 x (.and w m))
      | w => .prim Prim.xorf (args2 x w)
    | b => .ofBits (.xor b w)
  | a => .ofBits a

/-- The double of a word: its sign flipped, cleared, or given another's sign. -/
def signD (a : Exp Γ .u64) : Exp Γ .f64 :=
  match a with
  | .xor b w =>
    if isW 0x8000000000000000 w then .prim Prim.ndouble (args1 b) else
    match b with
    | .bits64 x => match w with
      | .and w m => if isW 0x8000000000000000 m then .prim Prim.flipsignd (args2 x w)
          else .ofBits64 (.xor (.bits64 x) (.and w m))
      | w => .ofBits64 (.xor (.bits64 x) w)
    | b => .ofBits64 (.xor b w)
  | .and b w =>
    if isW 0x7fffffffffffffff w then match b with
      | .bits64 x => .prim Prim.fabs (args1 x)
      | b => .prim Prim.adouble (args1 b)
    else .ofBits64 (.and b w)
  | a => .ofBits64 a

def signRule : Rule := fun _ _ _ e =>
  match e with
  | .ofBits a => signF a
  | .ofBits64 a => signD a
  | e => e

theorem isW_failsP {n k : Nat} {a : Exp Γ (.bv n)} (h : isW k a = true) (pool : Nat → Binary32)
    (ρ : Env Γ) : a.failsP pool ρ = false := by
  cases a <;> first | rfl | simp [isW] at h

private theorem signF_same (a : Exp Γ .u32) : (signF a).Same (.ofBits a) := by
  unfold signF
  split
  · split
    · split
      · split
        · rename_i h
          exact ⟨fun m pool ρ => by simp only [Exp.evalM, isW_spec h]; rfl,
            fun pool ρ => by simp [Exp.failsP, isW_failsP h]⟩
        · exact ⟨fun m pool ρ => rfl, fun pool ρ => by simp [Exp.failsP]⟩
      · exact ⟨fun m pool ρ => rfl, fun pool ρ => by simp [Exp.failsP]⟩
    · exact .refl _
  · exact .refl _

private theorem signD_same (a : Exp Γ .u64) : (signD a).Same (.ofBits64 a) := by
  unfold signD
  split
  · split
    · rename_i h
      exact ⟨fun m pool ρ => by simp only [Exp.evalM, isW_spec h]; rfl,
        fun pool ρ => by simp [Exp.failsP, isW_failsP h]⟩
    · split
      · split
        · split
          · rename_i h
            exact ⟨fun m pool ρ => by simp only [Exp.evalM, isW_spec h]; rfl,
              fun pool ρ => by simp [Exp.failsP, isW_failsP h]⟩
          · exact .refl _
        · exact .refl _
      · exact .refl _
  · split
    · rename_i h
      split
      · exact ⟨fun m pool ρ => by simp only [Exp.evalM, isW_spec h]; rfl,
          fun pool ρ => by simp [Exp.failsP, isW_failsP h]⟩
      · exact ⟨fun m pool ρ => by simp only [Exp.evalM, isW_spec h]; rfl,
          fun pool ρ => by simp [Exp.failsP, isW_failsP h]⟩
    · exact .refl _
  · exact .refl _

theorem signRule_good : Good signRule := by
  intro cold Γ t e
  unfold signRule
  split
  · exact signF_same _
  · exact signD_same _
  · exact .refl _

/-! ## The word of `|x|`, from that of `x` -/

/-- `x` if the expression is the double `|x|` of a variable `x`: its word with the sign cleared. -/
def isAbsVar {t : Ty} : Exp Γ t → Bool
  | .ofBits64 a => match a with
    | .and b w => match b with
      | .bits64 (.var _) => isW 0x7fffffffffffffff w
      | _ => false
    | _ => false
  | _ => false

theorem isAbsVar_hasFail {t : Ty} {e : Exp Γ t} (h : isAbsVar e = true) : e.hasFail = false := by
  unfold isAbsVar at h
  repeat' split at h
  all_goals first
    | cases h
    | (rename_i w _ _; cases w <;> first | rfl | simp [isW] at h)

/-- The word of a double, without the way through a float register. -/
def wordOf {t : Ty} : Exp Γ t → Option (Exp Γ .u64)
  | .ofBits64 a => some a
  | _ => none

theorem wordOf_spec {e : Exp Γ .f64} {a : Exp Γ .u64} (h : wordOf e = some a) : e = .ofBits64 a := by
  cases e <;> simp [wordOf] at h
  rw [h]

/-- The word of a variable that is `|x|` is computed from the word of `x`. Left to the compiler, that is a
mask of 63 bits, for which x86 compilers take `bzhi` with a false dependency (`mathri_abits64`). -/
def absHook : Hook where
  node := fun D e => match e with
    | .bits64 (.var i) => ((D.look i).bind wordOf).getD (.bits64 (.var i))
    | e => e
  keep := fun _ e => if isAbsVar e then some e.lift else none

theorem absHook_sound : absHook.Sound where
  eval := fun D e m pool ρ h => by
    unfold absHook; dsimp only; split
    · rename_i i
      cases hd : (D.look i).bind wordOf with
      | none => rfl
      | some a =>
        obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 hd
        have hv := (h.look i d h1).1
        rw [wordOf_spec h2] at hv
        simp only [Option.getD_some, Exp.evalM] at hv ⊢
        rw [← hv, Mathri.F64.toNatBits_ofNatBits64 _ (BitVec.isLt _)]
        simp
    · rfl
  fails := fun D e pool ρ h => by
    unfold absHook; dsimp only; split
    · rename_i i
      cases hd : (D.look i).bind wordOf with
      | none => rfl
      | some a =>
        obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 hd
        have hf := (h.look i d h1).2
        rw [wordOf_spec h2] at hf
        exact Exp.failsP_of_hasFail _ _ (by simpa [Exp.hasFail] using hf) _
    · rfl
  keep := fun D e d m pool ρ h hd => by
    unfold absHook at hd; dsimp only at hd
    split at hd
    · rename_i hi
      cases hd
      exact ⟨Exp.lift_evalM .., by rw [Exp.lift_hasFail]; exact isAbsVar_hasFail hi⟩
    · cases hd

/-! ## The low bits of a word: without a wide constant -/

/-- `k` if `w` is `2^k - 1`, `32 < k < 64`. -/
def lowK (w : BitVec 64) : Option Nat :=
  let k := Nat.log2 (w.toNat + 1)
  if 32 < k && k < 64 && w == BitVec.ofNat 64 (2 ^ k - 1) then some k else none

theorem lowK_spec {w : BitVec 64} {k : Nat} (h : lowK w = some k) : w = BitVec.ofNat 64 (2 ^ k - 1) := by
  unfold lowK at h
  dsimp only at h
  split at h
  · rename_i hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    cases h; exact hw.2
  · cases h

/-- `a & w`. -/
def lowAnd (a : Exp Γ .u64) (w : BitVec 64) : Exp Γ .u64 :=
  match lowK w with
  | none => .and a (.word w)
  | some k => match (if k = 63 then absOf a else none) with
    | some x => .prim Prim.abits64 (args1 x)
    | none => .prim (Prim.low64 k) (args1 a)
where
  /-- The double whose word `a` is. -/
  absOf (a : Exp Γ .u64) : Option (Exp Γ .f64) :=
    match a with
    | .bits64 x => some x
    | _ => none

private theorem absOf_spec {a : Exp Γ .u64} {x : Exp Γ .f64} (h : lowAnd.absOf a = some x) :
    a = .bits64 x := by
  cases a <;> simp [lowAnd.absOf] at h
  rw [h]

theorem lowAnd_same (a : Exp Γ .u64) (w : BitVec 64) : (lowAnd a w).Same (.and a (.word w)) := by
  unfold lowAnd
  split
  · exact .refl _
  · rename_i k hk
    have hw := lowK_spec hk
    split
    · rename_i x hx
      split at hx
      · rename_i h63
        rw [absOf_spec hx, hw, h63]
        exact ⟨fun _ _ _ => rfl, fun _ _ => by simp [Exp.failsP]⟩
      · cases hx
    · rw [hw]; exact ⟨fun _ _ _ => rfl, fun _ _ => by simp [Exp.failsP]⟩

def lowRule : Rule := fun _ _ _ e =>
  match e with
  | @Exp.and _ n a b =>
    if h : n = 64 then match b with
      | .word w => by subst h; exact lowAnd a w
      | b => .and a b
    else .and a b
  | e => e

theorem lowRule_good : Good lowRule := by
  intro cold Γ t e
  unfold lowRule
  split
  · split
    · rename_i h
      split
      · subst h; exact lowAnd_same _ _
      · exact .refl _
    · exact .refl _
  · exact .refl _

/-! ## Names for the operands of a comparison -/

/-- The renaming that puts `k` more bindings under variable 0. -/
def under1 {s u : Ty} : Ren (s :: Γ) (s :: u :: Γ) := fun v => match v with
  | .zero => .zero
  | .succ v => .succ (.succ v)

theorem under1_agree {s u : Ty} (x : s.denote) (y : u.denote) (ρ : Env Γ) :
    Ren.Agree (under1 (Γ := Γ) (s := s) (u := u)) (.cons x ρ) (.cons x (.cons y ρ)) := by
  intro t v; cases v <;> rfl

/-- The name of an operand of the condition `nm`. -/
def argName (nm : String) : String := if nm.isEmpty then "" else nm ++ "_arg"

/-- A binding of a comparison, `mk` one of `lt`, `ult`, …, with each operand that is not a variable or a
constant bound before it: a select then repeats the comparison where the condition is used. -/
def nameCmp {s t : Ty} (mk : {Δ : List Ty} → Exp Δ s → Exp Δ s → Exp Δ .bool) (nm : String)
    (x y : Exp Γ s) (body : Exp (.bool :: Γ) t) : Exp Γ t :=
  if isAtomE x then
    if isAtomE y then .let_ nm (mk x y) body
    else .let_ (argName nm) y (.let_ nm (mk x.lift (.var .zero)) (body.rename under1))
  else if isAtomE y then .let_ (argName nm) x (.let_ nm (mk (.var .zero) y.lift) (body.rename under1))
  else .let_ (argName nm) x (.let_ (argName nm) y.lift
    (.let_ nm (mk (.var (.succ .zero)) (.var .zero)) ((body.rename under1).rename under1)))

/-- What `nameCmp` asks of a comparison: it depends on its operands' values alone. -/
structure IsCmp {s : Ty} (mk : {Δ : List Ty} → Exp Δ s → Exp Δ s → Exp Δ .bool) : Prop where
  eval : ∀ {Δ Δ' : List Ty} (a b : Exp Δ s) (a' b' : Exp Δ' s) m pool (ρ : Env Δ) (ρ' : Env Δ'),
    a.evalM m pool ρ = a'.evalM m pool ρ' → b.evalM m pool ρ = b'.evalM m pool ρ' →
      (mk a b).evalM m pool ρ = (mk a' b').evalM m pool ρ'
  fails : ∀ {Δ : List Ty} (a b : Exp Δ s) pool (ρ : Env Δ),
    (mk a b).failsP pool ρ = (a.failsP pool ρ || b.failsP pool ρ)

theorem Exp.lift_failsP (pool : Nat → Binary32) {s t : Ty} (e : Exp Γ t) (x : s.denote) (ρ : Env Γ) :
    (e.lift (s := s)).failsP pool (.cons x ρ) = e.failsP pool ρ :=
  e.rename_failsP pool Var.succ ρ _ fun _ => rfl

theorem isAtomE_hasFail {t : Ty} {x : Exp Γ t} (h : isAtomE x = true) : x.hasFail = false := by
  unfold isAtomE at h
  split at h <;> first | rfl | cases h

theorem nameCmp_same {s t : Ty} {mk : {Δ : List Ty} → Exp Δ s → Exp Δ s → Exp Δ .bool} (hm : IsCmp mk)
    (nm : String) (x y : Exp Γ s) (body : Exp (.bool :: Γ) t) :
    (nameCmp mk nm x y body).Same (.let_ nm (mk x y) body) := by
  have e1 : ∀ {u : Ty} (a : Exp Γ u) (x' y' : Exp (u :: Γ) s) m pool (ρ : Env Γ),
      x'.evalM m pool (.cons (a.evalM m pool ρ) ρ) = x.evalM m pool ρ →
      y'.evalM m pool (.cons (a.evalM m pool ρ) ρ) = y.evalM m pool ρ →
      (Exp.let_ nm (mk x' y') (body.rename under1)).evalM m pool (.cons (a.evalM m pool ρ) ρ) =
        (Exp.let_ nm (mk x y) body).evalM m pool ρ := by
    intro u a x' y' m pool ρ hx hy
    simp only [Exp.evalM]
    rw [hm.eval x' y' x y m pool _ ρ hx hy]
    exact body.rename_evalM m pool _ _ _ (under1_agree _ _ _)
  unfold nameCmp
  split
  · rename_i hx
    split
    · exact .refl _
    · refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
      · exact e1 y _ _ m pool ρ (Exp.lift_evalM ..) rfl
      · simp only [Exp.failsP, hm.fails, Exp.lift_failsP, Exp.failsP_of_hasFail _ _ (isAtomE_hasFail hx),
          Bool.false_or]
        congr 1
        rw [← Exp.evalM_nearest, ← Exp.evalM_nearest, ← Exp.evalM_nearest,
          hm.eval _ _ x y .nearest pool _ ρ (Exp.lift_evalM ..) rfl]
        exact body.rename_failsP pool _ _ _ (under1_agree _ _ _)
  · split
    · rename_i hy
      refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
      · exact e1 x _ _ m pool ρ rfl (Exp.lift_evalM ..)
      · simp only [Exp.failsP, hm.fails, Exp.lift_failsP, Exp.failsP_of_hasFail _ _ (isAtomE_hasFail hy),
          Bool.false_or, Bool.or_false]
        congr 1
        rw [← Exp.evalM_nearest, ← Exp.evalM_nearest, ← Exp.evalM_nearest,
          hm.eval (.var .zero) y.lift x y .nearest pool (.cons (x.evalM .nearest pool ρ) ρ) ρ rfl
            (Exp.lift_evalM ..)]
        exact body.rename_failsP pool _ _ _ (under1_agree _ _ _)
    · refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
      · simp only [Exp.evalM]
        rw [hm.eval (.var (.succ .zero)) (.var .zero) x y m pool
          (.cons (y.lift.evalM m pool (.cons (x.evalM m pool ρ) ρ)) (.cons (x.evalM m pool ρ) ρ)) ρ rfl
          (Exp.lift_evalM m pool y _ ρ)]
        rw [Exp.rename_evalM m pool _ _ _ _ (under1_agree _ _ _)]
        exact body.rename_evalM m pool _ _ _ (under1_agree _ _ _)
      · simp only [Exp.failsP, hm.fails, Exp.lift_failsP, Bool.false_or, Bool.or_assoc]
        congr 2
        rw [← Exp.evalM_nearest, ← Exp.evalM_nearest, ← Exp.evalM_nearest, ← Exp.evalM_nearest,
          hm.eval (.var (.succ .zero)) (.var .zero) x y .nearest pool
            (.cons (y.lift.evalM .nearest pool (.cons (x.evalM .nearest pool ρ) ρ))
              (.cons (x.evalM .nearest pool ρ) ρ)) ρ rfl (Exp.lift_evalM .nearest pool y _ ρ)]
        rw [Exp.rename_failsP pool _ _ _ _ (under1_agree _ _ _)]
        exact body.rename_failsP pool _ _ _ (under1_agree _ _ _)

def nameRule : Rule := fun _ _ _ e =>
  match e with
  | .let_ nm c body => match c with
    | .lt x y => nameCmp .lt nm x y body
    | .lt64 x y => nameCmp .lt64 nm x y body
    | .ult x y => nameCmp .ult nm x y body
    | .eq x y => nameCmp .eq nm x y body
    | c => .let_ nm c body
  | e => e

theorem nameRule_good : Good nameRule := by
  intro cold Γ t e
  unfold nameRule
  split
  · split
    · exact nameCmp_same ⟨fun _ _ _ _ _ _ _ _ h h' => by simp only [Exp.evalM, h, h'], fun _ _ _ _ => rfl⟩ ..
    · exact nameCmp_same ⟨fun _ _ _ _ _ _ _ _ h h' => by simp only [Exp.evalM, h, h'], fun _ _ _ _ => rfl⟩ ..
    · exact nameCmp_same ⟨fun _ _ _ _ _ _ _ _ h h' => by simp only [Exp.evalM, h, h'], fun _ _ _ _ => rfl⟩ ..
    · exact nameCmp_same ⟨fun _ _ _ _ _ _ _ _ h h' => by simp only [Exp.evalM, h, h'], fun _ _ _ _ => rfl⟩ ..
    · exact .refl _
  · exact .refl _

end Mathri.Emit.Lower
