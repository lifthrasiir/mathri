/-
The trivial results of a binary64 function that is `c·x` for a tiny `x`, `c` irrational, correctly rounded
(`Mathri.IR.Exp.quickLin`), in round-to-nearest. A single rounded operation on `x` is not provably correct
there, so the block in front of the slow path is a rounding test:

    y = fma(h, u, u·lo)        z = fma(h, u, u·hi)        y if y and z have the same bits

For a tiny `x`, `h = ch`, `u = x`, and `ch + lo` and `ch + hi` are on the two sides of `c`, `2^-65` or more
away, so that `v`, within `2^-65·(15/16)·|x|` of `c·x`, is between the two arguments of the `fma`s, and
rounding is monotone (`linY_tiny`). For a large `x`, selects give `h` and `u` the operands of the constant
result. The other inputs get `u = 0`, which raises no flag, and go to the slow path.
-/
module

public import Mathri.F64.Quick
public import Mathri.IR.Rename
public import Mathri.F64.Err
import Mathri.IR.RenameMode
import Mathri.F64.ModeZiv
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of a block: `c ≈ ch`, `lo` and `hi` around `c - ch`; the operands of the results from `B` up,
for a positive `x` (`hP`, `uP`) and a negative one (`hN`, `uN`); the tiny range `[L, S)` of `|x|`. With `B` the word of `∞`
there is no large `x`, and the block is a branch on the tiny range (`linTinyIR`). -/
structure LinQ where
  ch : ℕ
  lo : ℕ
  hi : ℕ
  hP : ℕ
  uP : ℕ
  hN : ℕ
  uN : ℕ
  L : ℕ
  S : ℕ
  B : ℕ

/-! ## The program -/

/-- `|x|`'s word is in `[L, S)`. -/
def linTinyE {Γ : List Ty} (p : LinQ) (x : Var Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.and (.bits64 (.var x)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 p.L)))
    (.word (.ofNat 64 (p.S - p.L)))

/-- `|x|`'s word is in `[B, ∞)`. -/
def linFarE {Γ : List Ty} (p : LinQ) (x : Var Γ .f64) : Exp Γ .bool :=
  .ult (.isub (.and (.bits64 (.var x)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 p.B)))
    (.word (.ofNat 64 (0x7ff0000000000000 - p.B)))

/-- The sign bit of `x` is clear. -/
def linPosE {Γ : List Ty} (x : Var Γ .f64) : Exp Γ .bool :=
  .ult (.bits64 (.var x)) (.word 0x8000000000000000#64)

/-- `x` for a tiny `x`, the far operand for a large one, else `0`. Each choice is a variable of its own, so that
the SPMD printer makes it a select and no branch on the lanes. -/
def linUE {Γ : List Ty} (p : LinQ) (x : Var Γ .f64) : Exp Γ .f64 :=
  .let_ "uf" (.ite (linPosE x) (.f64 p.uP) (.f64 p.uN)) <|
  .let_ "ul" (.ite (linFarE p x.succ) (v# 0) (.f64 0)) <|
  .ite (linTinyE p x.succ.succ) (.var x.succ.succ) (v# 0)

/-- The far factor for a large `x`, else `ch`. -/
def linHE {Γ : List Ty} (p : LinQ) (x : Var Γ .f64) : Exp Γ .f64 :=
  .let_ "hf" (.ite (linPosE x) (.f64 p.hP) (.f64 p.hN)) <|
  .ite (linFarE p x.succ) (v# 0) (.f64 p.ch)

/-- The block in front of `b`, on the variable `x`. -/
def linIR {Γ : List Ty} (p : LinQ) (x : Var Γ .f64) (b : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "Trivial results by one rounding test: c*x for a tiny x, and the constants for a") <|
  .note (.rem "large one, on operands that selects choose.") <|
  -- u: [u, …]
  .let_ "u" (linUE p x)
  -- h: [h, u, …]
  (.let_ "h" (linHE p x.succ)
  -- y: [y, h, u, …]
  (.let_ "y" (.fma64 (v# 0) (v# 1) (.mul64 (v# 1) (.f64 p.lo)))
  -- z: [z, y, h, u, …]
  (.let_ "z" (.fma64 (v# 1) (v# 2) (.mul64 (v# 2) (.f64 p.hi)))
  (.ite (.eq (.or (.xor (.bits64 (v# 1)) (.bits64 (v# 0)))
        (.and (.ite (linTinyE p x.succ.succ.succ.succ) (.word 0#64) (.word 1#64))
          (.ite (linFarE p x.succ.succ.succ.succ) (.word 0#64) (.word 1#64))))
      (.word 0#64))
    (v# 1)
    (b.rename fun v => .succ (.succ (.succ (.succ v))))))))

/-- The block without large inputs: `c·x` on a branch, which is predictable where nearly all of the inputs
that `b` is for are tiny. -/
def linTinyIR {Γ : List Ty} (p : LinQ) (x : Var Γ .f64) (b : Exp Γ .f64) : Exp Γ .f64 :=
  .note (.rem "A tiny x: c*x lies between y and z, h*x plus two bounds of (c - h)*x, and is right if these") <|
  .note (.rem "round alike.") <|
  .ite (.expect (linTinyE p x) true)
    -- y: [y, …], z: [z, y, …]
    (.let_ "y" (.fma64 (.f64 p.ch) (.var x) (.mul64 (.var x) (.f64 p.lo)))
    (.let_ "z" (.fma64 (.f64 p.ch) (.var x.succ) (.mul64 (.var x.succ) (.f64 p.hi)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1) (b.rename fun v => .succ (.succ v)))))
    b

end Mathri.F64

namespace Mathri.IR

open FloatLib.Floats Mathri.F64

/-- The block in front of `b`, if `b` is a binary64. -/
def Exp.linArm (p : LinQ) {Γ : List Ty} (x : Var Γ .f64) : {t : Ty} → Exp Γ t → Exp Γ t
  | .f64, b => if p.B = 0x7ff0000000000000 then linTinyIR p x b else linIR p x b
  | _, b => b

/-- `e` with the block in front of its slow path, which is the second arm of the first choice of `e`; `x` is
the parameter. -/
def Exp.quickLin (p : LinQ) : {Γ : List Ty} → {t : Ty} → Var Γ .f64 → Exp Γ t → Exp Γ t
  | _, _, x, .let_ nm e b => .let_ nm e (Exp.quickLin p x.succ b)
  | _, _, x, .note n e => .note n (Exp.quickLin p x e)
  | _, _, x, .ite c a b => .ite c a (b.linArm p x)
  | _, _, _, e => e

def Fn1D.quickLin (f : Fn1D) (p : LinQ) (name : String := f.name) : Fn1D := ⟨name, f.body.quickLin p .zero⟩

end Mathri.IR

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The values -/

/-- `|x|`'s word is in `[L, S)`. -/
abbrev LinTiny (p : LinQ) (x : Binary64) : Prop :=
  p.L ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < p.S

/-- `|x|`'s word is in `[B, ∞)`. -/
abbrev LinFar (p : LinQ) (x : Binary64) : Prop :=
  p.B ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000

def linU (p : LinQ) (x : Binary64) : Binary64 :=
  if LinTiny p x then x else
    if LinFar p x then (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then d64 p.uP else d64 p.uN) else d64 0

def linH (p : LinQ) (x : Binary64) : Binary64 :=
  if LinFar p x then (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then d64 p.hP else d64 p.hN) else d64 p.ch

def linY (p : LinQ) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (linH p x) (linU p x) (linU p x * d64 p.lo)

def linZ (p : LinQ) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (linH p x) (linU p x) (linU p x * d64 p.hi)

/-- The block gives the result: the rounding test passes on a tiny or a large `x`. -/
def LinTakes (p : LinQ) (x : Binary64) : Prop := (LinTiny p x ∨ LinFar p x) ∧ linY p x = linZ p x

instance (p : LinQ) (x : Binary64) : Decidable (LinTakes p x) := by unfold LinTakes; infer_instance

/-- The words are in order. -/
structure LinQ.Ok (p : LinQ) : Prop where
  L : p.L < p.S
  S : p.S ≤ p.B
  B : p.B ≤ 0x7ff0000000000000

private theorem word_inj (a b : Binary64) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) ↔
      a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  rw [word64_toNat, word64_toNat] at this
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, this]

section eval

variable {p : LinQ} (hp : p.Ok) (pool : ℕ → Binary32) {Γ : List Ty} (ρ : Env Γ) (x : Var Γ .f64)
include hp

theorem linTinyE_eval : (linTinyE p x).evalP pool ρ = decide (LinTiny p (ρ.get x)) := by
  have hL := hp.L
  have hS := hp.S
  have hB := hp.B
  have ha := word64_abs_toNat (ρ.get x)
  refine decide_eq_decide.2 ?_
  change BitVec.toNat ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get x)) &&& 0x7fffffffffffffff#64) -
    BitVec.ofNat 64 p.L) < (BitVec.ofNat 64 (p.S - p.L)).toNat ↔ _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha, Nat.mod_eq_of_lt (by omega : p.L < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : p.S - p.L < 2 ^ 64)]
  unfold LinTiny
  omega

theorem linFarE_eval : (linFarE p x).evalP pool ρ = decide (LinFar p (ρ.get x)) := by
  have hB := hp.B
  have ha := word64_abs_toNat (ρ.get x)
  refine decide_eq_decide.2 ?_
  change BitVec.toNat ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get x)) &&& 0x7fffffffffffffff#64) -
    BitVec.ofNat 64 p.B) < (BitVec.ofNat 64 (0x7ff0000000000000 - p.B)).toNat ↔ _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha, Nat.mod_eq_of_lt (by omega : p.B < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x7ff0000000000000 - p.B < 2 ^ 64)]
  unfold LinFar
  omega

omit hp in
theorem linPosE_eval :
    (linPosE x).evalP pool ρ = decide (ExecFloat.Binary.toNatBits (ρ.get x) < 2 ^ 63) := by
  refine decide_eq_decide.2 ?_
  change BitVec.toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ρ.get x))) < 2 ^ 63 ↔ _
  rw [word64_toNat]

omit hp in
theorem not_linFar (h : p.B = 0x7ff0000000000000) (X : Binary64) : ¬ LinFar p X := by
  unfold LinFar; omega

theorem linUE_eval : (linUE p x).evalP pool ρ = linU p (ρ.get x) := by
  simp only [linUE, linU, Exp.evalP, Env.get, linTinyE_eval hp, linFarE_eval hp, linPosE_eval, decide_eq_true_eq]

theorem linHE_eval : (linHE p x).evalP pool ρ = linH p (ρ.get x) := by
  simp only [linHE, linH, Exp.evalP, Env.get, linFarE_eval hp, linPosE_eval, decide_eq_true_eq]

omit hp in
private theorem test_iff (a b : Binary64) (s t : Prop) [Decidable s] [Decidable t] :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) |||
        ((if s then 0#64 else 1#64) &&& (if t then 0#64 else 1#64)) = 0#64 ↔
      (s ∨ t) ∧ a = b := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, word_inj]
  have h1 : (1#64 &&& 1#64) ≠ 0#64 := by decide
  have h2 : (0#64 &&& 1#64) = 0#64 := by decide
  have h3 : (1#64 &&& 0#64) = 0#64 := by decide
  have h4 : (0#64 &&& 0#64) = 0#64 := by decide
  by_cases hs : s <;> by_cases ht : t <;> simp [hs, ht, h2, h3, h4]

theorem linIR_eval (b : Exp Γ .f64) :
    (linIR p x b).evalP pool ρ = if LinTakes p (ρ.get x) then linY p (ρ.get x) else b.evalP pool ρ := by
  have hr : ∀ (u h y z : Binary64),
      (b.rename (Δ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) fun v => .succ (.succ (.succ (.succ v)))).evalP pool
        (.cons z (.cons y (.cons h (.cons u ρ)))) = b.evalP pool ρ :=
    fun _ _ _ _ => b.rename_evalP pool _ ρ _ fun _ => rfl
  simp only [linIR, Exp.evalP, Env.get, linUE_eval hp, linHE_eval hp, linTinyE_eval hp, linFarE_eval hp, hr,
    decide_eq_true_eq]
  exact if_congr (test_iff (linY p (ρ.get x)) (linZ p (ρ.get x)) (LinTiny p (ρ.get x)) (LinFar p (ρ.get x)))
    rfl rfl

theorem linTinyIR_eval (h : p.B = 0x7ff0000000000000) (b : Exp Γ .f64) :
    (linTinyIR p x b).evalP pool ρ = if LinTakes p (ρ.get x) then linY p (ρ.get x) else b.evalP pool ρ := by
  have hf := not_linFar h (ρ.get x)
  have hr : ∀ y z : Binary64, (b.rename (Δ := .f64 :: .f64 :: Γ) fun v => .succ (.succ v)).evalP pool
      (.cons z (.cons y ρ)) = b.evalP pool ρ := fun _ _ => b.rename_evalP pool _ ρ _ fun _ => rfl
  simp only [linTinyIR, Exp.evalP, Env.get, linTinyE_eval hp, hr, decide_eq_true_eq, word_inj]
  by_cases ht : LinTiny p (ρ.get x)
  · have eu : linU p (ρ.get x) = ρ.get x := ite_eq_left ht
    have eh : linH p (ρ.get x) = d64 p.ch := ite_eq_right hf
    have ey : linY p (ρ.get x) = ExecFloat.Binary.fma (d64 p.ch) (ρ.get x) (ρ.get x * d64 p.lo) := by
      rw [linY, eu, eh]
    have ez : linZ p (ρ.get x) = ExecFloat.Binary.fma (d64 p.ch) (ρ.get x) (ρ.get x * d64 p.hi) := by
      rw [linZ, eu, eh]
    rw [ite_eq_left ht, ey]
    refine if_congr ⟨fun e => ⟨.inl ht, by rw [ey, ez]; exact e⟩, fun e => ?_⟩ rfl rfl
    have := e.2
    rwa [ey, ez] at this
  · rw [ite_eq_right ht, ite_eq_right fun c : LinTakes p (ρ.get x) => c.1.elim ht hf]

theorem linArm_eval (b : Exp Γ .f64) :
    (b.linArm p x).evalP pool ρ = if LinTakes p (ρ.get x) then linY p (ρ.get x) else b.evalP pool ρ := by
  unfold Exp.linArm
  split
  · exact linTinyIR_eval hp pool ρ x ‹_› b
  · exact linIR_eval hp pool ρ x b

end eval

/-- **The program with the block** returns what it did, or `linY` where the block takes `x`. -/
theorem quickLin_evalP {p : LinQ} (hp : p.Ok) (pool : ℕ → Binary32) (X : Binary64) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : ∀ (x : Var Γ .f64) (ρ : Env Γ), ρ.get x = X →
      (e.quickLin p x).evalP pool ρ = e.evalP pool ρ ∨
        LinTakes p X ∧ HEq ((e.quickLin p x).evalP pool ρ) (linY p X) := by
  induction e with
  | let_ nm e b _ ihb =>
    intro x ρ h
    simp only [Exp.quickLin, Exp.evalP]
    exact ihb x.succ _ h
  | note n e ih =>
    intro x ρ h
    simp only [Exp.quickLin, Exp.evalP]
    exact ih x ρ h
  | @ite Γ t c a b _ _ _ =>
    intro x ρ h
    cases t
    case f64 =>
      simp only [Exp.quickLin, Exp.evalP, linArm_eval hp]
      rw [h]
      split
      · exact .inl rfl
      · split
        · exact .inr ⟨‹_›, HEq.rfl⟩
        · exact .inl rfl
    all_goals exact .inl rfl
  | _ => intro x ρ _; exact .inl rfl

theorem quickLin_run (f : Fn1D) {p : LinQ} (hp : p.Ok) (name : String) (x : Binary64) :
    (f.quickLin p name).run x = f.run x ∨ LinTakes p x ∧ (f.quickLin p name).run x = linY p x :=
  (quickLin_evalP hp _ x f.body .zero _ rfl).imp_right fun h => ⟨h.1, eq_of_heq h.2⟩

/-- The block fails on no run that the program does not fail on. -/
theorem quickLin_failsP (p : LinQ) (pool : ℕ → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ (x : Var Γ .f64) (ρ : Env Γ), e.failsP pool ρ = false → (e.quickLin p x).failsP pool ρ = false := by
  induction e with
  | let_ nm e b _ ihb =>
    intro x ρ h
    simp only [Exp.quickLin, Exp.failsP, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, ihb x.succ _ h.2⟩
  | note n e ih =>
    intro x ρ h
    exact ih x ρ h
  | @ite Γ t c a b _ _ _ =>
    intro x ρ h
    cases t
    case f64 =>
      simp only [Exp.quickLin, Exp.linArm, Exp.failsP, Bool.or_eq_false_iff] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split
      · rename_i hc
        rwa [ite_eq_left hc] at h2
      · rename_i hc
        rw [ite_eq_right hc] at h2
        have hr : ∀ (u h y z : Binary64),
            (b.rename (Δ := .f64 :: .f64 :: .f64 :: .f64 :: Γ) fun v => .succ (.succ (.succ (.succ v)))).failsP
              pool (.cons z (.cons y (.cons h (.cons u ρ)))) = false :=
          fun _ _ _ _ => (Exp.rename_failsP pool b (Δ := .f64 :: .f64 :: .f64 :: .f64 :: Γ)
            (fun v => .succ (.succ (.succ (.succ v)))) ρ _ fun _ => rfl).trans h2
        have hr2 : ∀ y z : Binary64, (b.rename (Δ := .f64 :: .f64 :: Γ) fun v => .succ (.succ v)).failsP pool
            (.cons z (.cons y ρ)) = false :=
          fun _ _ => (Exp.rename_failsP pool b (Δ := .f64 :: .f64 :: Γ) (fun v => .succ (.succ v)) ρ _
            fun _ => rfl).trans h2
        split
        · simp only [linTinyIR, linTinyE, Exp.failsP, hr2, h2, Bool.or_false, ite_self]
        · simp only [linIR, linUE, linHE, linTinyE, linFarE, linPosE, Exp.failsP, hr, Bool.or_false, ite_self]
    all_goals exact h
  | _ => intro x ρ h; exact h

/-! ## What the value is -/

/-- **The rounding test**: `a ≤ v ≤ b` (or the reverse) whose roundings are the same binary64 round like
`v`. -/
theorem fma_squeeze {h u c d : Binary64} {v : ℝ} (hy : Fin64 (ExecFloat.Binary.fma h u c))
    (hz : Fin64 (ExecFloat.Binary.fma h u d)) (he : ExecFloat.Binary.fma h u c = ExecFloat.Binary.fma h u d)
    (hv : val h * val u + val c ≤ v ∧ v ≤ val h * val u + val d ∨
      val h * val u + val d ≤ v ∧ v ≤ val h * val u + val c) :
    val (ExecFloat.Binary.fma h u c) = Model.roundAt fmt v := by
  have e1 := fma_val hy
  have e2 := fma_val hz
  rw [← he] at e2
  have e := e1.symm.trans e2
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [e1]; exact (roundAtM_squeeze .nearest h1 h2 e).symm
  · rw [e2]; exact (roundAtM_squeeze .nearest h1 h2 e.symm).symm

/-- **The block on a tiny `x`**: the correct rounding of any `v` within `(15/16)·2^-65·|x|` of `c·x`. -/
theorem linY_tiny {p : LinQ} (hp : p.Ok) {H L U c v : ℝ} {x : Binary64}
    (hch : Fin64 (d64 p.ch) ∧ val (d64 p.ch) = H) (hlo : Fin64 (d64 p.lo) ∧ val (d64 p.lo) = L)
    (hhi : Fin64 (d64 p.hi) ∧ val (d64 p.hi) = U) (aH : |H| ≤ 4) (aL : |L| ≤ 1 / 2 ^ 50)
    (aU : |U| ≤ 1 / 2 ^ 50) (hL : H + L + 1 / 2 ^ 65 ≤ c) (hU : c + 1 / 2 ^ 65 ≤ H + U)
    (hx : Fin64 x) (ht : LinTiny p x) (h0 : 1 / 2 ^ 950 ≤ |val x|) (h1 : |val x| ≤ 1)
    (hv : |v - c * val x| ≤ |val x| * (15 / 16 / 2 ^ 65)) (he : linY p x = linZ p x) :
    Fin64 (linY p x) ∧ val (linY p x) = Model.roundAt fmt v := by
  have hf : ¬ LinFar p x := fun h => by
    have := hp.S
    exact absurd (h.1.trans_lt ht.2) (not_lt.2 this)
  have eu : linU p x = x := by rw [linU, ite_eq_left ht]
  have eh : linH p x = d64 p.ch := by rw [linH, ite_eq_right hf]
  unfold linY linZ at he
  unfold linY
  rw [eu, eh] at he ⊢
  set X := val x with hX
  have aX := abs_nonneg X
  have hη : η ≤ |X| * (1 / 2 ^ 103) := by
    have : η ≤ 1 / 2 ^ 950 * (1 / 2 ^ 103) := by
      rw [show (1 : ℝ) / 2 ^ 950 * (1 / 2 ^ 103) = 2 ^ (-1053 : ℤ) by
        rw [zpow_neg, show (1053 : ℤ) = ((950 + 103 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add, one_div,
          one_div, mul_inv]]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (mul_le_mul_of_nonneg_right h0 (by norm_num))
  have key : ∀ (w : ℕ) (W : ℝ), Fin64 (d64 w) ∧ val (d64 w) = W → |W| ≤ 1 / 2 ^ 50 →
      Fin64 (ExecFloat.Binary.fma (d64 p.ch) x (x * d64 w)) ∧
        |val (d64 p.ch) * val x + val (x * d64 w) - X * (H + W)| ≤ |X| * (1 / 2 ^ 102) := by
    intro w W hw aW
    obtain ⟨fm, em, -⟩ := rn_mul hx hw.1 (le_refl |X|)
      (show |val (d64 w)| ≤ 1 / 2 ^ 50 by rw [hw.2]; exact aW) (by
        have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 50)
        norm_num at this ⊢; linarith only [this])
    rw [hw.2, ← hX] at em
    have aXW : |X * W| ≤ |X| * (1 / 2 ^ 50) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left aW aX
    have hr : u * |X * W| ≤ |X| * (1 / 2 ^ 103) := by
      rw [u_eq]; norm_num at aXW ⊢; linarith only [aXW, aX]
    have hd : |val (x * d64 w) - X * W| ≤ |X| * (1 / 2 ^ 102) := by
      refine em.trans (le_trans (add_le_add hr hη) (le_of_eq ?_)); ring
    have aw : |val (x * d64 w)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val (x * d64 w)) (X * W)
      norm_num at this hd aXW h1 ⊢; linarith only [this, hd, aXW, h1]
    constructor
    · refine fma_fin hch.1 hx fm (le_trans ?_ two64_le)
      rw [hch.2, ← hX]
      have := mul_le_mul aH h1 aX (by norm_num : (0 : ℝ) ≤ 4)
      rw [← abs_mul] at this
      refine (abs_add_le _ _).trans ?_
      norm_num at this aw ⊢; linarith only [this, aw]
    · rw [hch.2, ← hX]
      have e : H * X + val (x * d64 w) - X * (H + W) = val (x * d64 w) - X * W := by ring
      rw [e]; exact hd
  obtain ⟨fy, ey⟩ := key p.lo L hlo aL
  obtain ⟨fz, ez⟩ := key p.hi U hhi aU
  refine ⟨fy, fma_squeeze fy fz he ?_⟩
  have by1 := abs_le.1 ey
  have bz1 := abs_le.1 ez
  have bv := abs_le.1 hv
  rcases le_total 0 X with s | s
  · rw [abs_of_nonneg s] at by1 bz1 bv
    have t1 := mul_le_mul_of_nonneg_left hL s
    have t2 := mul_le_mul_of_nonneg_left hU s
    refine .inl ⟨?_, ?_⟩
    · norm_num at by1 bv t1 ⊢; linarith only [by1.2, bv.1, t1, s]
    · norm_num at bz1 bv t2 ⊢; linarith only [bz1.1, bv.2, t2, s]
  · rw [abs_of_nonpos s] at by1 bz1 bv
    have t1 := mul_le_mul_of_nonpos_left hL s
    have t2 := mul_le_mul_of_nonpos_left hU s
    refine .inr ⟨?_, ?_⟩
    · norm_num at bz1 bv t2 ⊢; linarith only [bz1.2, bv.1, t2, s]
    · norm_num at by1 bv t1 ⊢; linarith only [by1.1, bv.2, t1, s]

/-- **The block on a large `x`**: the far operands, by the sign. -/
theorem linY_far {p : LinQ} (hp : p.Ok) {x : Binary64} (hf : LinFar p x) :
    linY p x = if ExecFloat.Binary.toNatBits x < 2 ^ 63
      then ExecFloat.Binary.fma (d64 p.hP) (d64 p.uP) (d64 p.uP * d64 p.lo)
      else ExecFloat.Binary.fma (d64 p.hN) (d64 p.uN) (d64 p.uN * d64 p.lo) := by
  have ht : ¬ LinTiny p x := fun h => by
    have := hp.S
    exact absurd (hf.1.trans_lt h.2) (not_lt.2 this)
  unfold linY linU linH
  simp only [ite_eq_right ht, ite_eq_left hf]
  split <;> rfl

/-- What taking `x` says of it: finite, in the tiny range or large. -/
theorem linTakes_spec {p : LinQ} (hp : p.Ok) {x : Binary64} (hL : 2 ^ 52 ≤ p.L) (h : LinTakes p x) :
    Fin64 x ∧ (LinTiny p x ∧ wordAbs p.L ≤ |val x| ∧ |val x| < wordAbs p.S ∨
      LinFar p x ∧ wordAbs p.B ≤ |val x|) := by
  have hLS := hp.L
  have hSB := hp.S
  have hB := hp.B
  have hx : Fin64 x := by
    refine (fin_iff_word64 x).2 ?_
    have : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      rcases h.1 with ⟨-, h⟩ | ⟨-, h⟩
      · omega
      · exact h
    omega
  refine ⟨hx, h.1.imp (fun t => ⟨t, ?_, (word_cmp hx (c := p.S) (by omega)).1 t.2⟩) fun f => ⟨f, ?_⟩⟩
  · exact word_ge hx hL (not_lt.2 t.1)
  · exact word_ge hx (by omega) (not_lt.2 f.1)

end Mathri.F64
