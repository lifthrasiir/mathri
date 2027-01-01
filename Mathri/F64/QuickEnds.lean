/-
The trivial results of a binary64 function that is `c·x` for a tiny `x`, as `Mathri.IR.Exp.quickLin` gives them, without a select on `x` in
front of the products (`quickEnds`): one branch, predictable for an input of any magnitude, takes the tiny and the large `x`, and the only
select is that of the result. The slow path is out of line.
-/
module

public import Mathri.F64.QuickLin
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `2^1020`, above which `c·x` could overflow. -/
def wEndT : ℕ := 0x7fb0000000000000

/-- The words of `+∞` and `-1`. -/
def wInf64 : ℕ := 0x7ff0000000000000
def wMOne64 : ℕ := 0xbff0000000000000

/-- A tiny or a large `x`: from `L` to `2^1020` but not from `S` to `B`. Both tests are predictable, where a test for
tiny and one for large, which a compiler may make two branches, are not. -/
def endsC (p : LinQ) : Exp [.f64] .bool :=
  .eq (.or
      (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 p.L)))
        (.word (.ofNat 64 (wEndT - p.L)))) (.word 0#64) (.word 1#64))
      (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 p.S)))
        (.word (.ofNat 64 (p.B - p.S)))) (.word 1#64) (.word 0#64)))
    (.word 0#64)

/-- The block in front of `b`; `fP` and `fN` are the results for a large positive and a large negative `x`. -/
def endsB (p : LinQ) (fP fN : ℕ) (name : String) (b : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "A tiny or a large x. c*x lies between y and z, h*x plus two bounds of (c - h)*x, and is") <|
  .note (.rem "right if these round alike; a large x gives a constant.") <|
  .ite (.expect (endsC p) true)
    (.flag .overflow (.ite (.ult (.isub (.bits64 (v# 0)) (.word (.ofNat 64 p.B))) (.word (.ofNat 64 (wEndT - p.B))))
      (.f64 0x7fe0000000000000) (.f64 0)) <|
    .let_ "far" (.ite (.ult (.bits64 (v# 0)) (.word 0x8000000000000000#64))
      (.ofBits64 (.word (.ofNat 64 fP))) (.ofBits64 (.word (.ofNat 64 fN)))) <|
    .let_ "y" (.fma64 (.f64 p.ch) (v# 1) (.mul64 (v# 1) (.f64 p.lo))) <|
    .let_ "z" (.fma64 (.f64 p.ch) (v# 2) (.mul64 (v# 2) (.f64 p.hi))) <|
    -- [z, y, far, x]
    .ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 p.S))) (v# 1) (v# 2))
      (.call (ps := [.f64]) name .cold b (.tcons (v# 3) .tnil)))
    (.call (ps := [.f64]) name .cold b (.tcons (v# 0) .tnil))

/-- `e` with the block in front of its slow path, the second arm of its choice. -/
def quickEnds (p : LinQ) (fP fN : ℕ) (name : String) : Exp [.f64] .f64 → Exp [.f64] .f64
  | .note n e => .note n (quickEnds p fP fN name e)
  | .ite c a b => .ite c a (endsB p fP fN name b)
  | e => e

/-! ## The values -/

/-- The words of `p` in order, below `2^1020`, and the results `fP`, `fN` as `linY` and `linZ` give them. -/
structure EndsOk (p : LinQ) (fP fN : ℕ) : Prop where
  L : p.L < p.S
  S : p.S ≤ p.B
  B : p.B ≤ wEndT
  P : fP < 2 ^ 64
  N : fN < 2 ^ 64
  Py : d64 fP = ExecFloat.Binary.fma (d64 p.hP) (d64 p.uP) (d64 p.uP * d64 p.lo)
  Pz : d64 fP = ExecFloat.Binary.fma (d64 p.hP) (d64 p.uP) (d64 p.uP * d64 p.hi)
  Ny : d64 fN = ExecFloat.Binary.fma (d64 p.hN) (d64 p.uN) (d64 p.uN * d64 p.lo)
  Nz : d64 fN = ExecFloat.Binary.fma (d64 p.hN) (d64 p.uN) (d64 p.uN * d64 p.hi)

theorem EndsOk.ok {p : LinQ} {fP fN : ℕ} (h : EndsOk p fP fN) : p.Ok :=
  ⟨h.L, h.S, h.B.trans (by decide)⟩

private theorem rng {w : BitVec 64} {a b : ℕ} (hw : w.toNat < 2 ^ 63) (h : a ≤ b) (hb : b ≤ wEndT) :
    (w - BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 (b - a)).toNat ↔ a ≤ w.toNat ∧ w.toNat < b := by
  have : wEndT = 0x7fb0000000000000 := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64)]
  omega

private theorem bit_test (s t : Prop) [Decidable s] [Decidable t] :
    (if s then 0#64 else 1#64) ||| (if t then 1#64 else 0#64) = 0#64 ↔ s ∧ ¬ t := by
  by_cases hs : s <;> by_cases ht : t <;> simp [hs, ht]

section
variable {p : LinQ} {fP fN : ℕ} (ok : EndsOk p fP fN) (pool : ℕ → Binary32) (x : Binary64)
include ok

theorem endsC_eval : (endsC p).evalP pool (.cons x .nil) = true →
    LinTiny p x ∨ LinFar p x := by
  intro h
  have hL := ok.L
  have hS := ok.S
  have hB := ok.B
  have hT : wEndT = 0x7fb0000000000000 := rfl
  have ha := word64_abs_toNat x
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < 2 ^ 63 := by
    rw [ha]; exact Nat.mod_lt _ (by norm_num)
  simp only [endsC, Exp.evalP, Env.get, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := (bit_test _ _).1 h
  rw [rng hw (by omega) (by omega)] at h1 h2
  rw [ha] at h1 h2
  unfold LinTiny LinFar
  omega

theorem endsB_eval (name : String) (b : Exp [.f64] .f64) :
    (endsB p fP fN name b).evalP pool (.cons x .nil) = b.evalP pool (.cons x .nil) ∨
      LinTakes p x ∧ (endsB p fP fN name b).evalP pool (.cons x .nil) = linY p x := by
  have hS := ok.S
  have inj : ∀ a b : Binary64, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b) → a = b := fun a b h => by
    have := congrArg BitVec.toNat h
    rw [word64_toNat, word64_toNat] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits a, ← ExecFloat.Binary.ofNatBits_toNatBits b, this]
  have c1 := endsC_eval ok pool x
  have pS : (BitVec.ofNat 64 p.S).toNat = p.S := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ok.ok.S; have := ok.ok.B; omega)]
  have pP : (BitVec.ofNat 64 fP).toNat = fP := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ok.P]
  have pN : (BitVec.ofNat 64 fN).toNat = fN := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ok.N]
  simp only [endsB, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, pS, pP, pN, word64_abs_toNat,
    word64_toNat]
  by_cases c : (endsC p).evalP pool (.cons x .nil) = true
  swap
  · rw [ite_eq_right c]; exact .inl rfl
  rw [ite_eq_left c]
  split_ifs with e s n
  · -- tiny
    right
    have t : LinTiny p x := (c1 c).resolve_right fun f => by unfold LinFar at f; omega
    have f : ¬ LinFar p x := fun f => by unfold LinFar at f; omega
    have ey : linY p x = ExecFloat.Binary.fma (d64 p.ch) x (x * d64 p.lo) := by
      unfold linY linU linH; rw [ite_eq_left t, ite_eq_right f]
    have ez : linZ p x = ExecFloat.Binary.fma (d64 p.ch) x (x * d64 p.hi) := by
      unfold linZ linU linH; rw [ite_eq_left t, ite_eq_right f]
    exact ⟨⟨.inl t, by rw [ey, ez]; exact inj _ _ e⟩, ey.symm⟩
  all_goals try exact .inl rfl
  all_goals
    right
    have f : LinFar p x := (c1 c).resolve_left fun t => s t.2
    have t : ¬ LinTiny p x := fun t => s t.2
    rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at n
  · have ey : linY p x = d64 fP := by unfold linY linU linH; simp only [ite_eq_right t, ite_eq_left f, ite_eq_left n, ok.Py]
    have ez : linZ p x = d64 fP := by unfold linZ linU linH; simp only [ite_eq_right t, ite_eq_left f, ite_eq_left n, ok.Pz]
    refine ⟨⟨.inr f, by rw [ey, ez]⟩, ?_⟩
    rw [ey]
  · have ey : linY p x = d64 fN := by unfold linY linU linH; simp only [ite_eq_right t, ite_eq_left f, ite_eq_right n, ok.Ny]
    have ez : linZ p x = d64 fN := by unfold linZ linU linH; simp only [ite_eq_right t, ite_eq_left f, ite_eq_right n, ok.Nz]
    refine ⟨⟨.inr f, by rw [ey, ez]⟩, ?_⟩
    rw [ey]

theorem quickEnds_eval (name : String) : ∀ e : Exp [.f64] .f64,
    (quickEnds p fP fN name e).evalP pool (.cons x .nil) = e.evalP pool (.cons x .nil) ∨
      LinTakes p x ∧ (quickEnds p fP fN name e).evalP pool (.cons x .nil) = linY p x := by
  intro e
  fun_induction quickEnds p fP fN name e with
  | case1 n e ih => simp only [Exp.evalP]; exact ih
  | case2 c a b =>
    simp only [Exp.evalP]
    by_cases h : c.evalP pool (.cons x .nil) = true
    · rw [ite_eq_left h, ite_eq_left h]; exact .inl rfl
    · rw [ite_eq_right h, ite_eq_right h]; exact endsB_eval ok pool x name b
  | case3 => exact .inl rfl

end

/-- `f` with the block in front of its slow path, which is the function `name`. -/
def quickEndsFn (p : LinQ) (fP fN : ℕ) (name : String) (f : Fn1D) : Fn1D := ⟨f.name, quickEnds p fP fN name f.body⟩

/-- **The program with the block** returns what it did, or `linY` where the block takes `x`. -/
theorem quickEnds_run {p : LinQ} {fP fN : ℕ} (ok : EndsOk p fP fN) (name : String) (f : Fn1D) (x : Binary64) :
    (quickEndsFn p fP fN name f).run x = f.run x ∨
      LinTakes p x ∧ (quickEndsFn p fP fN name f).run x = linY p x :=
  quickEnds_eval ok _ x name f.body

end Mathri.F64
