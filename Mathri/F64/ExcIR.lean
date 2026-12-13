/-
The exceptions of a strict table-maker's-dilemma axiom of a binary64 interval version as a chain of
comparisons: on `[ax, ux, …]`, the magnitude word `ax` of `x` against each listed word, and the
listed result word xor a sign word `sg` (the sign of `x` for an odd function, `0` for an even one).
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- The exceptions `l` (the magnitude word of `x`, the result word) as a chain of comparisons on
`[ax, ux, …]`, then `d`. -/
def excIR {Γ : List Ty} (sg : Exp (.u64 :: .u64 :: Γ) .u64) :
    List (ℕ × ℕ) → Exp (.u64 :: .u64 :: Γ) .f64 → Exp (.u64 :: .u64 :: Γ) .f64
  | [], d => d
  | p :: t, d =>
      .ite (.eq (v# 0) (.word (BitVec.ofNat 64 p.1)))
        (.ofBits64 (.xor (.word (BitVec.ofNat 64 p.2)) sg))
        (excIR sg t d)

/-- **The chain**: `P` holds of its result when it holds of every listed result whose word `ax`
matches, and of `d` when none does. -/
theorem excIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (P : Binary64 → Prop)
    (ax ux : BitVec 64) (ρ : Env Γ) (sg : Exp (.u64 :: .u64 :: Γ) .u64)
    (d : Exp (.u64 :: .u64 :: Γ) .f64) :
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < 2 ^ 64 → ax.toNat = p.1 →
        P (ExecFloat.Binary.ofNatBits
          (BitVec.ofNat 64 p.2 ^^^ sg.evalP pool (.cons ax (.cons ux ρ))).toNat)) →
      ((∀ p ∈ l, ax.toNat ≠ p.1) → P (d.evalP pool (.cons ax (.cons ux ρ)))) →
      ∀ (_ : ∀ p ∈ l, p.1 < 2 ^ 64), P ((excIR sg l d).evalP pool (.cons ax (.cons ux ρ)))
  | [], _, hd, _ => hd (fun _ h => absurd h List.not_mem_nil)
  | p :: t, hp, hd, hlt => by
      simp only [excIR, Exp.evalP, Env.get]
      by_cases he : ax = BitVec.ofNat 64 p.1
      · rw [ite_eq_left (decide_eq_true he)]
        have := hlt p List.mem_cons_self
        exact hp p List.mem_cons_self this (by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this])
      · rw [ite_eq_right (by simpa using he)]
        refine excIR_eval pool P ax ux ρ sg d t (fun q hq => hp q (List.mem_cons_of_mem _ hq))
          (fun hne => hd fun q hq => ?_) (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
        rcases List.mem_cons.1 hq with rfl | hq
        · intro h; apply he; apply BitVec.eq_of_toNat_eq
          rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt q List.mem_cons_self)]
        · exact hne q hq

end Mathri.F64
