/-
The hard cases of `mathri_asinhf_in` and `mathri_acoshf_in`, run in chunks: the kernel runs the
programs on 106 and 51 inputs, about 0.13 s each, which the modules `HardAsinh<k>` and
`HardAcosh<k>` share so that they are checked in parallel.
-/
module

public import Mathri.Asinh.F32.IN.Spec
public import Mathri.Atan.F32.IN.Inst
public import Mathri.Log2.F64.Data
public import Mathri.Asinh.F32.IN.TMD

@[expose] public section

namespace Mathri.Asinh

open FloatLib.Floats Mathri.Sin Mathri.Exp2 Mathri.Log2 Mathri.Log2.F64.Data
open Mathri.F32 (endsIs inHardOK signHard)
open Mathri.F32 (Ends32)
open Mathri.Atan.F32.IN.Inst (exIn)

/-- One case of `inHardOK` and `acosInHardOK`. -/
def hardAt (S : Binary32 → Ends32) (p : ℕ × ℕ × ℕ) : Bool :=
  endsIs (S (ExecFloat.Binary.ofNatBits p.1)) p.2.1 p.2.2 && p.2.1 % 2 ^ 31 != 0 &&
    p.2.2 % 2 ^ 31 != 0

theorem inHardOK_eq (odd : Bool) (S : Binary32 → Ends32) (hard : List (ℕ × ℕ × ℕ)) :
    inHardOK odd S hard = (signHard odd hard).all (hardAt S) := rfl

theorem acosInHardOK_eq (S : Binary32 → Ends32) (hard : List (ℕ × ℕ × ℕ)) :
    Mathri.Atan.acosInHardOK S hard = hard.all (hardAt S) := rfl

/-- The `k`-th chunk of `n` elements of `l`. -/
def chunk {α : Type} (n k : ℕ) (l : List α) : List α := (l.drop (k * n)).take n

/-- `l.all p` from its `m` chunks of `n`. -/
theorem all_of_chunks {α : Type} {p : α → Bool} (n : ℕ) :
    ∀ (m : ℕ) (l : List α), l.length ≤ m * n → (∀ k < m, (chunk n k l).all p = true) →
      l.all p = true
  | 0, l, hl, _ => by
    have e : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    rw [e]; rfl
  | m + 1, l, hl, h => by
    rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa [chunk] using h 0 (Nat.succ_pos m), all_of_chunks n m _ ?_ fun k hk => ?_⟩
    · rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
    · have e := h (k + 1) (Nat.succ_lt_succ hk)
      rwa [chunk, Nat.succ_mul, Nat.add_comm, ← List.drop_drop] at e

/-- The program of `asinhf_in`, with its exceptions. -/
abbrev asinhHardF : Binary32 → Ends32 := asinhInF W (exIn Mathri.TMD.asinhfInHard)

/-- The program of `acoshf_in`, with its exceptions. -/
abbrev acoshHardF : Binary32 → Ends32 := acoshInF W (exIn Mathri.TMD.acoshfInHard)

end Mathri.Asinh
