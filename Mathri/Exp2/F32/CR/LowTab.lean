/-
The low words of the table of `2^(j/128)` (docs/expm1f.md): `T_j·(1 + TL_j)` is `2^(j/128)` within
`2^-100`, relatively (`tlOK`, `tl_spec`).
-/
module

public import Mathri.Exp2.F32.CR.TabM
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `TL_j`, read by the word of `s` as `T_j` is. -/
noncomputable def tlF (TL : List (BitVec 64)) (s : Binary32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (TL.getD ((bits32 s).toNat % TL.length) 0).toNat

def tlIR {Γ : List Ty} (TL : List (BitVec 64)) (s : Exp Γ .f32) : Exp Γ .f64 :=
  .ofBits64 (.table "" TL (.bits s))

theorem tlIR_evalM {Γ : List Ty} (m : Mode) (pool : ℕ → Binary32) (TL : List (BitVec 64))
    (s : Exp Γ .f32) (ρ : Env Γ) :
    (tlIR TL s).evalM m pool ρ = tlF TL (s.evalM m pool ρ) := (rfl)

/-- The check of the low words: `T_j·(1 + TL_j)` within `2^-100·T_j` of `2^(j/2^b)`, `TL_j` small. -/
def tlOK (T TL : List (BitVec 64)) (b : ℕ) : Bool :=
  TL.length == 2 ^ b && (List.range (2 ^ b)).all fun j =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (tabW T b j).toNat : Binary64),
      ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64) with
    | some v, some l => decide (|l| ≤ 505 / 1000 / 2 ^ 52) &&
        decide (0 ≤ v * (1 + l + 1 / 2 ^ 100)) &&
        decide ((v * (1 + l - 1 / 2 ^ 100)) ^ 2 ^ b ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ (v * (1 + l + 1 / 2 ^ 100)) ^ 2 ^ b)
    | _, _ => false

private theorem tl_err {T TL : List (BitVec 64)} {b : ℕ} (h : tlOK T TL b = true) {j : ℕ}
    (hj : j < 2 ^ b) :
    Fin64 (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64)| ≤ 505 / 1000 / 2 ^ 52 ∧
      |tabV T b j * (1 + val (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64)) -
        (2 : ℝ) ^ ((j : ℝ) / (2 ^ b : ℕ))| ≤ 1 / 2 ^ 100 * tabV T b j := by
  unfold tlOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  have hj' := h.2 j hj
  generalize hv : ExecFloat.Binary.toRat?
    (ExecFloat.Binary.ofNatBits (tabW T b j).toNat : Binary64) = o at hj'
  generalize hw : ExecFloat.Binary.toRat?
    (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64) = o' at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some v =>
    cases o' with
    | none => exact absurd hj' (by simp)
    | some l =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
      obtain ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ := hj'
      have hvv : tabV T b j = v := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
      have hlv : val (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64) = l :=
        ExecFloat.Binary.toReal_of_toRat?_eq_some hw
      have hlf : Fin64 (ExecFloat.Binary.ofNatBits (TL.getD j 0).toNat : Binary64) :=
        Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) hw
      rw [hvv, hlv]
      have b0 : |(l : ℝ)| ≤ 505 / 1000 / 2 ^ 52 := by
        have := (Rat.cast_le (K := ℝ)).2 a0; push_cast at this; exact this
      have b1 : 0 ≤ (v : ℝ) * (1 + l + 1 / 2 ^ 100) := by
        have := (Rat.cast_le (K := ℝ)).2 a1; push_cast at this; exact this
      have b2 : ((v : ℝ) * (1 + l - 1 / 2 ^ 100)) ^ 2 ^ b ≤ 2 ^ j := by
        have := (Rat.cast_le (K := ℝ)).2 a2; push_cast at this; exact this
      have b3 : (2 : ℝ) ^ j ≤ ((v : ℝ) * (1 + l + 1 / 2 ^ 100)) ^ 2 ^ b := by
        have := (Rat.cast_le (K := ℝ)).2 a3; push_cast at this; exact this
      obtain ⟨c1, c2⟩ := Mathri.Real.two_rpow_div_mem (by positivity) b1 b2 b3
      refine ⟨hlf, b0, ?_⟩
      rw [abs_le]; constructor <;> linarith only [c1, c2]

private theorem low7 {n : ℕ} {k : ℤ} (hs : (n : ℤ) = wBig 7 + k) :
    n % 2 ^ 7 = (k % 2 ^ 7).toNat ∧ (k % 2 ^ 7).toNat < 2 ^ 7 := by
  have e : ((wBig 7 : ℕ) : ℤ) = 128 * 9404416 := by decide
  rw [e] at hs
  norm_num
  omega

/-- The entry that `s` reads. -/
theorem tlF_eq {T TL : List (BitVec 64)} (h : tlOK T TL 7 = true) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig 7 + k) :
    tlF TL s = ExecFloat.Binary.ofNatBits (TL.getD (k % 2 ^ 7).toNat 0).toNat := by
  have hl : TL.length = 2 ^ 7 := by
    unfold tlOK at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hslt : ExecFloat.Binary.toNatBits s < 2 ^ 32 :=
    (ExecFloat.Binary.toModel s).toNatBits_lt_two_pow
  have hj : (bits32 s).toNat % TL.length = (k % 2 ^ 7).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt, hl]
    exact (low7 hs).1
  unfold tlF; rw [hj]

theorem tl_spec {T TL : List (BitVec 64)} (h : tlOK T TL 7 = true) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig 7 + k) :
    Fin64 (tlF TL s) ∧ |val (tlF TL s)| ≤ 505 / 1000 / 2 ^ 52 ∧
      |tabV T 7 (k % 2 ^ 7).toNat * (1 + val (tlF TL s)) -
        (2 : ℝ) ^ (((k % 2 ^ 7).toNat : ℝ) / (2 ^ 7 : ℕ))| ≤
        1 / 2 ^ 100 * tabV T 7 (k % 2 ^ 7).toNat := by
  rw [tlF_eq h hs]
  exact tl_err h (low7 hs).2

end Mathri.FastM
