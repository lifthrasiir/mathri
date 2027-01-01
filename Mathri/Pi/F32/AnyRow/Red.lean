/-
What the reductions of `Mathri.Pi.F32.AnyRow.Fn` give (`SRed`, `TRed`): the exact remainder, and the row. Both for
the one to nearest in every mode (`any_sRed`, …) and, in round-to-nearest, for the sum with `C`
(`rn_sRed`, …, from `Mathri.Pi.rowRed_spec` and `trRed_spec`).
-/
module

public import Mathri.Pi.F32.AnyRow.Fn
import Mathri.Pi.F32.CR.Row
import Mathri.Pi.F32.CR.TanRow

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nearF nearI)

/-- `x = K/64 + r`, `|r| ≤ 2^-7`, and the row `K` (32 on for `cospi`) modulo 128. -/
def SRed (fn : PiFn) (r : Binary32 → Binary32) (i : Binary32 → BitVec 32) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → |F32.val x| < (if fn = .cos then 32768 else 65536) →
    ∃ (K : ℤ) (j : ℕ), F32.Fin32 (r x) ∧ F32.val (r x) = F32.val x - K / 64 ∧
      |F32.val (r x)| ≤ 1 / 128 ∧ |F32.val x * 64 - K| ≤ 1 / 2 ∧
      (i x).toNat = 8 * j ∧ j < 128 ∧ (j : ℤ) = (K + if fn = .cos then 32 else 0) % 128

/-- `x = K/128 + r`, `|r| ≤ 2^-8`, and the row `K` modulo 128. -/
def TRed (r : Binary32 → Binary32) (i : Binary32 → BitVec 32) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 32768 →
    ∃ (K : ℤ) (j : ℕ), F32.Fin32 (r x) ∧ F32.val (r x) = F32.val x - K / 128 ∧
      |F32.val (r x)| ≤ 1 / 256 ∧ |F32.val x * 128 - K| ≤ 1 / 2 ∧
      (i x).toNat = 4 * j ∧ j < 128 ∧ (j : ℤ) = K % 128

private theorem row_toNat {w : BitVec 32} {sh : ℕ} (hs : sh ≤ 3) :
    ((w &&& 127#32) <<< sh).toNat = 2 ^ sh * (w.toNat % 128) := by
  have h : w.toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hp : 2 ^ sh ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hs
  have hm : w.toNat % 128 * 2 ^ sh < 2 ^ 32 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h hp (by norm_num)) (by norm_num)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt hm).trans (mul_comm _ _)

theorem any_sRed_sin (m : Mode) : SRed .sin (anyR 6 m) (anyI 6 3) := by
  intro x hx hb
  simp only [reduceCtorEq, ite_false] at hb
  obtain ⟨K, kf, kv, hK, hi, hi2⟩ := F32.near_spec (s := 6) (.inl rfl) hx (hb.trans_le (by norm_num))
  obtain ⟨rf, rv, rb⟩ := F32.near_sub m (by norm_num) hx kf kv hK
  have hp : (2 : ℝ) ^ (-((6 : ℕ) : ℤ)) = 1 / 64 := by norm_num
  rw [hp] at rv rb
  refine ⟨K, (nearI 6 x).toNat, rf, rv.trans (by ring), rb.trans (by norm_num), ?_, ?_, hi2, ?_⟩
  · convert hK using 2; norm_num
  · rw [anyI, row_toNat (by norm_num), Nat.mod_eq_of_lt hi2]; norm_num
  · simp only [reduceCtorEq, ite_false, add_zero]; exact hi

theorem any_sRed_cos (m : Mode) : SRed .cos (anyR 6 m) (anyIO 6 3 32#32) := by
  intro x hx hb
  simp only [ite_true] at hb
  obtain ⟨K, kf, kv, hK, hi, hi2⟩ := F32.near_spec (s := 6) (.inl rfl) hx (hb.trans_le (by norm_num))
  obtain ⟨rf, rv, rb⟩ := F32.near_sub m (by norm_num) hx kf kv hK
  have hp : (2 : ℝ) ^ (-((6 : ℕ) : ℤ)) = 1 / 64 := by norm_num
  rw [hp] at rv rb
  have ha : (nearI 6 x + 32#32).toNat = (nearI 6 x).toNat + 32 := by
    rw [BitVec.toNat_add, show (32#32).toNat = 32 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨K, ((nearI 6 x).toNat + 32) % 128, rf, rv.trans (by ring), rb.trans (by norm_num), ?_, ?_,
    Nat.mod_lt _ (by norm_num), ?_⟩
  · convert hK using 2; norm_num
  · rw [anyIO, row_toNat (by norm_num), ha]; norm_num
  · simp only [ite_true]; push_cast; rw [hi]; omega

theorem any_tRed (m : Mode) : TRed (anyR 7 m) (anyI 7 2) := by
  intro x hx hb
  obtain ⟨K, kf, kv, hK, hi, hi2⟩ := F32.near_spec (s := 7) (.inr rfl) hx (hb.trans_le (by norm_num))
  obtain ⟨rf, rv, rb⟩ := F32.near_sub m (by norm_num) hx kf kv hK
  have hp : (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 := by norm_num
  rw [hp] at rv rb
  refine ⟨K, (nearI 7 x).toNat, rf, rv.trans (by ring), rb.trans (by norm_num), ?_, ?_, hi2, hi⟩
  · convert hK using 2; norm_num
  · rw [anyI, row_toNat (by norm_num), Nat.mod_eq_of_lt hi2]; norm_num

theorem rn_sRed_sin : SRed .sin ((Rd.rn 0x48400000 3).r .nearest) ((Rd.rn 0x48400000 3).i .nearest) :=
  fun _ hx hb => rowRed_spec (fn := .sin) hx hb

theorem rn_sRed_cos : SRed .cos ((Rd.rn 0x48400020 3).r .nearest) ((Rd.rn 0x48400020 3).i .nearest) :=
  fun _ hx hb => rowRed_spec (fn := .cos) hx hb

theorem rn_tRed : TRed ((Rd.rn 0x47c00000 2).r .nearest) ((Rd.rn 0x47c00000 2).i .nearest) :=
  fun _ hx hb => trRed_spec hx hb

end Mathri.Pi.AnyRow
