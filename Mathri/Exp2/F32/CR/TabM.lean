/-
The table of `2^(j/N)`, `N = 2^b`, read with the exponent added in place (docs/expf.md): the entry `j`
is the word of `T_j ≈ 2^(j/N)` less `j·2^(52-b)`, so that for a binary32 `s = 1.5·2^(23-b) + k/N`
(`Mathri.FastM.big_round`), whose word ends in `k = N·e + j`,

    te = double(T[bits(s) mod N] + (bits(s) << (52-b)))

is `T_j·2^e`, exactly and in every rounding mode (`te_spec`): everything of the word of `s` above `k`
is shifted out.
-/
module

public import Mathri.Exp2.F32.CR.RedM
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of a binary32. -/
abbrev bits32 (s : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s)

/-- `T[bits(s) mod #T] + (bits(s) << c)`, as a binary64. -/
noncomputable def teF (T : List (BitVec 64)) (c : ℕ) (s : Binary32) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (T.getD ((bits32 s).toNat % T.length) 0 + (bits32 s).setWidth 64 <<< c).toNat

/-- The MathriIR of `teF`. -/
def teIR {Γ : List Ty} (T : List (BitVec 64)) (c : ℕ) (s : Exp Γ .f32) : Exp Γ .f64 :=
  .ofBits64 (.iadd (.table "" T (.bits s)) (.shl (.zext (.bits s)) c))

theorem teIR_evalM {Γ : List Ty} (m : Mode) (pool : ℕ → Binary32) (T : List (BitVec 64)) (c : ℕ)
    (s : Exp Γ .f32) (ρ : Env Γ) :
    (teIR T c s).evalM m pool ρ = teF T c (s.evalM m pool ρ) := (rfl)

/-- The word of `T_j`. -/
def tabW (T : List (BitVec 64)) (b j : ℕ) : BitVec 64 :=
  T.getD j 0 + BitVec.ofNat 64 (j * 2 ^ (52 - b))

/-- `T_j`. -/
noncomputable def tabV (T : List (BitVec 64)) (b j : ℕ) : ℝ :=
  val (ExecFloat.Binary.ofNatBits (tabW T b j).toNat : Binary64)

/-- The check of the table: `2^b` words, `1 ≤ T_j < 2`, and `T_j` within `ε·T_j` of `2^(j/2^b)`. -/
def tabOK (T : List (BitVec 64)) (b : ℕ) (ε : ℚ) : Bool :=
  T.length == 2 ^ b && (List.range (2 ^ b)).all fun j =>
    decide ((tabW T b j).toNat / 2 ^ 52 = 1023) &&
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (tabW T b j).toNat : Binary64) with
    | some v => decide (0 ≤ v * (1 + ε)) && decide ((v * (1 - ε)) ^ 2 ^ b ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ (v * (1 + ε)) ^ 2 ^ b)
    | none => false

/-- **The table**: `T_j` within `ε·T_j` of `2^(j/2^b)`, and `te = T_j·2^e`. -/
theorem tab_err {T : List (BitVec 64)} {b : ℕ} {ε : ℚ} (h : tabOK T b ε = true) {j : ℕ}
    (hj : j < 2 ^ b) :
    |tabV T b j - (2 : ℝ) ^ ((j : ℝ) / (2 ^ b : ℕ))| ≤ ε * tabV T b j := by
  unfold tabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  have hj' := (h.2 j hj).2
  generalize hv : ExecFloat.Binary.toRat?
    (ExecFloat.Binary.ofNatBits (tabW T b j).toNat : Binary64) = o at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    obtain ⟨⟨h0, h1⟩, h2⟩ := hj'
    have hval : tabV T b j = v := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    rw [hval]
    have h1' : ((v : ℝ) * (1 - ε)) ^ 2 ^ b ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
    have h2' : (2 : ℝ) ^ j ≤ ((v : ℝ) * (1 + ε)) ^ 2 ^ b := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
    have h0' : 0 ≤ (v : ℝ) * (1 + ε) := by
      have := (Rat.cast_le (K := ℝ)).2 h0; push_cast at this; exact this
    obtain ⟨a, c⟩ := Mathri.Real.two_rpow_div_mem (by positivity) h0' h1' h2'
    rw [abs_le]; constructor <;> linarith only [a, c]

private theorem tab_word {T : List (BitVec 64)} {b : ℕ} {ε : ℚ} (h : tabOK T b ε = true) {j : ℕ}
    (hj : j < 2 ^ b) : (tabW T b j).toNat / 2 ^ 52 = 1023 := by
  unfold tabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact (h.2 j hj).1

theorem tabV_mem {T : List (BitVec 64)} {b : ℕ} {ε : ℚ} (h : tabOK T b ε = true) {j : ℕ}
    (hj : j < 2 ^ b) : 1 ≤ tabV T b j ∧ tabV T b j < 2 := by
  have hw := tab_word h hj
  set W := (tabW T b j).toNat with hW
  have hF : W % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have h1 := (val_ofNatBits_normal false 1023 (W % 2 ^ 52) (by norm_num) (by norm_num) hF).2
  rw [show (if false = true then 2 ^ 63 else 0) + 1023 * 2 ^ 52 + W % 2 ^ 52 = W by
    simp only [Bool.false_eq_true, ite_false]; omega] at h1
  unfold tabV
  rw [← hW, h1]
  simp only [Bool.false_eq_true, ite_false, one_mul]
  generalize W % 2 ^ 52 = F at hF
  have hF' : (F : ℝ) < 2 ^ 52 := by exact_mod_cast hF
  have hF0 : (0 : ℝ) ≤ (F : ℝ) := Nat.cast_nonneg _
  rw [show (((1023 : ℕ) : ℤ) - 1075) = -52 by norm_num, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by
    norm_num]
  push_cast
  constructor
  · rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith only [hF0]
  · rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith only [hF']

/-- The word of `te`, for the two tables in use. -/
private theorem te_word {b : ℕ} (hb : b = 7 ∨ b = 8) {t w : BitVec 64} {s : BitVec 32} {k : ℤ}
    (hs : (s.toNat : ℤ) = wBig b + k) (hw : w = t + BitVec.ofNat 64 ((k % 2 ^ b).toNat * 2 ^ (52 - b)))
    (hw1 : w.toNat / 2 ^ 52 = 1023) (h1 : -1022 ≤ k / 2 ^ b) (h2 : k / 2 ^ b ≤ 1000) :
    (t + s.setWidth 64 <<< (52 - b)).toNat =
      (1023 + k / 2 ^ b).toNat * 2 ^ 52 + w.toNat % 2 ^ 52 := by
  have hsl := s.isLt
  have htl := t.isLt
  have e1 : (s.setWidth 64 <<< (52 - b)).toNat = s.toNat * 2 ^ (52 - b) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := s.toNat) (by omega)]
  have e2 : w.toNat = (t.toNat + (k % 2 ^ b).toNat * 2 ^ (52 - b) % 2 ^ 64) % 2 ^ 64 := by
    rw [hw, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [BitVec.toNat_add, e1]
  rcases hb with rfl | rfl
  · unfold wBig at hs
    norm_num at hs e2 h1 h2 hw1 ⊢
    omega
  · unfold wBig at hs
    norm_num at hs e2 h1 h2 hw1 ⊢
    omega

/-- **`te = T_j·2^e`** for `k = 2^b·e + j`. -/
theorem te_spec {T : List (BitVec 64)} {b : ℕ} {ε : ℚ} (h : tabOK T b ε = true)
    (hb : b = 7 ∨ b = 8) {s : Binary32} {k : ℤ}
    (hs : (ExecFloat.Binary.toNatBits s : ℤ) = wBig b + k) (h1 : -1022 ≤ k / 2 ^ b)
    (h2 : k / 2 ^ b ≤ 1000) :
    Fin64 (teF T (52 - b) s) ∧
      val (teF T (52 - b) s) = tabV T b (k % 2 ^ b).toNat * (2 : ℝ) ^ (k / 2 ^ b) := by
  have hl : T.length = 2 ^ b := by
    unfold tabOK at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hslt : ExecFloat.Binary.toNatBits s < 2 ^ 32 :=
    (ExecFloat.Binary.toModel s).toNatBits_lt_two_pow
  have hsn : (bits32 s).toNat = ExecFloat.Binary.toNatBits s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt]
  have hpos : (0 : ℤ) < 2 ^ b := by positivity
  have hjl : (k % 2 ^ b).toNat < 2 ^ b := by
    have a := Int.emod_nonneg k hpos.ne'
    have c := Int.emod_lt_of_pos k hpos
    have : ((k % 2 ^ b).toNat : ℤ) < ((2 ^ b : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast this
  have hj : (bits32 s).toNat % T.length = (k % 2 ^ b).toNat := by
    rw [hsn, hl]
    rcases hb with rfl | rfl <;> (unfold wBig at hs; norm_num at hs ⊢; omega)
  have hw1 := tab_word h hjl
  set j := (k % 2 ^ b).toNat with hjd
  have hW := te_word hb (t := T.getD j 0) (w := tabW T b j) (s := bits32 s) (k := k)
    (by rw [hsn]; exact hs) (by unfold tabW; rw [hjd]) hw1 h1 h2
  set W := (tabW T b j).toNat with hWd
  set e := k / 2 ^ b with hed
  have hF : W % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have a1 := val_ofNatBits_normal false 1023 (W % 2 ^ 52) (by norm_num) (by norm_num) hF
  have a2 := val_ofNatBits_normal false (1023 + e).toNat (W % 2 ^ 52) (by omega) (by omega) hF
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at a1 a2
  rw [show 1023 * 2 ^ 52 + W % 2 ^ 52 = W by omega] at a1
  have ht : teF T (52 - b) s =
      ExecFloat.Binary.ofNatBits ((1023 + e).toNat * 2 ^ 52 + W % 2 ^ 52) := by
    unfold teF; rw [hj, hW]
  rw [ht]
  refine ⟨a2.1, a2.2.trans ?_⟩
  have hV : tabV T b j = ((2 ^ 52 + W % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ (((1023 : ℕ) : ℤ) - 1075) :=
    a1.2
  rw [hV, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

end Mathri.FastM
