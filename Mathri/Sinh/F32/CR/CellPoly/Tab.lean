/-
The table and the scale of the CellPoly kernel of `sinhf`, `coshf` and `tanhf`: the entries
`M[j] = RN(2^(j/64) - 1)` against 64th powers (`hcpTabOK`, decided by the kernel; `hcpTab_spec`),
and for `k < 8320` the scale `2^⌊k/64⌋` and the entry `M[k mod 64]` that the program reads
(`hcpScale_spec`, `hcpTab_eq`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Fn
public import Mathri.Real.Exp2
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Each of the 64 entries is a binary64 `v ∈ [0, 1)`, `0` at `j = 0`, with `1 + v` within
`v·2^-53` and `2^-54` of `2^(j/64)` (against 64th powers). -/
def hcpTabOK (M : List (BitVec 64)) : Bool :=
  M.length == 64 && (List.range 64).all fun j =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (M.getD j 0).toNat : Binary64) with
    | some v => decide (0 ≤ v) && decide (v < 1) && (j != 0 || decide (v = 0)) &&
        decide ((1 + v - v / 2 ^ 53) ^ 64 ≤ 2 ^ j) && decide ((2 : ℚ) ^ j ≤ (1 + v + v / 2 ^ 53) ^ 64) &&
        decide ((1 + v - 1 / 2 ^ 54) ^ 64 ≤ 2 ^ j) && decide ((2 : ℚ) ^ j ≤ (1 + v + 1 / 2 ^ 54) ^ 64)
    | none => false

/-- The entry `j` of the table. -/
abbrev hcpTabV (M : List (BitVec 64)) (j : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (M.getD j 0).toNat

set_option maxRecDepth 10000 in
theorem hcpTab_spec {M : List (BitVec 64)} (h : hcpTabOK M = true) :
    M.length = 64 ∧ ∀ j < 64, Fin64 (hcpTabV M j) ∧ 0 ≤ val (hcpTabV M j) ∧
      val (hcpTabV M j) < 1 ∧ (j = 0 → val (hcpTabV M j) = 0) ∧
      |1 + val (hcpTabV M j) - (2 : ℝ) ^ ((j : ℝ) / 64)| ≤ val (hcpTabV M j) / 2 ^ 53 ∧
      |1 + val (hcpTabV M j) - (2 : ℝ) ^ ((j : ℝ) / 64)| ≤ 1 / 2 ^ 54 := by
  unfold hcpTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' := h.2 j hj
  generalize hv : ExecFloat.Binary.toRat? (hcpTabV M j) = o at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hj'
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, hz⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hj'
    have hf : Fin64 (hcpTabV M j) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (hcpTabV M j)) hv
    have hval : val (hcpTabV M j) = v := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    rw [hval]
    refine ⟨hf, by exact_mod_cast h0, by exact_mod_cast h1, fun hj0 => ?_, ?_, ?_⟩
    · rcases hz with hz | hz
      · exact absurd hj0 hz
      · exact_mod_cast hz
    · have h3' : (1 + (v : ℝ) - v / 2 ^ 53) ^ 64 ≤ 2 ^ j := by
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
      have h4' : (2 : ℝ) ^ j ≤ (1 + (v : ℝ) + v / 2 ^ 53) ^ 64 := by
        have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
      have hv0 : (0 : ℝ) ≤ v := by exact_mod_cast h0
      obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 64) (by norm_num)
        (by positivity) h3' h4'
      push_cast at l r
      rw [abs_le]; constructor <;> linarith
    · have h5' : (1 + (v : ℝ) - 1 / 2 ^ 54) ^ 64 ≤ 2 ^ j := by
        have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
      have h6' : (2 : ℝ) ^ j ≤ (1 + (v : ℝ) + 1 / 2 ^ 54) ^ 64 := by
        have := (Rat.cast_le (K := ℝ)).2 h6; push_cast at this; exact this
      have hv0 : (0 : ℝ) ≤ v := by exact_mod_cast h0
      obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 64) (by norm_num)
        (by positivity) h5' h6'
      push_cast at l r
      rw [abs_le]; constructor <;> linarith

set_option maxRecDepth 10000 in
/-- **The scale**: `2^⌊k/64⌋` for `k < 8320`. -/
theorem hcpScale_spec {K : ℕ} (hK : K < 8320) :
    Fin64 (hcpScale (BitVec.ofNat 64 K)) ∧ val (hcpScale (BitVec.ofNat 64 K)) = 2 ^ (K / 64) := by
  have hw : (((BitVec.ofNat 64 K >>> 6) <<< 52) + 0x3ff0000000000000#64).toNat =
      (K / 64 + 1023) * 2 ^ 52 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    have h1 : K % 2 ^ 64 = K := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : K / 2 ^ 6 * 2 ^ 52 % 2 ^ 64 = K / 64 * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    rw [h2, ← add_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : (K / 64 + 1023) * 2 ^ 52 < 2 ^ 64 := by omega
  have hs : hcpScale (BitVec.ofNat 64 K) = ExecFloat.Binary.ofNatBits ((K / 64 + 1023) * 2 ^ 52) := by
    unfold hcpScale; rw [hw]
  rw [hs]
  have hw' : ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits ((K / 64 + 1023) * 2 ^ 52) : Binary64) = (K / 64 + 1023) * 2 ^ 52 :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)
  have hfin : Fin64 (ExecFloat.Binary.ofNatBits ((K / 64 + 1023) * 2 ^ 52) : Binary64) := by
    exact (fin_iff_word64 _).2 (by rw [hw']; omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [hw']; omega), hw']
  have h1 : (K / 64 + 1023) * 2 ^ 52 / 2 ^ 63 = 0 := by omega
  have h2 : (K / 64 + 1023) * 2 ^ 52 % 2 ^ 52 = 0 := by omega
  have h3 : (((K / 64 + 1023) * 2 ^ 52 / 2 ^ 52 % 2048 : ℕ) : ℤ) = (K / 64 : ℕ) + 1023 := by omega
  rw [h1, h2, h3]
  simp only [zero_ne_one, ite_false, one_mul, add_zero]
  rw [show ((K / 64 : ℕ) : ℤ) + 1023 - 1075 = ((K / 64 : ℕ) : ℤ) - 52 by ring,
    zpow_sub₀ (by norm_num), zpow_natCast]
  field_simp
  norm_num

/-- **The entry** that the program reads at `k`. -/
theorem hcpTab_eq (W : HCPWords) (hlen : W.M.length = 64) (K : ℕ) (hK : K < 2 ^ 64) :
    hcpTab W (BitVec.ofNat 64 K) = hcpTabV W.M (K % 64) := by
  unfold hcpTab hcpTabV
  rw [hlen]
  congr 3
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK,
    show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (show K % 2 ^ 6 < 2 ^ 32 by omega)]
  omega

end Mathri.Sinh
