/-
The kernel of the FMA-free SPMD `sinf` and `cosf` at a reduction, in any rounding mode `m`
(`nsKM_spec`). From `x·128/π = K + T` (`t` within `4u·|T| + δ` of `T`, `i ≡ K mod 256`), with
`q = (K + 32) div 64` and `x = q·π/2 + π·Y/128`:

* `s` and `c` are within `15·2^-31` relative plus `η` of `sin(π·Y/128)` and `cos(π·Y/128)`
  (`Mathri.Tan.nfSC_spec`, the error budget of the FMA-free `mathri_tanf_p0`);
* bits 6 and 7 of `i + 32` are those of `q` (`ns_index`), and the choice on the words returns `s`,
  `c`, `-s` or `-c` (`nsSel_spec`), which is `sin x` up to that error (`ns_trig`).
-/
module

public import Mathri.Sin.F32.P0.NoFma.Kernel
public import Mathri.Tan.F32.P0.NoFma.Err
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Sin

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats Mathri.Tan
open Mathri.IR (Mode)

/-- Bits 6 and 7 of `i + 32` are the low two bits of `q = (K + 32) div 64`. -/
theorem ns_index {i : BitVec 32} {K : ℤ} (hi : i.toNat % 256 = (K % 256).toNat) :
    ((((i + 32#32) >>> 6) &&& 1#32) = 1#32 ↔ (K + 32) / 64 % 2 = 1) ∧
      ((((i + 32#32) >>> 7) &&& 1#32) = 1#32 ↔ (K + 32) / 64 / 2 % 2 = 1) := by
  have hK0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
  have hK1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
  have hlt := i.isLt
  constructor
  · rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_add, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (32#32).toNat = 32 from rfl]
    omega
  · rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_add, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (32#32).toNat = 32 from rfl]
    omega

/-- A bit is zero or one. -/
private theorem bit01 (b : BitVec 32) : (b &&& 1#32) = 1#32 ∨ (b &&& 1#32) = 0#32 := by
  have : (b &&& 1#32).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rcases (by omega : (b &&& 1#32).toNat = 0 ∨ (b &&& 1#32).toNat = 1) with h | h
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

/-- **The choice on the words**: `s` or `c` by bit 6, negated by bit 7. -/
theorem nsSel_spec (i : BitVec 32) {s c : Binary64} (fs : Fin64 s) (fc : Fin64 c) :
    Fin64 (nsSel i s c) ∧ val (nsSel i s c) =
      (if (((i + 32#32) >>> 7) &&& 1#32) = 1#32 then -1 else 1) *
        (if (((i + 32#32) >>> 6) &&& 1#32) = 1#32 then val c else val s) := by
  have fsz : Fin64 (ExecFloat.Binary.ofNatBits (nfBits s).toNat : Binary64) := by
    rw [nf_bits]; exact fs
  have fcz : Fin64 (ExecFloat.Binary.ofNatBits (nfBits c).toNat : Binary64) := by
    rw [nf_bits]; exact fc
  unfold nsSel nsMask nsSign
  rcases bit01 ((i + 32#32) >>> 6) with h6 | h6 <;>
    rcases bit01 ((i + 32#32) >>> 7) with h7 | h7 <;>
    rw [h6, h7] <;> simp only [ite_true, ite_false, BitVec.reduceEq, one_mul, neg_one_mul]
  · rw [show (0#64 - (1#32).setWidth 64) = BitVec.allOnes 64 by decide,
      show ((1#32).setWidth 64 <<< 63) = 0x8000000000000000#64 by decide, BitVec.and_allOnes,
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    obtain ⟨f, v⟩ := val_xor_sign (nfBits c) fcz
    rw [nf_bits] at v
    exact ⟨f, v⟩
  · rw [show (0#64 - (1#32).setWidth 64) = BitVec.allOnes 64 by decide,
      show ((0#32).setWidth 64 <<< 63) = 0#64 by decide, BitVec.and_allOnes,
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero, nf_bits]
    exact ⟨fc, rfl⟩
  · rw [show (0#64 - (0#32).setWidth 64) = 0#64 by decide,
      show ((1#32).setWidth 64 <<< 63) = 0x8000000000000000#64 by decide, BitVec.and_zero,
      BitVec.xor_zero]
    obtain ⟨f, v⟩ := val_xor_sign (nfBits s) fsz
    rw [nf_bits] at v
    exact ⟨f, v⟩
  · rw [show (0#64 - (0#32).setWidth 64) = 0#64 by decide,
      show ((0#32).setWidth 64 <<< 63) = 0#64 by decide, BitVec.and_zero, BitVec.xor_zero,
      BitVec.xor_zero, nf_bits]
    exact ⟨fs, rfl⟩

/-- **The quadrant**: with `x = π/128·Y + q·π/2`, `sin x` is `±sin(π·Y/128)` or `±cos(π·Y/128)` by
the low two bits of `q`. -/
theorem ns_trig {x Y : ℝ} {q : ℤ} (hx : x = Real.pi / 128 * Y + q * (Real.pi / 2)) :
    Real.sin x = (if q / 2 % 2 = 1 then -1 else 1) *
      (if q % 2 = 1 then Real.cos (Real.pi / 128 * Y) else Real.sin (Real.pi / 128 * Y)) := by
  set w := Real.pi / 128 * Y
  have hq : q = 4 * (q / 2 / 2) + 2 * (q / 2 % 2) + q % 2 := by omega
  have hx' : x = (w + ((q % 2 : ℤ) : ℝ) * (Real.pi / 2) + ((q / 2 % 2 : ℤ) : ℝ) * Real.pi) +
      ((q / 2 / 2 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hx]
    have : (q : ℝ) = 4 * ((q / 2 / 2 : ℤ) : ℝ) + 2 * ((q / 2 % 2 : ℤ) : ℝ) + ((q % 2 : ℤ) : ℝ) := by
      exact_mod_cast hq
    rw [this]; ring
  rw [hx', Real.sin_add_int_mul_two_pi]
  rcases Int.emod_two_eq q with h1 | h1 <;> rcases Int.emod_two_eq (q / 2) with h2 | h2 <;>
    rw [h1, h2] <;> simp only [Int.cast_zero, Int.cast_one, zero_mul, add_zero, one_mul,
      ite_true, ite_false, Real.sin_add_pi, Real.sin_add_pi_div_two, neg_mul, one_mul,
      show (0 : ℤ) = 1 ↔ False by decide]

/-- A sign `±1` keeps a relative and absolute error. -/
private theorem sgn_err {a b e η : ℝ} (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (h : |a - b| ≤ e * |b| + η) :
    |σ * a - σ * b| ≤ e * |σ * b| + η := by
  rcases hσ with rfl | rfl
  · rw [show -1 * a - -1 * b = -(a - b) by ring, abs_neg, neg_one_mul, abs_neg]; exact h
  · rw [one_mul, one_mul]; exact h

set_option maxHeartbeats 1000000 in
/-- **The kernel at a reduction** in the mode `m`: within `15·2^-31·|sin x| + η` of `sin x`. -/
theorem nsKM_spec (m : Mode) {P : NFPoly} (hP : NFInst P) {x : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40) (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ)
    {η : ℝ} (hη : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ η) :
    Fin64 (nsKM m P t i) ∧ |val (nsKM m P t i) - Real.sin x| ≤ 15 / 2 ^ 31 * |Real.sin x| + η := by
  obtain ⟨Y, hx, fs, fc, es, ec⟩ := nfSC_spec m hP hi ht hδ0 hδ hT htT hη
  obtain ⟨i6, i7⟩ := ns_index hi
  have htr := ns_trig hx
  obtain ⟨f, v⟩ := nsSel_spec i fs fc
  unfold nsKM
  refine ⟨f, ?_⟩
  rw [v, htr]
  simp only [i6, i7]
  refine sgn_err _ (by split_ifs <;> simp) ?_
  split_ifs
  · exact ec
  · exact es

end Mathri.Sin
