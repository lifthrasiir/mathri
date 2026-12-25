/-
The binary32 output of the accurate path of `atan2f_in` as a word program: `gOut32T` truncates the
jammed top 64 bits `M` of `N` (`Mathri.F64.gTop`) by 40 bits and puts the exponent field
`log₂N + 126 - k` (from the word `k - 190`) above them, giving the word `c32BitsT N k`
(`Mathri.Atan2.F32.IN.AccOut`), the binary32 below `N/2^k`.
-/
module

import Mathri.Atan2.F32.CR.LinOut
public import Mathri.Atan2.F32.IN.AccOut

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin FloatLib.Numerics
open Mathri.F64 (gTop gTop_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The truncated binary32 output: from the 8 limbs of `N` and the word `k - 190`, the word of the
binary32 below `N/2^k`. -/
def gOut32T (Nl : List ℕ) (kk : ℕ) : Gen ℕ := do
  let o ⇐ Gen.noted "Truncate N/2^k to binary32: exponent field from log2(N) - k, plus the" <|
          Gen.noted "24 top bits, whose leading one adds one to the exponent." (gTop Nl)
  let q ⇐ Gen.emit (.shr o.1 40)
  let E ⇐ Gen.emit (.sub o.2.1 kk)
  let es ⇐ Gen.emit (.shl E 23)
  Gen.emit (.add es q)

theorem gOut32T_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {kk N k : ℕ} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (hk1 : 223 ≤ k) (hk2 : k ≤ 224) :
    Spec ρ₀ (gOut32T Nl kk)
      (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs kk (BitVec.ofNat 64 (k - 190)))
      (fun o vs => Has vs o (BitVec.ofNat 64 (c32BitsT N k))) := by
  unfold gOut32T
  refine Spec.start fun vs0 ⟨hN1, hN2, hkk⟩ => ?_
  refine Spec.gen_step (gTop_spec ρ₀ hl hlo hhi)
    (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN2]⟩)
    fun o vs30 e30 ⟨hM, he1, _, _, hMb⟩ => ?_
  set Mv := shiftRightJam N (N.log2 - 63) with hMv
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 40)) (fun vs hv => by
      rw [sem_shr (hM.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [bv_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hMb)])
    fun q vs31 e31 hq => ?_
  have hL225 : N.log2 < 225 := (Nat.log2_lt (by positivity)).2 hhi
  have hL162 : 162 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  refine Spec.emit_step (w := BitVec.ofNat 64 (N.log2 + 126 - k)) (fun vs hv => by
      rw [sem_sub (he1.mono (by ext_tac)) (hkk.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k - 190 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show N.log2 - 64 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show N.log2 + 126 - k < 2 ^ 64 by omega)]
      omega) fun E vs43 e43 hE => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((N.log2 + 126 - k) * 2 ^ 23)) (fun vs hv => by
      rw [sem_shl (hE.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      have h1 : N.log2 + 126 - k < 2 ^ 64 := by omega
      have h2 : (N.log2 + 126 - k) * 2 ^ 23 < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show N.log2 + 126 - k < 2 ^ 12 by omega) (by positivity))
          (by norm_num)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]) fun es vs44 e44 hes => ?_
  refine Spec.last (Spec.emit (w := BitVec.ofNat 64 (c32BitsT N k)) (F := fun _ => True)
      (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_add (hes.mono hv) (hq.mono (by ext_tac)), ← BitVec.ofNat_add, c32BitsT], trivial⟩)
    fun bits vs _ h => h.1

end Mathri.Atan2
