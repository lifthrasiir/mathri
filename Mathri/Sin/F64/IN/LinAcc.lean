/-
The accurate path of the binary64 `sin_in` as one straight-line word program (`gAccZ`): that of
`mathri_sin_cr` (`Mathri.Sin.F64.CR.LinAcc`) with the output truncated (`gOutZ`) instead of rounded
to nearest. From the word of a finite `x` with `|x| ≥ 2^-26` whose magnitude is no exception of
`Mathri.TMD.sin_in_tmd`, it computes a strict truncation of `sin x` (`accZIR_eval`).
-/
module

public import Mathri.Sin.F64.CR.LinAcc
public import Mathri.Sin.F64.IN.AccOut

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The jammed top 64 bits of `N`, shifted by 11, are its top 53 bits. -/
theorem jam_div11 {N : ℕ} (hL : 63 ≤ N.log2) :
    shiftRightJam N (N.log2 - 63) / 2 ^ 11 = N / 2 ^ (N.log2 - 52) := by
  have hq : N / 2 ^ (N.log2 - 63) / 2 ^ 11 = N / 2 ^ (N.log2 - 52) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  rw [jam_eq]
  split
  · exact hq
  · rw [← hq]
    set q := N / 2 ^ (N.log2 - 63)
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have h1 : q ||| 1 = q + 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        rcases i with _ | i
        · simp [Nat.testBit_zero, h, Nat.add_mod]
        · rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
            show (q + 1) / 2 = q / 2 by omega]
          simp
      rw [h1]
      omega
    · have h1 : q ||| 1 = q := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or]
        rcases i with _ | i
        · simp [Nat.testBit_zero, h]
        · simp [Nat.testBit_succ]
      rw [h1]

variable {Γ₀ : List Ty}

/-- The output: from the 8 limbs of `N` and a word that is `1` for a negative result, the word of
`±RZ(N/2^224)`. -/
def gOutZ (Nl : List ℕ) (sg : ℕ) : Gen ℕ := do
  let o ⇐ Gen.noted
    "Output toward zero: the top bits of N and its bit length give the magnitude N/2^224 \
        truncated to 53 bits."
    (gTop Nl)
  let q ⇐ Gen.emit (.shr o.1 11)
  let c862 ⇐ Gen.noted
    "Assemble the double: sign, exponent field and mantissa."
    (Gen.emit (.const 862))
  let E ⇐ Gen.emit (.add o.2.1 c862)
  let es ⇐ Gen.emit (.shl E 52)
  let ss ⇐ Gen.emit (.shl sg 63)
  let b1 ⇐ Gen.emit (.add ss es)
  Gen.emit (.add b1 q)

theorem gOutZ_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {sg N : ℕ} {sb : Bool} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    Spec ρ₀ (gOutZ Nl sg) (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs sg (if sb then 1 else 0))
      (fun o vs => Has vs o (BitVec.ofNat 64 (c64BitsZ N sb))) := by
  unfold gOutZ
  refine Spec.start fun vs0 ⟨hN1, hN2, hsg⟩ => ?_
  refine Spec.gen_step (gTop_spec ρ₀ hl hlo hhi) (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN2]⟩)
    fun o vs30 e30 ⟨hM, he1, _hzr, _hone, hMb⟩ => ?_
  set Mv := shiftRightJam N (N.log2 - 63) with hMv
  have hL225 : N.log2 < 225 := (Nat.log2_lt (by positivity)).2 hhi
  have hL162 : 162 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  refine Spec.emit_step (w := BitVec.ofNat 64 (N / 2 ^ (N.log2 - 52))) (fun vs hv => by
      rw [sem_shr (hM.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [bv_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb, jam_div11 (by omega), BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (c64z_mant hlo hhi).2.2.2.1 (by norm_num))).symm)
    fun q vs31 e31 hq => ?_
  refine Spec.emit_step (w := 862) (fun _ _ => rfl) fun c862 vs41 e41 hc862 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (N.log2 + 798)) (fun vs hv => by
      rw [sem_add (he1.mono (by ext_tac)) (hc862.mono hv), show (862 : BitVec 64) = BitVec.ofNat 64 862 from rfl,
        ← BitVec.ofNat_add]
      congr 1; omega) fun E vs43 e43 hE => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((N.log2 + 798) * 2 ^ 52)) (fun vs hv => by
      rw [sem_shl (hE.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      have h1 : N.log2 + 798 < 2 ^ 64 := by omega
      have h2 : (N.log2 + 798) * 2 ^ 52 < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show N.log2 + 798 < 2 ^ 12 by omega) (by positivity))
          (by norm_num)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]) fun es vs44 e44 hes => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 63 else 0)) (fun vs hv => by
      rw [sem_shl (hsg.mono (by ext_tac))]; cases sb <;> rfl) fun ss vs45 e45 hss => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 63 else 0) + BitVec.ofNat 64 ((N.log2 + 798) * 2 ^ 52))
    (fun vs hv => sem_add (hss.mono hv) (hes.mono (by ext_tac))) fun b1 vs46 e46 hb1 => ?_
  refine Spec.last (Spec.emit (w := BitVec.ofNat 64 (c64BitsZ N sb)) (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_add (hb1.mono hv) (hq.mono (by ext_tac)), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        c64BitsZ], trivial⟩) fun bits vs _ h => h.1

/-- The accurate path of `sin_in`, from the word `xb` of `x`. -/
def gAccZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
    "Accurate path of sin_in, in integers, on the bits xb of x."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  let o ⇐ Gen.noted
    "\nReduction: |x|*128/pi = k + phi, giving j = k mod 256, the sign of phi and |phi|."
    (gRed ax)
  let k ⇐ Gen.noted "Fixed-point sine of the reduced argument." (gKer o.1 o.2.1 o.2.2)
  let s ⇐ Gen.noted
    "sin is odd: flip the sign for negative x; then truncate."
    (Gen.emit (.xor k.2 sx))
  gOutZ k.1 s

/-- **The accurate path of `sin_in` as a word program**: as `gAcc_spec`, the word
`c64BitsZ N (s xor sign X)`. -/
private theorem gAccZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 996 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 2046)
    (hlo : 2 ^ 162 ≤ (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hhi : (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccZ xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64BitsZ (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            decide (X.toNat / 2 ^ 63 = 1))))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  have hA : c64Acc E (F + 2 ^ 52) = c64Ker (c64Red E (F + 2 ^ 52)).1 (c64Red E (F + 2 ^ 52)).2.1
    (c64Red E (F + 2 ^ 52)).2.2 := rfl
  obtain ⟨hR1, hR2⟩ := c64Red_bounds E (F + 2 ^ 52)
  rw [hA] at hlo hhi ⊢
  obtain ⟨R, hR⟩ : ∃ R, c64Red E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  rw [hR] at hlo hhi hR1 hR2 ⊢
  unfold gAccZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ (xb := ax) (e := E) (mant := F) (abs_word X) (Nat.mod_lt _ (by positivity))
      he he') (fun vs hv => hax.mono (by ext_tac)) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  have hJ : (BitVec.ofNat 64 R.1).toNat = R.1 :=
    by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine Spec.gen_step (gKer_spec ρ₀ (J := BitVec.ofNat 64 R.1) (neg := R.2.1) (by omega) hf7)
    (fun vs hv => ⟨hj.mono hv, hbit.mono hv, hf.mono hv, by rw [lval_mono hf hv, hfv]; exact hR2⟩)
    fun k vs5 e5 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, lval_mono hf (by ext_tac), hfv] at hkv hks
  refine Spec.emit_step
    (w := if ((c64Ker R.1 R.2.1 R.2.2).2 ^^ decide (X.toNat / 2 ^ 63 = 1)) then 1 else 0)
    (fun vs hv => by rw [sem_xor (hks.mono hv) (hsx.mono (by ext_tac)), sign_xor])
    fun s vs6 e6 hs => ?_
  exact Spec.last (gOutZ_spec ρ₀ hk8 hlo hhi)
    (fun vs hv => ⟨hk.mono (by ext_tac), by rw [lval_mono hk (by ext_tac), hkv], hs.mono hv⟩)
    fun _ _ _ h => h

/-- The accurate path of `sin_in` on the input word `inp 0`. -/
def gAccZX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccZ x

/-- The accurate path of `sin_in` as MathriIR, on the word on top of the context. -/
def accZIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccZX 0).1 (gAccZX 0).2

/-- **The accurate path of `sin_in` in MathriIR** (axiom `Mathri.TMD.sin_in_tmd`): with the word
of a finite `x`, `|x| ≥ 2^-26`, whose magnitude is no exception, on top of the context, the chain
evaluates to a strict truncation of `sin x`. -/
theorem accZIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.sinInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    TruncOK ((accZIR Γ).evalP pool ρ) (Real.sin (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hN1, hN2, htr⟩ := c64_accZ_word hx hlo hne
  rw [← hX] at he he' hN1 hN2 htr
  have hS : Spec ρ (gAccZX) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64BitsZ (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          ((c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2 ^^
            decide (X.toNat / 2 ^ 63 = 1))))) := by
    unfold gAccZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccZ_spec ρ he he' hN1 hN2) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accZIR
  generalize hG : gAccZX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (Real.sin (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (c64BitsZ_lt hN1 hN2 _)]
  exact htr

end Mathri.Sin
