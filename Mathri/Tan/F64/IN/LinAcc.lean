/-
The accurate path of the binary64 `tan_in` as one straight-line word program (`gAccTZ`): the
quotient of `mathri_tan_cr`'s accurate path (`Mathri.Tan.gTanQG`) with the output truncated
(`Mathri.Sin.gOutZ`) instead of rounded to nearest, and without its exception. From the word of a
finite `x` with `|x| ≥ 2^-27` whose magnitude is no exception of `Mathri.TMD.tan_in_tmd`, it
computes a strict truncation of `tan x` (`accTZIR_eval`).
-/
module

public import Mathri.Tan.F64.IN.AccOut
public import Mathri.Sin.F64.IN.LinAcc
import Mathri.Tan.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Sin.F64.CR.AccTableData Mathri.Cos Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The exponent field of `c64BitsZ N s` is at least `log2 N`. -/
theorem c64BitsZ_ge (N : ℕ) (s : Bool) : N.log2 * 2 ^ 52 ≤ c64BitsZ N s := by
  unfold c64BitsZ
  calc N.log2 * 2 ^ 52 ≤ (N.log2 + 798) * 2 ^ 52 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ ≤ (if s then 2 ^ 63 else 0) + (N.log2 + 798) * 2 ^ 52 := Nat.le_add_left _ _
    _ ≤ _ := Nat.le_add_right _ _

/-- The accurate path of `tan_in`, from the word `xb` of `x`. -/
def gAccTZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of the interval tan: split x into ax and the sign sx,"
    (Gen.noted "then truncate the quotient sin/cos toward zero." <|
      Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  gTanQG gOutZ c64Bn ax sx

/-- **The accurate path of `tan_in` as a word program**: from the word `X` with exponent field in
`[996, 2046]` and both kernel magnitudes in `[2^162, 2^225)`, `gAccTZ` computes the truncated
core `tanCoreG c64BitsZ` with the sign of `X`. -/
private theorem gAccTZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 996 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 2046)
    (hS1 : 2 ^ 162 ≤ (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hS2 : (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hC2 : (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccTZ xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanCoreG c64BitsZ
        (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52))
        (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52))
        (decide (X.toNat / 2 ^ 63 = 1))))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  generalize hSd : c64Acc E (F + 2 ^ 52) = S at hS1 hS2 ⊢
  generalize hCd : c64AccC E (F + 2 ^ 52) = C at hC1 hC2 ⊢
  have hK : tanKers c64Bn E (F + 2 ^ 52) = (S, C) := by rw [← hSd, ← hCd]; rfl
  unfold gAccTZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  have h := gTanQG_spec ρ₀ (out := gOutZ) (f := c64BitsZ) (fun hl hlo hhi => gOutZ_spec ρ₀ hl hlo hhi)
    c64BitsZ_ge c64Bn (ax := ax) (sx := sx) (E := E) (F := F) (X := X)
    (abs_word X) (Nat.mod_lt _ (by positivity)) (by omega) he'
    (by rw [hK]; exact hS1) (by rw [hK]; exact hS2) (by rw [hK]; exact hC1) (by rw [hK]; exact hC2)
  rw [hK] at h
  exact Spec.last h (fun vs hv => ⟨hax.mono (by ext_tac), hsx.mono hv⟩) fun _ _ _ h => h

/-- The accurate path of `tan_in` on the input word `inp 0`. -/
def gAccTZX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccTZ x

/-- The accurate path of `tan_in` as MathriIR, on the word on top of the context. -/
def accTZIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccTZX 0).1 (gAccTZX 0).2

/-- **The accurate path of `tan_in` in MathriIR** (axiom `Mathri.TMD.tan_in_tmd`): with the word of
a finite `x`, `|x| ≥ 2^-27`, whose magnitude is no exception, on top of the context, the chain
evaluates to a strict truncation of `tan x`. -/
theorem accTZIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.tanInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    TruncOK ((accTZIR Γ).evalP pool ρ) (Real.tan (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hS1, hS2, hC1, hC2⟩ := tanAcc_bounds hx hlo
  obtain ⟨hlt, htr⟩ := tanAccZ_word hx hlo hne
  rw [← hX] at he he' hS1 hS2 hC1 hC2 hlt htr
  have hS : Spec ρ gAccTZX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanCoreG c64BitsZ
        (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52))
        (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52))
        (decide (X.toNat / 2 ^ 63 = 1))))) := by
    unfold gAccTZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccTZ_spec ρ he he' hS1 hS2 hC1 hC2) (fun vs hv => hxb.mono hv)
      fun _ _ _ h => h
  unfold accTZIR
  generalize hG : gAccTZX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (Real.tan (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact htr

end Mathri.Tan
