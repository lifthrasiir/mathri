/-
The accurate path of the binary64 `cos_in` as one straight-line word program (`gAccCZ`): that of
`mathri_cos_cr` (`Mathri.Cos.F64.CR.Acc`) with the output truncated (`Mathri.Sin.gOutZ`). From the
word of a finite `x` with `|x| ≥ 2^-27` whose magnitude is no exception of
`Mathri.TMD.cos_in_tmd`, it computes a strict truncation of `cos x` (`accCZIR_eval`).
-/
module

import Mathri.Cos.F64.CR.Acc
public import Mathri.Cos.F64.IN.TMD
public import Mathri.Sin.F64.IN.LinAcc
import Mathri.F64.Abs
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.PHR

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The strict axiom for either sign**: for a finite `x` with `|x| ≥ 2^-27` whose magnitude is
no exception, no binary64 lies within `2^-124·|cos x|` of `|cos x|`. -/
private theorem cos_in_far {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.cosInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    ∀ w : Binary64, Fin64 w → |Real.cos (val x)| / 2 ^ 124 < abs (val w - |Real.cos (val x)|) := by
  have fa := abs_fin hx
  have va := val_abs hx
  have ba : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := toNatBits_abs64 x
  have hax := Mathri.TMD.cos_in_tmd.1 (ExecFloat.Binary.abs x) fa (by rw [va]; exact hlo)
    (fun h hh => by rw [ba]; exact hne h hh)
  have key : ∀ y : Binary64, Fin64 y →
      |Real.cos (val x)| / 2 ^ 124 < |val y - Real.cos (val x)| := fun y hy => by
    have := hax y hy
    unfold Mathri.TMD.cosInB at this
    rwa [va, Real.cos_abs] at this
  intro w hw
  rcases le_or_gt 0 (Real.cos (val x)) with hp | hn
  · have := key w hw
    rw [abs_of_nonneg hp] at this ⊢
    exact this
  · have := key (-w) (neg_fin hw)
    rw [abs_of_neg hn, val_neg hw] at this
    rw [abs_of_neg hn, show val w - -Real.cos (val x) = -(-val w - Real.cos (val x)) by ring, abs_neg]
    exact this

/-- **The accurate path of `cos_in`, from the word of `x`** (axiom `Mathri.TMD.cos_in_tmd`): on a
finite `x` with `|x| ≥ 2^-27` whose magnitude is no exception, the word `c64BitsZ N s` of
`(N, s) = c64AccC E (F + 2^52)` is a strict truncation of `cos x`; `N` lies in `[2^162, 2^225)`. -/
private theorem c64C_accZ_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.cosInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := c64AccC E (w % 2 ^ 52 + 2 ^ 52)
    996 ≤ E ∧ E ≤ 2046 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZ A.1 A.2) : Binary64) (Real.cos (val x)) := by
  intro w E A
  obtain ⟨hE996, hE2046, hX, -⟩ := acc_word_input hx hlo
  have hmlt : w % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  have hcl := d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  have hacc : |c64Val A - Real.cos (val x)| ≤ |Real.cos (val x)| / 2 ^ 126 := by
    have := c64AccC_spec hmlt hX (by rwa [Real.cos_abs])
    rwa [Real.cos_abs] at this
  obtain ⟨hN1, hN2⟩ := acc_N_bounds hcl (Real.abs_cos_le_one _) hacc
  refine ⟨hE996, hE2046, hN1, hN2, c64z_truncOK hN1 hN2 ?_ (cos_in_far hx hlo hne)⟩
  have hv : (if A.2 then -1 else 1) * ((A.1 : ℝ) / 2 ^ 224) = c64Val A := by
    unfold c64Val; cases A.2 <;> simp [neg_div]
  rw [hv]
  exact hacc

/-- The accurate path of `cos_in`, from the word `xb` of `x`. -/
def gAccCZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
      "Accurate path of cos(x), in integers: reduce |x|*128/pi = K + phi and take the sine \
          kernel at\nK + 64, since cos x = sin(x + pi/2). cos is even, so the path runs on |x|."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let o ⇐ Gen.noted
      "\nReduction: o is K (index), the sign of the remainder, and its magnitude in limbs"
    (gRed ax)
  let c64 ⇐ Gen.noted "\nj = (K + 64) mod 256, the table entry of the sine kernel"
    (Gen.emit (.const 64))
  let j1 ⇐ Gen.emit (.add o.1 c64)
  let c255 ⇐ Gen.emit (.const 255)
  let j ⇐ Gen.emit (.and j1 c255)
  let k ⇐ Gen.noted
      "\nKernel: sin at entry j plus the remainder, as a magnitude N (scaled by 2^224) and a \
          sign;\nthe result is then N/2^224 truncated"
    (gKer j o.2.1 o.2.2)
  gOutZ k.1 k.2

/-- **The accurate path of `cos_in` as a word program**: as `gAccC_spec`, the word `c64BitsZ N s`. -/
private theorem gAccCZ_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 996 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 2046)
    (hlo : 2 ^ 162 ≤ (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hhi : (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccCZ xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64BitsZ (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2))) := by
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  have hA : c64AccC E (F + 2 ^ 52) = c64Ker (((c64Red E (F + 2 ^ 52)).1 + 64) % 256)
    (c64Red E (F + 2 ^ 52)).2.1 (c64Red E (F + 2 ^ 52)).2.2 := rfl
  obtain ⟨hR1, hR2⟩ := c64Red_bounds E (F + 2 ^ 52)
  rw [hA] at hlo hhi ⊢
  obtain ⟨R, hR⟩ : ∃ R, c64Red E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  rw [hR] at hlo hhi hR1 hR2 ⊢
  unfold gAccCZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.gen_step (gRed_spec ρ₀ (xb := ax) (e := E) (mant := F) (abs_word X) (Nat.mod_lt _ (by positivity))
      he he') (fun vs hv => hax.mono (by ext_tac)) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  refine Spec.emit_step (w := 64) (fun _ _ => rfl) fun c64 vs5 e5 hc64 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 R.1 + 64)
    (fun vs hv => sem_add (hj.mono (by ext_tac)) (hc64.mono hv)) fun j1 vs6 e6 hj1 => ?_
  refine Spec.emit_step (w := 255) (fun _ _ => rfl) fun c255 vs7 e7 hc255 => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 R.1 + 64) &&& 255)
    (fun vs hv => sem_and (hj1.mono (by ext_tac)) (hc255.mono hv)) fun jw vs8 e8 hjw => ?_
  have hJ : ((BitVec.ofNat 64 R.1 + 64) &&& 255 : BitVec 64).toNat = (R.1 + 64) % 256 := by
    rw [show (255 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      BitVec.toNat_add, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl]
    omega
  refine Spec.gen_step (gKer_spec ρ₀ (J := (BitVec.ofNat 64 R.1 + 64) &&& 255) (neg := R.2.1)
      (by rw [hJ]; omega) hf7)
    (fun vs hv => ⟨hjw.mono hv, hbit.mono (by ext_tac), hf.mono (by ext_tac),
      by rw [lval_mono hf (by ext_tac), hfv]; exact hR2⟩)
    fun k vs9 e9 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, lval_mono hf (by ext_tac), hfv] at hkv hks
  exact Spec.last (gOutZ_spec ρ₀ hk8 hlo hhi)
    (fun vs hv => ⟨hk.mono (by ext_tac), by rw [lval_mono hk (by ext_tac), hkv], hks.mono hv⟩)
    fun _ _ _ h => h

/-- The accurate path of `cos_in` on the input word `inp 0`. -/
def gAccCZX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccCZ x

/-- The accurate path of `cos_in` as MathriIR, on the word on top of the context. -/
def accCZIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccCZX 0).1 (gAccCZX 0).2

/-- **The accurate path of `cos_in` in MathriIR** (axiom `Mathri.TMD.cos_in_tmd`): with the word
of a finite `x`, `|x| ≥ 2^-27`, whose magnitude is no exception, on top of the context, the chain
evaluates to a strict truncation of `cos x`. -/
theorem accCZIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hne : ∀ h ∈ Mathri.TMD.cosInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    TruncOK ((accCZIR Γ).evalP pool ρ) (Real.cos (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hN1, hN2, htr⟩ := c64C_accZ_word hx hlo hne
  rw [← hX] at he he' hN1 hN2 htr
  have hS : Spec ρ (gAccCZX) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64
        (c64BitsZ (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1
          (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).2))) := by
    unfold gAccCZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccCZ_spec ρ he he' hN1 hN2) (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accCZIR
  generalize hG : gAccCZX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (Real.cos (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (c64BitsZ_lt hN1 hN2 _)]
  exact htr

end Mathri.Cos
