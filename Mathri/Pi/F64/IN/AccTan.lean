/-
The accurate path of the binary64 `tanpi_in`: that of `mathri_tanpi_cr`
(`Mathri.Pi.F64.CR.AccTan`, the exact reduction, both integer kernels and their quotient,
`Mathri.Tan.gTanQG`) with the quotient truncated (`Mathri.Sin.gOutZ`) instead of rounded to
nearest.

The quotient is within `2^-122·|tan(πx)|` of `tan(πx)` (`Mathri.Tan.tan_comb`), and the strict
axiom `Mathri.TMD.tanpi_in_tmd` puts every binary64 farther than that from it: the truncation is a
strict truncation of `tan(πx)` (`Mathri.Sin.c64z_truncOKSh`). As the C function
`c64_tanpi_in_accurate` (`accZCallTP`).
-/
module

import Mathri.IR.LinInline
public import Mathri.Pi.F64.IN.Acc
public import Mathri.Tan.F64.CR.LinAcc
import Mathri.Tan.F64.CR.Acc
import Mathri.Tan.F64.IN.AccOut
import Mathri.Tan.F64.IN.LinAcc
import Mathri.Pi.F64.CR.AccTan

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.TMD FloatLib.Floats
  Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-! ## The truncated quotient -/

/-! ## The model and the word program -/

/-- The accurate path of `tanpi_in`, as a function of the word `w` of `x`. -/
def ppTanBitsZ (w : ℕ) : ℕ :=
  tanCoreG c64BitsZ (ppAcc false (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52))
    (ppAcc true (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52)) (decide (w / 2 ^ 63 = 1))

set_option maxHeartbeats 1000000 in
/-- **The accurate path of `tanpi_in` truncates** (axiom `Mathri.TMD.tanpi_in_tmd`): on a finite
`x` with `2^-60 ≤ |x| < 2^52` and `4|x|` not an integer, both kernel magnitudes lie in
`[2^162, 2^225)`, and the word `ppTanBitsZ w` is a strict truncation of `tan(πx)`. -/
private theorem ppTanZ_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt .tan |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let m := w % 2 ^ 52 + 2 ^ 52
    844 ≤ E ∧ E ≤ 1075 ∧ 2 ^ 162 ≤ (ppAcc false E m).1 ∧ (ppAcc false E m).1 < 2 ^ 225 ∧
      2 ^ 162 ≤ (ppAcc true E m).1 ∧ (ppAcc true E m).1 < 2 ^ 225 ∧ ppTanBitsZ w < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (ppTanBitsZ w) : Binary64) (pifR .tan (val x)) := by
  intro w E m
  obtain ⟨hE1, hE3, hA, hsgn⟩ := pp_word_abs hx hlo hhi
  obtain ⟨hsl, hcl⟩ := pp_lower hx hlo hne
  have hS := ppAcc_spec false (by omega) hE3 hA hsl
  have hC := ppAcc_spec true (by omega) hE3 hA hcl
  obtain ⟨hS1, hS2⟩ := acc_N_bounds hsl (Real.abs_sin_le_one _) hS
  obtain ⟨hC1, hC2⟩ := acc_N_bounds hcl (Real.abs_cos_le_one _) hC
  refine ⟨by omega, hE3, hS1, hS2, hC1, hC2, ?_⟩
  set s := Real.sin (Real.pi * |val x|)
  set c := Real.cos (Real.pi * |val x|)
  have hc0 : c ≠ 0 := fun h => by rw [h, abs_zero] at hcl; norm_num at hcl
  have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at hsl; norm_num at hsl
  have ht : pifR .tan (|val x|) = s / c := Real.tan_eq_sin_div_cos _
  have hfar := pi_in_far .tan hx hlo hhi hne
  have hB : pi64InB .tan (|val x|) = |pifR .tan (|val x|)| / 2 ^ 122 := rfl
  rw [hB, ← pifR_abs .tan (val x), ht] at hfar
  obtain ⟨hlt, htr⟩ := tanCoreZ_spec hS1 hS2 hC1 hC2 hS hC hc0 (div_ne_zero hs0 hc0) hfar
    (decide (w / 2 ^ 63 = 1))
  refine ⟨hlt, ?_⟩
  have e : (if decide (w / 2 ^ 63 = 1) then -1 else 1) * (s / c) = pifR .tan (val x) := by
    rw [← ht]
    show _ = Real.tan (Real.pi * val x)
    conv_rhs => rw [hsgn]
    by_cases h : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 <;>
      simp only [w, h, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, neg_one_mul,
        one_mul, Real.tan_neg, mul_neg, pifR]
  rw [← e]
  exact htr

/-- The accurate path of `tanpi_in`, from the word `xb` of `x`. -/
def gAccTPZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
    "Accurate path of tanpi_in: reduce |x| exactly, take the sine and the cosine and divide."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  gTanQG gOutZ ppBn ax sx

/-- **The accurate path of `tanpi_in` as a word program**: it computes `ppTanBitsZ X`. -/
private theorem gAccTPZ_spec (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 844 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 1075)
    (hS1 : 2 ^ 162 ≤ (ppAcc false (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hS2 : (ppAcc false (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (ppAcc true (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hC2 : (ppAcc true (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccTPZ xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64 (ppTanBitsZ X.toNat))) := by
  unfold gAccTPZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  have hK := tanKers_pp (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)
  have h := gTanQG_spec ρ₀ (out := gOutZ) (f := c64BitsZ) (fun hl hlo hhi => gOutZ_spec ρ₀ hl hlo hhi)
    c64BitsZ_ge ppBn (ax := ax) (sx := sx) (X := X) (abs_word X)
    (Nat.mod_lt _ (by positivity)) he (by omega) (by rw [hK]; exact hS1) (by rw [hK]; exact hS2)
    (by rw [hK]; exact hC1) (by rw [hK]; exact hC2)
  rw [hK] at h
  exact Spec.last h (fun vs hv => ⟨hax.mono (by ext_tac), hsx.mono hv⟩) fun _ _ _ h => h

/-- The accurate path of `tanpi_in` on the input word `inp 0`. -/
def gAccTPZX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccTPZ x

/-- The accurate path of `tanpi_in` as MathriIR, on the word on top of the context. -/
def accZIRTP (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccTPZX 0).1 (gAccTPZX 0).2

/-- **The accurate path of `tanpi_in` in MathriIR** (axiom `Mathri.TMD.tanpi_in_tmd`). -/
private theorem accZIRTP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt .tan |val x|) :
    TruncOK ((accZIRTP Γ).evalP pool ρ) (pifR .tan (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hS1, hS2, hC1, hC2, hlt, htr⟩ := ppTanZ_word hx hlo hhi hne
  rw [← hX] at he he' hS1 hS2 hC1 hC2 hlt htr
  have hS : Spec ρ gAccTPZX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (ppTanBitsZ X.toNat))) := by
    unfold gAccTPZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccTPZ_spec ρ he he' hS1 hS2 hC1 hC2) (fun vs hv => hxb.mono hv)
      fun _ _ _ h => h
  unfold accZIRTP
  generalize hG : gAccTPZX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => TruncOK r (pifR .tan (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact htr

set_option compiler.extract_closed false in
/-- The accurate path of `tanpi_in` as the C function `c64_tanpi_in_accurate`, on the word on top
of the context. -/
def accZCallTP (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_tanpi_in_accurate" .cold (accZIRTP [.u64]) (.tcons (v# 0) .tnil)

theorem accZCallTP_top (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (w : BitVec 64)
    (ρ : Env Γ) : (accZCallTP Γ).evalP pool (.cons w ρ) = (accZCallTP []).evalP pool (.cons w .nil) := by
  rw [accZCallTP, accZCallTP, call_top, call_top]

/-- **The accurate path of `tanpi_in` is a strict truncation of `tan(πx)`** (axiom
`Mathri.TMD.tanpi_in_tmd`): with the word of a finite `x`, `2^-60 ≤ |x| < 2^52`, `4|x|` not an
integer, on top of the context. -/
theorem accZCallTP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hne : ¬ pifExactPt .tan |val x|) :
    TruncOK ((accZCallTP Γ).evalP pool ρ) (pifR .tan (val x)) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accZCallTP, call_top]
      exact accZIRTP_eval pool _ ((word_cons_zero .nil w).trans hw) hx hlo hhi hne

end Mathri.Pi
