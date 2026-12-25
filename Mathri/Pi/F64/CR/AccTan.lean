/-
The accurate path of the correctly rounded binary64 `tanpi`: the exact reduction of `sinpi` and
`cospi` (`ppBn`, `Mathri.Pi.F64.CR.Acc`), then the kernels at `j` and `j + 64 mod 256`, the quotient
and its rounding of the binary64 `tan` (`Mathri.Tan.gTanQ`).

The kernels are within `2^-126` of `sin(π|x|)` and `cos(π|x|)` (`ppAcc_spec`), so the rounded
quotient is within `2^-122` of `tan(π|x|)` (`Mathri.Tan.tanCore_spec`), inside the `2^-120` of the
axiom `Mathri.TMD.tanpi_tmd`: it is `RN(tanpi x)`, with the sign of `x`. Unlike `tan`, no input
needs an exception.
-/
module

public import Mathri.IR.LinInline
public import Mathri.Pi.F64.CR.Acc
public import Mathri.Tan.F64.CR.LinAcc
public import Mathri.F64.Exact
import Mathri.Pi.F64.Red

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR Mathri.IR.Lin Mathri.TMD FloatLib.Floats
  Formats.BinaryInterchange Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-! ## The model -/

/-- The accurate path of `tanpi`, as a function of the word `w` of `x`. -/
def ppTanBits (w : ℕ) : ℕ :=
  tanCore (ppAcc false (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52))
    (ppAcc true (w / 2 ^ 52 % 2048) (w % 2 ^ 52 + 2 ^ 52)) (decide (w / 2 ^ 63 = 1))

/-- A rounding that agrees across `a ± B` agrees across `a ± b` for `b ≤ B`. -/
private theorem tmd_narrow {a B b : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B)
    (h : Model.roundAt fmt (a - B) = Model.roundAt fmt (a + B)) :
    Model.roundAt fmt (a - b) = Model.roundAt fmt (a + b) := by
  have hB : 0 ≤ B := hb.trans hbB
  rw [round_eq_of_tmd64 hB h (v := a - b)
      (by rw [show a - b - a = -b by ring, abs_neg, abs_of_nonneg hb]; exact hbB),
    round_eq_of_tmd64 hB h (v := a + b)
      (by rw [show a + b - a = b by ring, abs_of_nonneg hb]; exact hbB)]

/-- The axiom of `tanpi` at `|x|`. -/
private theorem tanpi_tmd_abs {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hns : ¬ pifSpecial .tan |val x|) :
    Model.roundAt fmt (pifR .tan (|val x|) - |pifR .tan (|val x|)| / 2 ^ 120) =
      Model.roundAt fmt (pifR .tan (|val x|) + |pifR .tan (|val x|)| / 2 ^ 120) := by
  rcases abs_choice (val x) with h | h <;> rw [h] at hlo hhi hns ⊢
  · exact tanpi_tmd x hx hlo hhi hns
  · have := tanpi_tmd (-x) (neg_fin hx) (by rw [val_neg hx]; exact hlo) (by rw [val_neg hx]; exact hhi)
      (by rw [val_neg hx]; exact hns)
    rwa [val_neg hx] at this

/-- `sin(π|x|)` and `cos(π|x|)` are at least `2^-61` off the multiples of `1/2`. -/
private theorem tanpi_lower {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hns : ¬ pifSpecial .tan |val x|) :
    1 / 2 ^ 61 ≤ |pifR (ppFnOf false) (|val x|)| ∧ 1 / 2 ^ 61 ≤ |pifR (ppFnOf true) (|val x|)| := by
  have hga : OnGrid |val x| := by
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact onGrid_val hx
    · rw [← val_neg hx]; exact onGrid_val (neg_fin hx)
  have hlo' : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| := by
    rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hlo
  exact ⟨sin_pi_lower64 hga hlo' (fun n h => hns ⟨2 * n, by rw [h]; push_cast; ring⟩),
    cos_pi_lower64 hga (abs_nonneg _) (fun n h => hns ⟨2 * n + 1, by rw [h]; push_cast; ring⟩)⟩

set_option maxHeartbeats 1000000 in
/-- **The accurate path of `tanpi` rounds right** (axiom `Mathri.TMD.tanpi_tmd`): on a finite `x`
with `2^-60 ≤ |x| < 2^52` and `2|x|` not an integer, both kernel magnitudes lie in
`[2^162, 2^225)`, and the word `ppTanBits w` is finite and is `RN(tan(πx))`. -/
private theorem ppTan_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 2 ^ 52) (hns : ¬ pifSpecial .tan |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let m := w % 2 ^ 52 + 2 ^ 52
    844 ≤ E ∧ E ≤ 1075 ∧ 2 ^ 162 ≤ (ppAcc false E m).1 ∧ (ppAcc false E m).1 < 2 ^ 225 ∧
      2 ^ 162 ≤ (ppAcc true E m).1 ∧ (ppAcc true E m).1 < 2 ^ 225 ∧ ppTanBits w < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (ppTanBits w) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (ppTanBits w) : Binary64) =
        Model.roundAt fmt (pifR .tan (val x)) := by
  intro w E m
  obtain ⟨hE1, hE3, hA, hsgn⟩ := pp_word_abs hx hlo hhi
  obtain ⟨hsl, hcl⟩ := tanpi_lower hx hlo hns
  have hS := ppAcc_spec false (by omega) hE3 hA hsl
  have hC := ppAcc_spec true (by omega) hE3 hA hcl
  obtain ⟨hS1, hS2⟩ := acc_N_bounds hsl (Real.abs_sin_le_one _) hS
  obtain ⟨hC1, hC2⟩ := acc_N_bounds hcl (Real.abs_cos_le_one _) hC
  refine ⟨by omega, hE3, hS1, hS2, hC1, hC2, ?_⟩
  set s := Real.sin (Real.pi * |val x|)
  set c := Real.cos (Real.pi * |val x|)
  have ht : pifR .tan (|val x|) = s / c := Real.tan_eq_sin_div_cos _
  have htmd := tanpi_tmd_abs hx hlo hhi hns
  rw [ht] at htmd
  have htmd' := tmd_narrow (a := s / c) (b := |s / c| / 2 ^ 122) (by positivity)
    (by gcongr <;> norm_num) htmd
  have hc0 : c ≠ 0 := fun h => by
    have : |pifR (ppFnOf true) (|val x|)| = |c| := rfl
    rw [this, h, abs_zero] at hcl; norm_num at hcl
  obtain ⟨hlt, hf, hv⟩ := tanCore_spec hS1 hS2 hC1 hC2 hS hC hc0 htmd' (decide (w / 2 ^ 63 = 1))
  refine ⟨hlt, hf, ?_⟩
  show val (ExecFloat.Binary.ofNatBits (tanCore (ppAcc false E m) (ppAcc true E m)
    (decide (w / 2 ^ 63 = 1))) : Binary64) = _
  rw [hv, ← round_sgn]
  congr 1
  have e : pifR (ppFnOf false) (|val x|) / pifR (ppFnOf true) (|val x|) =
      Real.tan (Real.pi * |val x|) := (Real.tan_eq_sin_div_cos _).symm
  rw [e]
  show _ = Real.tan (Real.pi * val x)
  conv_rhs => rw [hsgn]
  by_cases h : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 <;>
    simp only [w, h, ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, neg_one_mul,
      one_mul, Real.tan_neg, mul_neg]

/-! ## The word program -/

/-- The kernels of `tan` after the reduction by `ppBn` are those of `sinpi` and `cospi`. (By `rfl`,
the elaborator runs out of memory.) -/
theorem tanKers_pp (e m : ℕ) : tanKers ppBn e m = (ppAcc false e m, ppAcc true e m) := by
  unfold tanKers ppAcc
  simp only [Bool.false_eq_true, ite_false, ite_true]

/-- The accurate path of `tanpi`, from the word `xb` of `x`. -/
def gAccTP (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
    "Accurate path of tanpi: reduce |x| exactly, take the sine and the cosine and divide."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  gTanQ ppBn ax sx

/-- **The accurate path of `tanpi` as a word program**: from the word `X` with exponent field `E` in
`[844, 1075]` and both kernel magnitudes in `[2^162, 2^225)`, `gAccTP` computes `ppTanBits X`. -/
private theorem gAccTP_spec (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 844 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 1075)
    (hS1 : 2 ^ 162 ≤ (ppAcc false (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hS2 : (ppAcc false (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (ppAcc true (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hC2 : (ppAcc true (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccTP xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64 (ppTanBits X.toNat))) := by
  unfold gAccTP
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  have hK := tanKers_pp (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)
  exact Spec.last (gTanQ_spec ρ₀ ppBn (ax := ax) (sx := sx) (X := X) (abs_word X)
      (Nat.mod_lt _ (by positivity)) he (by omega) (by rw [hK]; exact hS1) (by rw [hK]; exact hS2)
      (by rw [hK]; exact hC1) (by rw [hK]; exact hC2))
    (fun vs hv => ⟨hax.mono (by ext_tac), hsx.mono hv⟩) fun _ _ _ h => by rw [hK] at h; exact h

/-- The accurate path of `tanpi` on the input word `inp 0`. -/
def gAccTPX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccTP x

/-- The accurate path of `tanpi` as MathriIR, on the word on top of the context. -/
def accIRTP (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccTPX 0).1 (gAccTPX 0).2

/-- **The accurate path of `tanpi` in MathriIR is `RN(tan(πx))`** (axiom `Mathri.TMD.tanpi_tmd`):
with the word of a finite `x`, `2^-60 ≤ |x| < 2^52`, `2|x|` not an integer, on top of the
context. -/
private theorem accIRTP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hns : ¬ pifSpecial .tan |val x|) :
    Fin64 ((accIRTP Γ).evalP pool ρ) ∧
      val ((accIRTP Γ).evalP pool ρ) = Model.roundAt fmt (pifR .tan (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hS1, hS2, hC1, hC2, hlt, hfin, hval⟩ := ppTan_word hx hlo hhi hns
  rw [← hX] at he he' hS1 hS2 hC1 hC2 hlt hfin hval
  have hS : Spec ρ gAccTPX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (ppTanBits X.toNat))) := by
    unfold gAccTPX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccTP_spec ρ he he' hS1 hS2 hC1 hC2) (fun vs hv => hxb.mono hv)
      fun _ _ _ h => h
  unfold accIRTP
  generalize hG : gAccTPX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => Fin64 r ∧ val r = Model.roundAt fmt (pifR .tan (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨hfin, hval⟩

set_option compiler.extract_closed false in
/-- The accurate path of `tanpi` as the C function `c64_tanpi_accurate`, on the word on top of the
context. -/
def accCallTP (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_tanpi_accurate" .cold (accIRTP [.u64]) (.tcons (v# 0) .tnil)

/-- **The accurate path of `tanpi` is `RN(tan(πx))`** (axiom `Mathri.TMD.tanpi_tmd`): with the word
of a finite `x`, `2^-60 ≤ |x| < 2^52`, `2|x|` not an integer, on top of the context. -/
theorem accCallTP_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 52) (hns : ¬ pifSpecial .tan |val x|) :
    Fin64 ((accCallTP Γ).evalP pool ρ) ∧
      val ((accCallTP Γ).evalP pool ρ) = Model.roundAt fmt (pifR .tan (val x)) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accCallTP, call_top]
      exact accIRTP_eval pool _ ((word_cons_zero .nil w).trans hw) hx hlo hhi hns

theorem accCallTP_top (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (w : BitVec 64)
    (ρ : Env Γ) : (accCallTP Γ).evalP pool (.cons w ρ) = (accCallTP []).evalP pool (.cons w .nil) := by
  rw [accCallTP, accCallTP, call_top, call_top]

end Mathri.Pi
