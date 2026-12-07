/-
The accurate path of the correctly rounded binary64 `exp2` as one straight-line word program
(`gAcc`): from the word `w` of `x` in the domain of the accurate path, it computes the word
`a64Acc D w`. It runs the reduction (`gRed`), the kernel (`gKer`) and the output (`gOut`), and is
printed as the cold C function `exp2_accurate` (`accCall`).
-/
import Mathri.Exp2.F64.CR.LinKernel
import Mathri.Exp2.F64.CR.LinOut
import Mathri.Exp2.F64.Fn

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin FloatLib.Floats

/-- The accurate path, from the word `xb` of `x`. -/
def gAcc (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let o ← gRed xb
  let R ← gKer D o.1 o.2.1
  gOut R o.2.2

/-- **The accurate path as a word program**: for `x` in the domain, `gAcc` computes `a64Acc D w`. -/
theorem gAcc_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {D : A64Data} (hD : A64LinOK D = true) {xb : ℕ}
    {W : BitVec 64} (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hie : 973 ≤ (a64Ker D W.toNat).2) (hie' : (a64Ker D W.toNat).2 ≤ 3071) :
    Spec ρ₀ (gAcc D xb) (fun vs => Has vs xb W)
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64Acc D W.toNat)) ∧ a64Acc D W.toNat < 2 ^ 64) := by
  have hie2 : 973 ≤ a64Red W.toNat / 2 ^ 128 := hie
  have hie2' : a64Red W.toNat / 2 ^ 128 ≤ 3071 := hie'
  have hA : a64Acc D W.toNat =
      a64Out (a64R D (a64Red W.toNat / 2 ^ 122 % 64) (a64Red W.toNat % 2 ^ 122)) (a64Red W.toNat / 2 ^ 128) :=
    rfl
  rw [hA]
  unfold gAcc
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hE hE') (fun vs hv => hx.mono hv)
    fun o vs1 e1 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs2 e2 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e2, hU3] at hR3
  refine Spec.last (gOut_spec ρ₀ hR2 hie2 hie2')
    (fun vs hv => ⟨Limbs.mono hR1 hv, by rw [lval_mono hR1 hv]; exact hR4, hie0.mono (by ext_tac)⟩)
    fun r vs hv h => ?_
  rw [lval_mono hR1 hv, hR3] at h
  exact h

/-- The accurate path on the input word `inp 0`. -/
def gAccX (D : A64Data) : Gen ℕ := do
  let x ← Gen.emit (.inp 0)
  gAcc D x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIR (D : A64Data) (Γ : List Ty) : Exp Γ .f64 :=
  compile (fun Γ' m => .ofBits64 (ref Γ' m (gAccX D 0).2)) Γ 0 (gAccX D 0).1

/-- **The accurate path in MathriIR**: with the word `w` of `x` in the domain on top of the context,
the chain evaluates to the binary64 of word `a64Acc D w`. -/
theorem accIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : A64Data} (hD : A64LinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64} (hw : ρ.word 0 = W)
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hie : 973 ≤ (a64Ker D W.toNat).2) (hie' : (a64Ker D W.toNat).2 ≤ 3071) :
    (accIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (a64Acc D W.toNat) := by
  have hS : Spec ρ (gAccX D) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64Acc D W.toNat)) ∧ a64Acc D W.toNat < 2 ^ 64) := by
    unfold gAccX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAcc_spec ρ hD hE hE' hie hie') (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accIR
  generalize hG : gAccX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  refine compile_spec pool ρ (fun Γ' m => .ofBits64 (ref Γ' m G.2))
    (· = ExecFloat.Binary.ofNatBits (a64Acc D W.toNat)) G.1 Γ 0 ρ [] (rel_nil ρ)
    fun Γ' m' ρ' hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [ref_eval pool hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- A call on the word on top of the context runs its body on that word alone. Stated for any body:
on `accIR` itself the kernel would unfold the whole program to check it. -/
theorem call_top (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} {t : Ty} (name : String) (h : Inline)
    (body : Exp [.u64] t) (w : BitVec 64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64]) name h body (.tcons (.var .zero) .tnil)).evalP pool (.cons w ρ) =
      body.evalP pool (.cons w .nil) := rfl

set_option compiler.extract_closed false in
/-- The accurate path as a cold C function on the word on top of the context. -/
def accCall (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp2_accurate" .cold (accIR D [.u64]) (.tcons (.var .zero) .tnil)

theorem accCall_ir (D : A64Data) :
    AccIR (accCall D) (fun w => (accCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)) := by
  intro Γ ρ w
  simp only [accCall, call_top]

theorem accCall_model {D : A64Data} (hD : A64LinOK D = true) (w : BitVec 64)
    (hE : 967 ≤ w.toNat / 2 ^ 52 % 2048) (hE' : w.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hie : 973 ≤ (a64Ker D w.toNat).2) (hie' : (a64Ker D w.toNat).2 ≤ 3071) :
    (accCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) =
      ExecFloat.Binary.ofNatBits (a64Acc D w.toNat) := by
  rw [accCall, call_top]
  exact accIR_eval _ hD _ (word_cons_zero .nil w) hE hE' hie hie'

end Mathri.Exp2
