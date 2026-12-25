/-
The accurate path of the binary64 `exp2_in` as one straight-line word program (`gAccInG`): the
accurate path of `mathri_exp2_cr` (`Mathri.Exp2.gAccG`: a reduction `red`, `gSplit`, the kernel
`gKer`) with the output `gOutIn`, printed as a cold C function (`accInCallG`; `exp2_accurate_in`
for `exp2`).
-/
module

public import Mathri.Exp2.F64.IN.LinOut

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin FloatLib.Floats

/-- The accurate path of `_in`, from the word `xb` of `x`, after the reduction `red`. -/
def gAccInG (red : ℕ → Gen (List ℕ)) (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let Y ⇐ Gen.noted "Accurate path of _in on the bits of x: Y = (x + 2048) * 2^128, an integer"
    (red xb)
  let o ⇐ Gen.noted "Split Y: the low 122 bits U, the table index i0 = bits 122-127, the"
    (Gen.noted "exponent ie = Y >> 128"
      (gSplit Y))
  let R ⇐ Gen.noted "Kernel: R ~ (2^frac - 1) * 2^128 for the fraction part of Y / 2^128"
    (gKer D o.1 o.2.1)
  gOutIn R o.2.2

private theorem gAccInG_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {red : ℕ → Gen (List ℕ)} {D : A64Data}
    (hD : A64LinOK D = true) (hD' : A64DataOK D = true) {xb : ℕ} {W : BitVec 64} {YV : ℕ}
    (hred : RedOK red W YV) (hie : 973 ≤ YV / 2 ^ 128) (hie' : YV / 2 ^ 128 ≤ 3071) :
    Spec ρ₀ (gAccInG red D xb) (fun vs => Has vs xb W)
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64AccInY D YV))) := by
  have hYle : YV ≤ 2 ^ 140 := by
    have : YV < (YV / 2 ^ 128 + 1) * 2 ^ 128 := by
      have := Nat.lt_div_mul_add (a := YV) (show 0 < 2 ^ 128 by positivity); linarith
    have h2 : (YV / 2 ^ 128 + 1) * 2 ^ 128 ≤ 3072 * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
    norm_num at h2 ⊢; omega
  have hA : a64AccInY D YV = a64OutIn (a64R D (YV / 2 ^ 122 % 64) (YV % 2 ^ 122)) (YV / 2 ^ 128) := rfl
  have hR128 : a64R D (YV / 2 ^ 122 % 64) (YV % 2 ^ 122) < 2 ^ 128 := a64KerY_lt hD' YV
  rw [hA]
  unfold gAccInG
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (hred ρ₀ xb) (fun vs hv => hx.mono hv) fun Y vs1 _ hY => ?_
  refine Spec.gen_step (gSplit_spec ρ₀ Y hYle) (fun vs hv => ⟨Limbs.mono hY.1 hv, hY.2.1,
    by rw [lval_mono hY.1 hv]; exact hY.2.2⟩)
    fun o vs1 e1 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs2 e2 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e2, hU3] at hR3
  refine Spec.last (gOutIn_spec ρ₀ hR2 hie hie')
    (fun vs hv => ⟨Limbs.mono hR1 hv, by rw [lval_mono hR1 hv, hR3]; exact hR128, hie0.mono (by ext_tac)⟩)
    fun r vs hv h => ?_
  rw [lval_mono hR1 hv, hR3] at h
  exact h

/-- The accurate path of `_in` on the input word `inp 0`. -/
def gAccInXG (red : ℕ → Gen (List ℕ)) (D : A64Data) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccInG red D x

/-- The accurate path of `_in` as MathriIR, on the word on top of the context. -/
def accInIRG (red : ℕ → Gen (List ℕ)) (D : A64Data) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccInXG red D 0).1 (gAccInXG red D 0).2

private theorem accInIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {red : ℕ → Gen (List ℕ)} {D : A64Data}
    (hD : A64LinOK D = true) (hD' : A64DataOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64}
    (hw : ρ.word 0 = W) {YV : ℕ} (hred : RedOK red W YV) (hie : 973 ≤ YV / 2 ^ 128)
    (hie' : YV / 2 ^ 128 ≤ 3071) :
    (accInIRG red D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (a64AccInY D YV % 2 ^ 64) := by
  have hS : Spec ρ (gAccInXG red D) (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64AccInY D YV))) := by
    unfold gAccInXG
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccInG_spec ρ hD hD' hred hie hie') (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold accInIRG
  generalize hG : gAccInXG red D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (a64AccInY D YV % 2 ^ 64))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat]

set_option compiler.extract_closed false in
/-- The accurate path of `_in` as a cold C function `name` on the word on top of the context. -/
def accInCallG (name : String) (red : ℕ → Gen (List ℕ)) (D : A64Data) (Γ : List Ty) :
    Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) name .cold (accInIRG red D [.u64]) (.tcons (v# 0) .tnil)

theorem accInCallG_ir (name : String) (red : ℕ → Gen (List ℕ)) (D : A64Data) :
    AccIR (accInCallG name red D)
      (fun w => (accInCallG name red D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)) := by
  intro Γ ρ w
  simp only [accInCallG, call_top]

theorem accInCallG_model (name : String) {red : ℕ → Gen (List ℕ)} {D : A64Data}
    (hD : A64LinOK D = true) (hD' : A64DataOK D = true) (w : BitVec 64) {YV : ℕ}
    (hred : RedOK red w YV) (hie : 973 ≤ YV / 2 ^ 128) (hie' : YV / 2 ^ 128 ≤ 3071) :
    (accInCallG name red D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) =
      ExecFloat.Binary.ofNatBits (a64AccInY D YV % 2 ^ 64) := by
  rw [accInCallG, call_top]
  exact accInIRG_eval _ hD hD' _ (word_cons_zero .nil w) hred hie hie'

/-- The accurate path of `exp2_in` as a cold C function. -/
abbrev accInCall (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  accInCallG "exp2_accurate_in" gRedY D

theorem accInCall_ir (D : A64Data) :
    AccIR (accInCall D)
      (fun w => (accInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)) :=
  accInCallG_ir _ _ D

theorem accInCall_model {D : A64Data} (hD : A64LinOK D = true) (hD' : A64DataOK D = true)
    (w : BitVec 64) (hE : 967 ≤ w.toNat / 2 ^ 52 % 2048) (hE' : w.toNat / 2 ^ 52 % 2048 ≤ 1033)
    (hie : 973 ≤ (a64Ker D w.toNat).2) (hie' : (a64Ker D w.toNat).2 ≤ 3071) :
    (accInCall D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) =
      ExecFloat.Binary.ofNatBits (a64AccIn D w.toNat % 2 ^ 64) :=
  accInCallG_model _ hD hD' w (fun ρ₀ _ => gRedY_spec ρ₀ hE hE') hie hie'

end Mathri.Exp2
