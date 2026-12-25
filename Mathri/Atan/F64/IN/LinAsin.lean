/-
The accurate path of the binary64 `asin_in` as a straight-line word program (`gAsinIn`): `cr`'s
program (`Mathri.Atan.gAsin`) with the truncating output `gArcOutZ`, printed as the cold C function
`asin_accurate_in`. On every word `asin_in` passes it, it gives the word `asinAccIn D w`
(`asinAccInF_spec`).
-/
module

import Mathri.Atan.F64.CR.LinAsin
public import Mathri.Atan.F64.CR.LinPreSin
public import Mathri.Atan.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The accurate path of `asin_in`, from the word `xb` of `w`: `gAsin` with `gArcOutZ`. -/
def gAsinIn (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path of asin_in: asin x as V/2^190, truncated to binary64. r" <|
          Gen.noted "holds constants, whether |x| < 1/sqrt(2), the sign of x, and theta =" <|
          Gen.noted "asin|x| in that case, acos|x| otherwise." (gSinTh D xb)
  let P ⇐ Gen.noted "Above 1/sqrt(2): asin|x| = pi/2 - theta." (constLimbs D.PI2 7)
  let Vi ⇐ gSubSat r.1 P r.2.2.2
  let V ⇐ selLimbs r.2.1 r.2.2.2 Vi
  gArcOutZ r.1 (V.take 6) r.2.2.1

private theorem gAsinIn_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hP : ArcPreAsin D w) :
    Spec ρ₀ (gAsinIn D xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (asinAccIn D w))) := by
  unfold gAsinIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gSinTh_spec ρ₀ hD hw hP.1) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hc, hlt, hsg, hth⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7)
      (lt_of_lt_of_le (ArcLinOK.pi hD) (by norm_num))) (fun _ _ => trivial) fun P vs2 e2 hPI => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono hv, hth.mono (by ext_tac)⟩) fun Vi vs3 e3 hVi => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), hth.mono (by ext_tac), hVi.mono hv⟩) fun V vs4 e4 hV => ?_
  rw [sel01, show (if decide (w % 2 ^ 63 < wISq2N) then arcSinTheta D w else D.PI2 - arcSinTheta D w)
    = asinV D w by unfold asinV; by_cases h : w % 2 ^ 63 < wISq2N <;> simp only [h, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]] at hV
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hP.2.2 (by norm_num))
  refine Spec.last (gArcOutZ_spec ρ₀ (c := r.1) (arcS w) hP.2.1 hP.2.2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hsg.mono (by ext_tac)⟩) fun o vs _ h => ?_
  exact h

/-- The accurate path of `asin_in` on the input word `inp 0`. -/
def gAsinInX (D : ArcAccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAsinIn D x

/-- The accurate path of `asin_in` as MathriIR, on the word on top of the context. -/
def asinAccInIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAsinInX D 0).1 (gAsinInX D 0).2

private theorem asinAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAsin D w.toNat) :
    (asinAccInIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (asinAccIn D w.toNat) :=
  prog_eval pool ρ hw (arcOutZ_lt hP.2.1 hP.2.2 _) fun _ => gAsinIn_spec ρ hD w.isLt hP

/-- What the body of `asin_accurate_in` computes, as a function of the word. -/
def asinAccInF (D : ArcAccData) (w : BitVec 64) : Binary64 :=
  (asinAccInIR D [.u64]).evalP a64Pool (.cons w .nil)

/-- **The accurate path of `asin_in` as a program encloses `asin x`** (axiom
`Mathri.TMD.asin_in_tmd`), for `2^-26 ≤ |x| < 1`. -/
theorem asinAccInF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) (x : Binary64)
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (asinAccInF D (bits64 x)) ∧
      Encl (endsSF (asinAccInF D (bits64 x))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (asinAccInF D (bits64 x))))).1
        (endsSF (asinAccInF D (bits64 x))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (asinAccInF D (bits64 x))))).2
        (Real.arcsin (val x)) := by
  have h := asinAccInIR_eval a64Pool hL _ (word_cons_zero .nil (bits64 x))
    (by rw [sp64_bits]; exact arcPreAsin_of hI hx hlo hhi)
  obtain ⟨hlt, hf, he⟩ := asinAccIn_encl hI hx hlo hhi
  rw [asinAccInF, h, sp64_bits,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)]
  exact ⟨hf, he⟩

end Mathri.Atan
