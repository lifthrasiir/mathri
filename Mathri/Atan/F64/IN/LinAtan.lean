/-
The accurate path of the binary64 `atan_in` as a straight-line word program (`gAtanIn`): `cr`'s
program (`Mathri.Atan.gAtan`) with the truncating output `gArcOutZ`, printed as the cold C function
`atan_accurate_in`. On every word `atan_in` passes it, it gives the word `atanAccIn D w`
(`atanAccInF_spec`).
-/
module

public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.Atan.F64.CR.LinPre
public import Mathri.Atan.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The accurate path of `atan_in`, from the word `xb` of `w`: `gAtan` with `gArcOutZ`. -/
def gAtanIn (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of atan_in: atan|x| as V/2^190, truncated to binary64," <|
          Gen.noted "then the sign of x. For |x| <= 1 it is atan(|x|/1), else pi/2 -" <|
          Gen.noted "atan(1/|x|)." gCst
  let d ⇐ Gen.noted "Decode x: |x| as a word, exponent, significand and sign." (gDec c xb)
  let A ⇐ Gen.noted "A = |x| and XB = its significand, both in fixed point."
    (gA c d.2.1 d.2.2.2.1)
  let XB ⇐ gXB c d.2.2.1
  let c1213 ⇐ Gen.noted "YB = 2^(1213 - E), with E the exponent field: YB/XB = 1/|x|."
    (Gen.emit (.const (ow 1213)))
  let s2 ⇐ gSubW c c1213 d.2.1
  let YB ⇐ gPow2 c s2 6
  let FX ⇐ Gen.noted "\ninv: |x| > 1. theta = atan(Y/X) with (Y, X) = (A, 1) or (YB, XB)."
    (constLimbs aF 6)
  let cO ⇐ Gen.emit (.const (ow 0x3ff0000000000000))
  let inv ⇐ Gen.emit (.ltu cO d.1)
  let X ⇐ selLimbs inv XB FX
  let Y ⇐ selLimbs inv YB A
  let th ⇐ gTheta D X Y
  let P ⇐ Gen.noted "If inv, atan|x| = pi/2 - theta." (constLimbs D.PI2 7)
  let Vi ⇐ gSubSat c P th
  let V ⇐ selLimbs inv Vi th
  gArcOutZ c (V.take 6) d.2.2.2.2

/-- **The accurate path of `atan_in` as a word program.** -/
private theorem gAtanIn_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hP : ArcPreAtan D w) :
    Spec ρ₀ (gAtanIn D xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (atanAccIn D w))) := by
  unfold gAtanIn
  obtain ⟨hX1, hX2, hYX, hV⟩ := atan_xy D w
  set inv := decide (0x3ff0000000000000 < w % 2 ^ 63) with hinv
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨hix, hE, hM, hm, hsg⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun A vs3 e3 hA => ?_
  refine Spec.gen_step (gXB_spec ρ₀ (c := c) (arcM_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac)⟩) fun XB vs4 e4 hXB => ?_
  refine Spec.emit_step (w := ow 1213) (fun _ _ => rfl) fun c1213 vs5 e5 hc1213 => ?_
  have hE11 := arcE_lt w
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 1213) (B := arcE w) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc1213.mono hv, hE.mono (by ext_tac)⟩) fun s2 vs6 e6 hs2 => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 1213 - arcE w) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs2.mono hv⟩) fun YB vs7 e7 hYB => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := aF) (n := 6) (by norm_num [aF])) (fun _ _ => trivial)
    fun FX vs8 e8 hFX => ?_
  refine Spec.emit_step (w := ow 0x3ff0000000000000) (fun _ _ => rfl) fun cO vs9 e9 hcO => ?_
  have hix63 : w % 2 ^ 63 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if inv then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hcO.mono hv) (hix.mono (by ext_tac)), ow_ltu (by norm_num) hix63, hinv]
      (split_ifs <;> simp_all); omega) fun iv vs10 e10 hiv => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono hv, hXB.mono (by ext_tac), hFX.mono (by ext_tac)⟩) fun X vs11 e11 hX => ?_
  rw [sel01] at hX
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono (by ext_tac), hYB.mono (by ext_tac), hA.mono (by ext_tac)⟩) fun Y vs12 e12 hY => ?_
  rw [sel01] at hY
  refine Spec.gen_step (gTheta_spec ρ₀ hD hX1 hX2 hYX)
    (fun vs hv => ⟨hX.mono (by ext_tac), hY.mono hv⟩) fun th vs13 e13 hth => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7)
      (lt_of_lt_of_le (ArcLinOK.pi hD) (by norm_num))) (fun _ _ => trivial) fun P vs14 e14 hPI => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono hv, hth.mono (by ext_tac)⟩) fun Vi vs15 e15 hVi => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono (by ext_tac), hVi.mono hv, hth.mono (by ext_tac)⟩) fun V vs16 e16 hVv => ?_
  rw [sel01, ← hV] at hVv
  have hV6 := hVv.take 6 (by norm_num) (lt_of_lt_of_le hP.2 (by norm_num))
  refine Spec.last (gArcOutZ_spec ρ₀ (c := c) (arcS w) hP.1 hP.2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hsg.mono (by ext_tac)⟩) fun o vs _ h => ?_
  exact h

/-- The accurate path of `atan_in` on the input word `inp 0`. -/
def gAtanInX (D : ArcAccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAtanIn D x

/-- The accurate path of `atan_in` as MathriIR, on the word on top of the context. -/
def atanAccInIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAtanInX D 0).1 (gAtanInX D 0).2

private theorem atanAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAtan D w.toNat) :
    (atanAccInIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (atanAccIn D w.toNat) :=
  prog_eval pool ρ hw (arcOutZ_lt hP.1 hP.2 _) fun _ => gAtanIn_spec ρ hD w.isLt hP

/-- What the body of `atan_accurate_in` computes, as a function of the word. -/
def atanAccInF (D : ArcAccData) (w : BitVec 64) : Binary64 :=
  (atanAccInIR D [.u64]).evalP a64Pool (.cons w .nil)

/-- **The accurate path of `atan_in` as a program encloses `atan x`** (axiom
`Mathri.TMD.atan_in_tmd`), for `2^-27 ≤ |x| < 2^54`. -/
theorem atanAccInF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) (x : Binary64)
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 2 ^ 54) :
    Fin64 (atanAccInF D (bits64 x)) ∧
      Encl (endsSF (atanAccInF D (bits64 x))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (atanAccInF D (bits64 x))))).1
        (endsSF (atanAccInF D (bits64 x))
          (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (atanAccInF D (bits64 x))))).2
        (Real.arctan (val x)) := by
  have h := atanAccInIR_eval a64Pool hL _ (word_cons_zero .nil (bits64 x))
    (by rw [sp64_bits]; exact arcPreAtan_of hI hx hlo hhi)
  obtain ⟨hlt, hf, he⟩ := atanAccIn_encl hI hx hlo hhi
  rw [atanAccInF, h, sp64_bits,
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; exact hlt)]
  exact ⟨hf, he⟩

end Mathri.Atan
