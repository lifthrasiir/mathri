/-
The accurate paths of the correctly rounded binary64 `asinpi` and `acospi` as straight-line word
programs (`gAsinpi`, `gAcospi`): `asin`'s and `acos`'s accurate paths (`Mathri.Atan.gAsin`,
`Mathri.Atan.gAcos`) up to `V ≈ asin x·2^190` or `acos x·2^190`, then
`N = ⌊V·IP/2^158⌋ ≈ (V/π)·2^34` (`IP = ⌊2^192/π⌋`) rounded by `gFixOut`, or truncated by `gOutZ`
(`z`); proved to compute the words `asinpiAccG z D w` and `acospiAccG z D w`, and as MathriIR
(`asinpiAccIR`, `acospiAccIR`).
-/
module

public import Mathri.Atan.F64.CR.LinSin
public import Mathri.Atan.F64.CR.LinAsin
public import Mathri.Atanpi.F64.LinTiny
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.F64.FixOut
import Mathri.Log2.F64.IN.AccOut
import Mathri.IR.LinInline

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊V·IP/2^158⌋` for `asin`'s `V`: the scaled `asin|x|/π`. -/
def asinpiN (D : ArcAccData) (w : ℕ) : ℕ := asinV D w * tpIP / 2 ^ 158

/-- `⌊V·IP/2^158⌋` for `acos`'s `V`: the scaled `acos x/π`. -/
def acospiN (D : ArcAccData) (w : ℕ) : ℕ := acosV D w * tpIP / 2 ^ 158

/-- The word of the accurate path of `asinpi`: rounded to nearest, or truncated (`z`). -/
def asinpiAccG (z : Bool) (D : ArcAccData) (w : ℕ) : ℕ :=
  if z then Mathri.Log2.c64BitsZ (asinpiN D w) (arcS w) else Mathri.F64.c64Bits (asinpiN D w) (arcS w)

/-- The word of the accurate path of `acospi`: rounded to nearest, or truncated (`z`). -/
def acospiAccG (z : Bool) (D : ArcAccData) (w : ℕ) : ℕ :=
  if z then Mathri.Log2.c64BitsZ (acospiN D w) false else Mathri.F64.c64Bits (acospiN D w) false

/-- **What the word program of `asinpi` needs of `w`.** -/
def ArcPreAsinpi (D : ArcAccData) (w : ℕ) : Prop :=
  ArcPreSin D w ∧ asinV D w < 2 ^ 192 ∧ 2 ^ 162 ≤ asinpiN D w

/-- **What the word program of `acospi` needs of `w`.** -/
def ArcPreAcospi (D : ArcAccData) (w : ℕ) : Prop :=
  ArcPreSin D w ∧ acosV D w < 2 ^ 192 ∧ 2 ^ 162 ≤ acospiN D w

theorem mulIP_lt {V : ℕ} (h : V < 2 ^ 192) : V * tpIP / 2 ^ 158 < 2 ^ 225 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc V * tpIP < 2 ^ 192 * 2 ^ 191 := Nat.mul_lt_mul_of_lt_of_le h tpIP_lt.le (by positivity)
    _ = 2 ^ 225 * 2 ^ 158 := by norm_num

theorem accG_lt {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s z : Bool) :
    (if z then Mathri.Log2.c64BitsZ N s else Mathri.F64.c64Bits N s) < 2 ^ 64 := by
  cases z
  · exact Mathri.F64.c64Bits_lt hlo hhi s
  · have := (Mathri.Log2.c64BitsZ_spec (k := 0) hlo hhi s (by norm_num)).1
    simpa using this

/-- The output of either path: `N` rounded or truncated, with the sign word `sg`. -/
def gPiOut (Nl : List ℕ) (sg : ℕ) (z : Bool) : Gen ℕ :=
  if z then Mathri.Log2.gOutZ Nl sg else Mathri.F64.gFixOut Nl sg

theorem gPiOut_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {sg N : ℕ} {sb : Bool} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (z : Bool) :
    Spec ρ₀ (gPiOut Nl sg z) (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs sg (if sb then 1 else 0))
      (fun o vs => Has vs o (BitVec.ofNat 64
        (if z then Mathri.Log2.c64BitsZ N sb else Mathri.F64.c64Bits N sb))) := by
  cases z
  · exact Mathri.F64.gFixOut_spec ρ₀ hl hlo hhi
  · exact Mathri.Log2.gOutZ_spec ρ₀ hl hlo hhi

/-! ## `asinpi` -/

/-- The accurate path of `asinpi`, from the word `xb` of `w`. -/
def gAsinpi (D : ArcAccData) (xb : ℕ) (z : Bool) : Gen ℕ := do
  let r ⇐
    Gen.noted "\nAccurate path of asinpi: th = asin|x|, or pi/2 - asin|x| if |x| >= sqrt(1/2)."
    (gSinTh D xb)
  let P ⇐ Gen.noted "V ~= asin|x| * 2^190: th, or pi/2 - th."
    (constLimbs D.PI2 7)
  let Vi ⇐ gSubSat r.1 P r.2.2.2
  let V ⇐ selLimbs r.2.1 r.2.2.2 Vi
  let IP ⇐
    Gen.noted "\nN = floor(V*IP/2^158) ~= asin|x|/pi * 2^224, IP = floor(2^192/pi); then round."
    (constLimbs tpIP 6)
  let N ⇐ gMulShr r.1 (V.take 6) IP 4 30 8
  gPiOut N r.2.2.1 z

theorem gAsinpi_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : ArcPreAsinpi D w) (z : Bool) :
    Spec ρ₀ (gAsinpi D xb z) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (asinpiAccG z D w))) := by
  unfold gAsinpi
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
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hP.2.1 (by norm_num))
  refine Spec.gen_step (gConst_spec ρ₀ (c := tpIP) (n := 6) (lt_of_lt_of_le tpIP_lt (by norm_num)))
    (fun _ _ => trivial) fun IP vs5 e5 hIP => ?_
  have hNl := mulIP_lt hP.2.1
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := r.1) (by norm_num) 4 (r := 30) (by norm_num) 8
      (by show asinV D w * tpIP / 2 ^ (32 * 4 + 30) < 2 ^ (32 * 8)
          exact lt_of_lt_of_le hNl (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono (by ext_tac), hIP.mono hv⟩) fun N vs6 e6 hN => ?_
  exact Spec.last (gPiOut_spec ρ₀ (sb := arcS w) hN.2.1 hP.2.2 hNl z)
    (fun vs hv => ⟨Limbs.mono hN.1 hv, by rw [lval_mono hN.1 hv, hN.2.2]; rfl,
      hsg.mono (by ext_tac)⟩) fun o vs _ h => h

/-! ## `acospi` -/

/-- The accurate path of `acospi`, from the word `xb` of `w`. -/
def gAcospi (D : ArcAccData) (xb : ℕ) (z : Bool) : Gen ℕ := do
  let r ⇐ Gen.noted "\nAccurate path of acospi: th = asin|x|, or acos|x| if |x| >= sqrt(1/2)."
    (gSinTh D xb)
  let c := r.1
  let P ⇐ Gen.noted "acos x: for |x| < sqrt(1/2), pi/2 -+ th; else th, or pi - th for x < 0."
    (constLimbs D.PI2 7)
  let P2 ⇐ constLimbs (2 * D.PI2) 7
  let a ⇐ gAdd c P r.2.2.2
  let b ⇐ gSubSat c P2 r.2.2.2
  let d ⇐ gSubSat c P r.2.2.2
  let ng ⇐ selLimbs r.2.1 a (b ++ [c.2.2])
  let ps ⇐ selLimbs r.2.1 (d ++ [c.2.2]) (r.2.2.2 ++ [c.2.2])
  let V ⇐ selLimbs r.2.2.1 ng ps
  let IP ⇐
    Gen.noted "\nN = floor(V*IP/2^158) ~= acos x/pi * 2^224, IP = floor(2^192/pi); then round."
    (constLimbs tpIP 6)
  let N ⇐ gMulShr c (V.take 6) IP 4 30 8
  gPiOut N c.2.2 z

theorem gAcospi_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : ArcPreAcospi D w) (z : Bool) :
    Spec ρ₀ (gAcospi D xb z) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (acospiAccG z D w))) := by
  unfold gAcospi
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gSinTh_spec ρ₀ hD hw hP.1) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hc, hlt, hsg, hth⟩ => ?_
  have hpi := ArcLinOK.pi hD
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7) (lt_of_lt_of_le hpi (by norm_num)))
    (fun _ _ => trivial) fun P vs2 e2 hPI => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * D.PI2) (n := 7) (by norm_num at hpi ⊢; omega))
    (fun _ _ => trivial) fun P2 vs3 e3 hP2 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun a vs4 e4 ha => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP2.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun b vs5 e5 hb => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := r.1))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun d vs6 e6 hd => ?_
  have hz := hc.2.2.mono (show Ext vs1 vs6 by ext_tac)
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), ha.mono (by ext_tac), ((hb.mono (by ext_tac)).pad hz 1).mono hv⟩)
    fun ng vs7 e7 hng => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.1))
    (fun vs hv => ⟨hlt.mono (by ext_tac), (hd.pad hz 1).mono (by ext_tac),
      ((hth.mono (by ext_tac)).pad hz 1).mono (by ext_tac)⟩) fun ps vs8 e8 hps => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := r.2.2.1))
    (fun vs hv => ⟨hsg.mono (by ext_tac), hng.mono (by ext_tac), hps.mono hv⟩) fun V vs9 e9 hV => ?_
  rw [sel01, sel01, sel01'] at hV
  rw [show (if arcS w then (if decide (w % 2 ^ 63 < wISq2N) then D.PI2 + arcSinTheta D w
      else 2 * D.PI2 - arcSinTheta D w) else (if decide (w % 2 ^ 63 < wISq2N) then
      D.PI2 - arcSinTheta D w else arcSinTheta D w)) = acosV D w by
    unfold acosV; by_cases h : w % 2 ^ 63 < wISq2N <;> simp only [h, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]] at hV
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hP.2.1 (by norm_num))
  refine Spec.gen_step (gConst_spec ρ₀ (c := tpIP) (n := 6) (lt_of_lt_of_le tpIP_lt (by norm_num)))
    (fun _ _ => trivial) fun IP vs10 e10 hIP => ?_
  have hNl := mulIP_lt hP.2.1
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := r.1) (by norm_num) 4 (r := 30) (by norm_num) 8
      (by show acosV D w * tpIP / 2 ^ (32 * 4 + 30) < 2 ^ (32 * 8)
          exact lt_of_lt_of_le hNl (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono (by ext_tac), hIP.mono hv⟩) fun N vs11 e11 hN => ?_
  exact Spec.last (gPiOut_spec ρ₀ (sb := false) hN.2.1 hP.2.2 hNl z)
    (fun vs hv => ⟨Limbs.mono hN.1 hv, by rw [lval_mono hN.1 hv, hN.2.2]; rfl,
      hc.2.2.mono (by ext_tac)⟩) fun o vs _ h => h

/-! ## MathriIR -/

/-- The accurate path of `asinpi` on the input word `inp 0`. -/
def gAsinpiX (D : ArcAccData) (z : Bool) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAsinpi D x z

/-- The accurate path of `acospi` on the input word `inp 0`. -/
def gAcospiX (D : ArcAccData) (z : Bool) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAcospi D x z

/-- The accurate path of `asinpi` as MathriIR, on the word on top of the context. -/
def asinpiAccIR (D : ArcAccData) (Γ : List Ty) (z : Bool) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAsinpiX D z 0).1 (gAsinpiX D z 0).2

/-- The accurate path of `acospi` as MathriIR, on the word on top of the context. -/
def acospiAccIR (D : ArcAccData) (Γ : List Ty) (z : Bool) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAcospiX D z 0).1 (gAcospiX D z 0).2

/-- **The accurate path of `asinpi` in MathriIR.** -/
theorem asinpiAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAsinpi D w.toNat)
    (z : Bool) :
    (asinpiAccIR D Γ z).evalP pool ρ = ExecFloat.Binary.ofNatBits (asinpiAccG z D w.toNat) :=
  prog_eval pool ρ hw (accG_lt hP.2.2 (mulIP_lt hP.2.1) _ z) fun _ => gAsinpi_spec ρ hD w.isLt hP z

/-- **The accurate path of `acospi` in MathriIR.** -/
theorem acospiAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAcospi D w.toNat)
    (z : Bool) :
    (acospiAccIR D Γ z).evalP pool ρ = ExecFloat.Binary.ofNatBits (acospiAccG z D w.toNat) :=
  prog_eval pool ρ hw (accG_lt hP.2.2 (mulIP_lt hP.2.1) _ z) fun _ => gAcospi_spec ρ hD w.isLt hP z

end Mathri.Atanpi
