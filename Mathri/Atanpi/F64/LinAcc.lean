/-
The accurate path of the correctly rounded binary64 `atanpi` as one straight-line word program
(`gAtanpi`): `atan`'s accurate path (`Mathri.Atan.gAtan`) up to `V ≈ arctan|x|·2^190`, then
`N = ⌊V·IP/2^158⌋ ≈ (arctan|x|/π)·2^224` (`IP = ⌊2^192/π⌋`) rounded by `gFixOut`; proved to compute
the word `atanpiAcc D w` (`gAtanpi_spec`), and as MathriIR (`atanpiAccIR`).
-/
module

public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.Atanpi.F64.LinTiny
public import Mathri.Log2.F64.IN.LinOut

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.Atan FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊V·IP/2^158⌋`, the scaled `arctan|x|/π`. -/
def atanpiN (D : ArcAccData) (w : ℕ) : ℕ := atanV D w * tpIP / 2 ^ 158

/-- The word of the accurate path of `atanpi`. -/
def atanpiAcc (D : ArcAccData) (w : ℕ) : ℕ := Mathri.F64.c64Bits (atanpiN D w) (arcS w)

/-- The word of the accurate path of `atanpi_in`: `N/2^224` truncated. -/
def atanpiAccIn (D : ArcAccData) (w : ℕ) : ℕ := Mathri.Log2.c64BitsZ (atanpiN D w) (arcS w)

/-- The word of the accurate path, rounded to nearest (`z = false`) or truncated. -/
def atanpiAccG (z : Bool) (D : ArcAccData) (w : ℕ) : ℕ := if z then atanpiAccIn D w else atanpiAcc D w

/-- **What the word program of `atanpi` needs of `w`**: `V < 2^192`, `N ∈ [2^162, 2^225)`. -/
def ArcPreAtanpi (D : ArcAccData) (w : ℕ) : Prop :=
  atanV D w < 2 ^ 192 ∧ 2 ^ 162 ≤ atanpiN D w

theorem atanpiN_lt {D : ArcAccData} {w : ℕ} (h : atanV D w < 2 ^ 192) : atanpiN D w < 2 ^ 225 := by
  unfold atanpiN
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc atanV D w * tpIP < 2 ^ 192 * 2 ^ 191 := Nat.mul_lt_mul_of_lt_of_le h tpIP_lt.le (by positivity)
    _ = 2 ^ 225 * 2 ^ 158 := by norm_num

/-- The accurate path of `atanpi`, from the word `xb` of `w`: rounded to nearest, or truncated
(`z`) for `atanpi_in`. -/
def gAtanpi (D : ArcAccData) (xb : ℕ) (z : Bool := false) : Gen ℕ := do
  let c ⇐
    Gen.noted
      "\nAccurate path of atanpi, in integers: V ~= atan|x| * 2^190, N ~= atan|x|/pi * 2^224."
    (gCst)
  let d ⇐ gDec c xb
  let A ⇐ Gen.noted "atan|x| = theta(Y/X), Y/X = |x|; for |x| > 1 pi/2 - theta(1/|x|) (inv)."
    (gA c d.2.1 d.2.2.2.1)
  let XB ⇐ gXB c d.2.2.1
  let c1213 ⇐ Gen.emit (.const (ow 1213))
  let s2 ⇐ gSubW c c1213 d.2.1
  let YB ⇐ gPow2 c s2 6
  let FX ⇐ constLimbs aF 6
  let cO ⇐ Gen.emit (.const (ow 0x3ff0000000000000))
  let inv ⇐ Gen.emit (.ltu cO d.1)
  let X ⇐ selLimbs inv XB FX
  let Y ⇐ selLimbs inv YB A
  let th ⇐ Gen.noted "\nth = theta(Y/X) from the shared table-and-series reduction."
    (gTheta D X Y)
  let P ⇐ Gen.noted "V = th, or pi/2 - th if inv."
    (constLimbs D.PI2 7)
  let Vi ⇐ gSubSat c P th
  let V ⇐ selLimbs inv Vi th
  let IP ⇐
    Gen.noted "\nN = floor(V*IP/2^158), IP = floor(2^192/pi); round (truncate for _in) to a double."
    (constLimbs tpIP 6)
  let N ⇐ gMulShr c (V.take 6) IP 4 30 8
  if z then Mathri.Log2.gOutZ N d.2.2.2.2 else Mathri.F64.gFixOut N d.2.2.2.2

/-- **The accurate path of `atanpi` as a word program.** -/
theorem gAtanpi_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ}
    (hw : w < 2 ^ 64) (hP : ArcPreAtanpi D w) (z : Bool) :
    Spec ρ₀ (gAtanpi D xb z) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (atanpiAccG z D w))) := by
  unfold gAtanpi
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
  have hV6 := hVv.take 6 (by norm_num) (lt_of_lt_of_le hP.1 (by norm_num))
  refine Spec.gen_step (gConst_spec ρ₀ (c := tpIP) (n := 6) (lt_of_lt_of_le tpIP_lt (by norm_num)))
    (fun _ _ => trivial) fun IP vs17 e17 hIP => ?_
  have hNl := atanpiN_lt hP.1
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 4 (r := 30) (by norm_num) 8
      (by show atanV D w * tpIP / 2 ^ (32 * 4 + 30) < 2 ^ (32 * 8)
          exact lt_of_lt_of_le hNl (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono (by ext_tac), hIP.mono hv⟩) fun N vs18 e18 hN => ?_
  cases z
  · refine Spec.last (Mathri.F64.gFixOut_spec ρ₀ (sb := arcS w) hN.2.1 hP.2 hNl)
      (fun vs hv => ⟨Limbs.mono hN.1 hv, by rw [lval_mono hN.1 hv, hN.2.2]; rfl,
        hsg.mono (by ext_tac)⟩) fun o vs _ h => h
  · refine Spec.last (Mathri.Log2.gOutZ_spec ρ₀ (sb := arcS w) hN.2.1 hP.2 hNl)
      (fun vs hv => ⟨Limbs.mono hN.1 hv, by rw [lval_mono hN.1 hv, hN.2.2]; rfl,
        hsg.mono (by ext_tac)⟩) fun o vs _ h => h

/-! ## MathriIR -/

/-- The accurate path of `atanpi` on the input word `inp 0`. -/
def gAtanpiX (D : ArcAccData) (z : Bool := false) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAtanpi D x z

/-- The accurate path of `atanpi` as MathriIR, on the word on top of the context. -/
def atanpiAccIR (D : ArcAccData) (Γ : List Ty) (z : Bool := false) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAtanpiX D z 0).1 (gAtanpiX D z 0).2

/-- **The accurate path of `atanpi` in MathriIR**: with a word `w` on top of the context that meets
`ArcPreAtanpi`, the binary64 of word `atanpiAcc D w`. -/
theorem atanpiAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAtanpi D w.toNat)
    (z : Bool) :
    (atanpiAccIR D Γ z).evalP pool ρ = ExecFloat.Binary.ofNatBits (atanpiAccG z D w.toNat) := by
  have hv : atanpiAccG z D w.toNat < 2 ^ 64 := by
    cases z
    · exact Mathri.F64.c64Bits_lt (by exact hP.2) (atanpiN_lt hP.1) _
    · have := (Mathri.Log2.c64BitsZ_spec (k := 0) (by exact hP.2) (atanpiN_lt hP.1) (arcS w.toNat)
        (by norm_num)).1
      simpa [atanpiAccG, atanpiAccIn] using this
  exact prog_eval pool ρ hw hv fun xb => gAtanpi_spec ρ hD w.isLt hP z

end Mathri.Atanpi
