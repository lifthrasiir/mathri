/-
The quotient and the output of the binary64 `tanh` accurate path as a word program (`gThDiv`), on
`atan`'s pieces: from the 7 limbs of `X1 ∈ [2^197, 2^199)` and of `Y1 ≤ X1`, `D = ⌊X1/2^9⌋`, the seed
(`Mathri.Atan.gSeed`), four Newton steps (`Mathri.Atan.gRecIter`), `V = ⌊Y1·R/2^199⌋` and the word of
`RN(V/F)` (`Mathri.Atan.gArcOut`), i.e. `arcOut (thCRDiv D X1 Y1) false`.
-/
module

public import Mathri.Sinh.F64.CR.TanhAcc
public import Mathri.Atan.F64.CR.LinTheta
public import Mathri.Atan.F64.CR.LinOut
public import Mathri.Atan.F64.CR.LinBound

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin
open Mathri.Atan (aF arcOut arcRecStep ArcAccData ArcLinOK gSeed gSeed_spec gRecIter gRecIter_spec
  gArcOut gArcOut_spec rec_lt rec_fine rec_r_lt)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The quotient and the output, from the 7 limbs of `X1` and `Y1`. -/
def gThDiv (D : ArcAccData) (c : ℕ × ℕ × ℕ) (X1 Y1 : List ℕ) : Gen ℕ := do
  let Dd ⇐ Gen.noted
    "\ntanh a = Y1 / X1 in fixed point. D = floor(X1 / 2^9), seed of 1/D, 4 Newton steps"
    (gShr c X1 0 9 6)
  let R0 ⇐ gSeed c D.RD Dd 7
  let R ⇐ gRecIter c Dd 4 R0
  let V ⇐ Gen.noted "V = Y1 R >> 199 (tanh a with 190 fraction bits), then round to a double"
    (gMulShr c Y1 R 6 7 6)
  gArcOut c V c.2.2

/-- **The quotient and the output as a word program.** -/
theorem gThDiv_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {c : ℕ × ℕ × ℕ}
    {X1 Y1 : List ℕ} {Xv Yv : ℕ} (h1 : 2 ^ 197 ≤ Xv) (h2 : Xv < 2 ^ 199) (hYX : Yv ≤ Xv)
    (hV : 2 ^ 134 ≤ thCRDiv D Xv Yv) :
    Spec ρ₀ (gThDiv D c X1 Y1) (fun vs => Cst vs c ∧ LV vs X1 7 Xv ∧ LV vs Y1 7 Yv)
      (fun o vs => Has vs o (ow (arcOut (thCRDiv D Xv Yv) false))) := by
  unfold gThDiv
  refine Spec.start fun vs0 ⟨hc, hX, hY⟩ => ?_
  set Dv := Xv / 2 ^ 9 with hDv
  have hD188 : 2 ^ 188 ≤ Dv := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hDlt : Dv < 2 ^ 190 := (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by omega)
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := X1) (nx := 7) (vx := Xv) 0 (r := 9) (by norm_num) 6
      (by rw [show 32 * 0 + 9 = 9 by norm_num]; omega))
    (fun vs hv => ⟨hc.mono hv, hX.mono hv⟩) fun Dd vs1 e1 hDd => ?_
  rw [show 32 * 0 + 9 = 9 by norm_num, ← hDv] at hDd
  refine Spec.gen_step (gSeed_spec ρ₀ (c := c) (A := D.RD) 7 (by norm_num)
      (fun i hi => Mathri.Atan.ArcLinOK.rd hD hi))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono hv⟩) fun R0 vs2 e2 hR0 => ?_
  set I := Dv / 2 ^ 180 % 1024
  have hR0b : D.RD.getD I 0 * 2 ^ 178 < 2 ^ 194 := by
    have := Mathri.Atan.ArcLinOK.rd hD (i := I) (Nat.mod_lt _ (by norm_num)); omega
  refine Spec.gen_step (gRecIter_spec ρ₀ (c := c) hD188 4 R0 _ hR0b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR0.mono hv⟩) fun R vs3 e3 hR => ?_
  set Rv := (arcRecStep Dv)^[4] (D.RD.getD I 0 * 2 ^ 178) with hRv
  have hRs : Rv = arcRecStep Dv ((arcRecStep Dv)^[3] (D.RD.getD I 0 * 2 ^ 178)) :=
    Function.iterate_succ_apply' _ _ _
  have hRlt : Rv < 2 ^ 193 := hRs ▸ rec_lt hD188
  have hRf : 4 * Dv * Rv ≤ (2 * aF + 1) ^ 2 := hRs ▸ rec_fine _ _
  have hr : Yv * Rv / 2 ^ (32 * 6 + 7) < 2 ^ 191 := rec_r_lt hYX hRf hRlt
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 6 (by norm_num) 6
      (lt_of_lt_of_le hr (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hY.mono (by ext_tac), hR.mono hv⟩) fun V vs4 e4 hVl => ?_
  have hVe : Yv * Rv / 2 ^ (32 * 6 + 7) = thCRDiv D Xv Yv := rfl
  rw [hVe] at hVl hr
  refine Spec.last (gArcOut_spec ρ₀ (c := c) false hV (lt_trans hr (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, by simpa using hc.2.2.mono (by ext_tac)⟩)
    fun o vs _ h => h

end Mathri.Sinh
