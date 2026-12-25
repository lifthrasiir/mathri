/-
The truncating series accurate path of the binary64 `exp2m1_in` on `2^-53 ≤ |x| < 23/256` as a
straight-line word program, proved to compute its Nat model: `cr`'s (`Mathri.Exp2m1.gE2SP`,
`gE2SN`) with `atan`'s truncating output (`Mathri.Atan.gArcOutZ`), the word
`e2AccSZW w = arcOutZ (smV (arcS w) (e2A w)) (arcS w)`. Copies of `cr`'s with the output changed.
-/
module

public import Mathri.Exp2m1.F64.CR.LinSer
public import Mathri.Atan.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (aF arcA arcS arcOutZ gArcOutZ gArcOutZ_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The output word of the truncating series path. -/
def e2AccSZW (w : ℕ) : ℕ := arcOutZ (smV (arcS w) (e2A w)) (arcS w)

/-- The series on `x > 0`, truncated, from the word `xb` of `x`. -/
def gE2SPZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Series path, x > 0: A = x*log 2 (scale 2^190), X1 ~ cosh A, Y1 ~ sinh A"
    (Gen.noted "(2^197), truncated"
      (gCst))
  let A ⇐ gSerA c xb
  let o ⇐ gSerXY c A
  let T ⇐ Gen.noted "V = (Y1 + X1 - 2^197) / 2^7 ~ (2^x - 1) * 2^190, then convert to binary64"
    (constLimbs (2 ^ 197) 7)
  let Sm ⇐ gAdd c o.2 o.1
  let P ⇐ gSubSat c (Sm.take 7) T
  let V ⇐ gShr c P 0 7 6
  gArcOutZ c V c.2.2

/-- The series on `x < 0`, truncated, from the word `xb` of `x`. -/
def gE2SNZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Series path, x < 0: A = |x|*log 2 (scale 2^190), X1 ~ cosh A, Y1 ~ sinh A"
    (Gen.noted "(2^197), truncated"
      (gCst))
  let A ⇐ gSerA c xb
  let o ⇐ gSerXY c A
  let T ⇐ Gen.noted "V = (Y1 + 2^197 - X1) / 2^7 ~ (1 - 2^x) * 2^190, then convert with a minus"
    (Gen.noted "sign"
      (constLimbs (2 ^ 197) 7))
  let Sm ⇐ gAdd c o.2 T
  let P ⇐ gSubSat c (Sm.take 7) o.1
  let V ⇐ gShr c P 0 7 6
  gArcOutZ c V c.2.1

theorem gE2SZ_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : E2SOK w) :
    Spec ρ₀ (cond (arcS w) (gE2SNZ xb) (gE2SPZ xb)) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (e2AccSZW w))) := by
  have hX := hok.x
  have hY := hok.y
  by_cases hs : arcS w = true
  · rw [hs]
    unfold gE2SNZ
    refine Spec.start fun vs0 hx => ?_
    refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gSerA_spec ρ₀ (c := c) hok.lt hok.a192)
      (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun A vs2a e2a hA => ?_
    refine Spec.gen_step (gSerXY_spec ρ₀ (c := c) hok.a8)
      (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv⟩) fun o vs2 e2 ⟨hX1, hY1⟩ => ?_
    refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
      fun T vs3 e3 hT => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := o.2) (y := T) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hT.mono hv⟩) fun Sm vs4 e4 hSm => ?_
    have lS : LV vs4 (Sm.take 7) 7 ((smXY (e2A w)).2 + 2 ^ 197) := hSm.take 7 (by norm_num) (by omega)
    refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Sm.take 7) (y := o.1) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), lS.mono hv, hX1.mono (by ext_tac)⟩) fun P vs5 e5 hP => ?_
    have hV : smV (arcS w) (e2A w) = ((smXY (e2A w)).2 + 2 ^ 197 - (smXY (e2A w)).1) / 2 ^ (32 * 0 + 7) := by
      unfold smV; rw [ite_eq_left hs]
    have hb : ((smXY (e2A w)).2 + 2 ^ 197 - (smXY (e2A w)).1) / 2 ^ (32 * 0 + 7) < 2 ^ (32 * 6) := by
      rw [← hV]; exact hok.v2
    refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hb)
      (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun V vs6 e6 hVl => ?_
    rw [← hV] at hVl
    have hone : Has vs6 c.2.1 (if true then 1 else 0) := hc.2.1.mono (by ext_tac)
    refine Spec.last (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := smV (arcS w) (e2A w)) true hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hone.mono hv⟩) fun _ _ _ h => ?_
    unfold e2AccSZW; rw [hs]; rw [hs] at h; exact h
  · rw [Bool.eq_false_iff.2 hs]
    unfold gE2SPZ
    refine Spec.start fun vs0 hx => ?_
    refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gSerA_spec ρ₀ (c := c) hok.lt hok.a192)
      (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun A vs2a e2a hA => ?_
    refine Spec.gen_step (gSerXY_spec ρ₀ (c := c) hok.a8)
      (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono hv⟩) fun o vs2 e2 ⟨hX1, hY1⟩ => ?_
    refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
      fun T vs3 e3 hT => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := o.2) (y := o.1) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hX1.mono (by ext_tac)⟩)
      fun Sm vs4 e4 hSm => ?_
    have lS : LV vs4 (Sm.take 7) 7 ((smXY (e2A w)).2 + (smXY (e2A w)).1) := hSm.take 7 (by norm_num) (by omega)
    refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Sm.take 7) (y := T) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), lS.mono hv, hT.mono (by ext_tac)⟩) fun P vs5 e5 hP => ?_
    have hV : smV (arcS w) (e2A w) = ((smXY (e2A w)).2 + (smXY (e2A w)).1 - 2 ^ 197) / 2 ^ (32 * 0 + 7) := by
      unfold smV; rw [ite_eq_right hs]
    have hb : ((smXY (e2A w)).2 + (smXY (e2A w)).1 - 2 ^ 197) / 2 ^ (32 * 0 + 7) < 2 ^ (32 * 6) := by
      rw [← hV]; exact hok.v2
    refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hb)
      (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun V vs6 e6 hVl => ?_
    rw [← hV] at hVl
    have hz : Has vs6 c.2.2 (if false then 1 else 0) := hc.2.2.mono (by ext_tac)
    refine Spec.last (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := smV (arcS w) (e2A w)) false hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hz.mono hv⟩) fun _ _ _ h => ?_
    unfold e2AccSZW; rw [Bool.eq_false_iff.2 hs] at h ⊢; exact h

end Mathri.Exp2m1
