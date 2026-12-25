/-
The arctangent `θ(X, Y)` of the binary64 `atan`/`asin`/`acos` accurate path as a word program,
second part: the series (`gHor`) and the whole, `arcTheta D X Y` in 7 limbs from the 6 limbs of
`X ∈ [F, 2F)` and `Y ≤ X`, as the C function `arc_theta` (`gTheta`), which the three functions
share.

The bounds are crude and need no error analysis: `D ≥ 2^188` (from `X ≥ F`) keeps `R < 2^193`
with `4·D·R ≤ (2F + 1)²`, so `r = Y1·R/2^199 < 2^191` (`Y1 ≤ X1`), `u = r²/F < 2^192`, every
partial sum of Horner's scheme is at most a coefficient (`< 2^191`), its products below `2^193`,
and `θ = T[j] + r·h/F < 2^193`.
-/
module

public import Mathri.Atan.F64.CR.LinTheta
public import Mathri.Atan.F64.CR.LinBound

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The series -/

/-- `arcHor U cs` in 6 limbs, from the 6 limbs of `U`, the coefficients as constants. -/
def gHor (c : ℕ × ℕ × ℕ) (u : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 6
  | [a] => constLimbs a 6
  | a :: a' :: cs => do
      let h ⇐ gHor c u (a' :: cs)
      let p ← gMulShr c u h 5 30 7
      let k ← constLimbs a 7
      let t ← gSubSat c k p
      return t.take 6

private theorem gHor_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {u : List ℕ} {U : ℕ} :
    ∀ cs : List ℕ, (∀ a ∈ cs, a < 2 ^ 191) →
      Spec ρ₀ (gHor c u cs) (fun vs => Cst vs c ∧ LV vs u 6 U)
        (fun o vs => LV vs o 6 (arcHor U cs) ∧ arcHor U cs < 2 ^ 191)
  | [], _ => by
      unfold gHor
      exact (gConst_spec ρ₀ (by norm_num)).conseq (fun _ _ => trivial) fun _ _ h => ⟨h, by simp [arcHor]⟩
  | [a], ha => by
      unfold gHor
      have h1 := ha a (by simp)
      exact (gConst_spec ρ₀ (lt_of_lt_of_le h1 (by norm_num))).conseq (fun _ _ => trivial)
        fun _ _ h => ⟨h, h1⟩
  | a :: a' :: cs, ha => by
      unfold gHor
      refine Spec.start fun vs0 ⟨hc, hu⟩ => ?_
      have hUlt := hu.lt
      have h1 := ha a (by simp)
      refine Spec.gen_step (gHor_spec ρ₀ (a' :: cs) (fun b hb => ha b (List.mem_cons_of_mem _ hb)))
        (fun vs hv => ⟨hc.mono hv, hu.mono hv⟩) fun h vs1 e1 ⟨hh, hHb⟩ => ?_
      have hp : U * arcHor U (a' :: cs) / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 7) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc U * arcHor U (a' :: cs) < 2 ^ (32 * 6) * 2 ^ 191 := Nat.mul_lt_mul'' hUlt hHb
          _ ≤ _ := by norm_num
      refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 7 hp)
        (fun vs hv => ⟨hc.mono (by ext_tac), hu.mono (by ext_tac), hh.mono hv⟩) fun p vs2 e2 hP => ?_
      refine Spec.gen_step (gConst_spec ρ₀ (c := a) (n := 7) (lt_of_lt_of_le h1 (by norm_num)))
        (fun _ _ => trivial) fun k vs3 e3 hk => ?_
      refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
        (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hP.mono (by ext_tac)⟩) fun t vs4 e4 ht => ?_
      have hle : a - U * arcHor U (a' :: cs) / 2 ^ (32 * 5 + 30) < 2 ^ 191 :=
        lt_of_le_of_lt (Nat.sub_le _ _) h1
      refine Spec.ret fun vs hv => ⟨(ht.take 6 (by norm_num) (lt_of_lt_of_le hle (by norm_num))).mono hv, hle⟩

/-! ## The arctangent -/

/-- The body of `gTheta`: `θ(X, Y)` from `X` at the words `0 … 5` and `Y` at `6 … 11`. -/
def gThetaBody (D : ArcAccData) : Gen (List ℕ) := do
  let c ⇐ Gen.noted
      "theta = atan(Y/X)*F, F = 2^190: rotate, then the series of the small angle."
      gCst
  let r ⇐ gRot D c (List.range' 0 6) (List.range' 6 6)
  let R0 ⇐ Gen.noted
      "R = 1/Dd (scaled): a table seed and four Newton steps."
      (gSeed c D.RD r.2.2.1 7)
  let R ⇐ gRecIter c r.2.2.1 4 R0
  let rr ⇐ Gen.noted "rr = (Y1/X1)*F" (gMulShr c r.2.2.2 R 6 7 6)
  let u ⇐ Gen.noted
      "atan(rr/F)*F = rr*h/F, h the series in u = rr^2/F up to the r^21 term (Horner)."
    (gMulShr c rr rr 5 30 6)
  let h ⇐ gHor c u D.C
  let m ⇐ Gen.noted "theta = T[j] + rr*h/F" (gMulShr c rr h 5 30 6)
  gAdd c r.2.1 m

theorem e190 : (2 : ℕ) ^ (32 * 5 + 30) = aF := by norm_num [aF]

private theorem gThetaBody_spec {D : ArcAccData} (hD : ArcLinOK D = true) {Xv Yv : ℕ} (hX : aF ≤ Xv)
    (hX2 : Xv < 2 * aF) (hYX : Yv ≤ Xv) :
    Spec (Γ₀ := []) .nil (gThetaBody D)
      (fun vs => LV vs (List.range' 0 6) 6 Xv ∧ LV vs (List.range' 6 6) 6 Yv)
      (fun r vs => LV vs r 7 (arcTheta D Xv Yv)) := by
  unfold gThetaBody
  refine Spec.start fun vs0 ⟨hXl, hYl⟩ => ?_
  have hY : Yv < 2 ^ 191 := by norm_num [aF] at hX2; omega
  refine Spec.gen_step (gCst_spec .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gRot_spec .nil hD (c := c) hY)
    (fun vs hv => ⟨hc.mono hv, hXl.mono (by ext_tac), hYl.mono (by ext_tac)⟩)
    fun r vs2 e2 ⟨hJl, hj, hT, hDd, hY1⟩ => ?_
  set J := arcJ D Xv Yv with hJ
  set Dv := (Xv * 128 + J * Yv) / 2 ^ 9 with hDv
  have hD188 : 2 ^ 188 ≤ Dv := by
    rw [hDv, Nat.le_div_iff_mul_le (by norm_num)]
    norm_num [aF] at hX
    omega
  refine Spec.gen_step (gSeed_spec .nil (c := c) (A := D.RD) 7 (by norm_num) (fun i hi => ArcLinOK.rd hD hi))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono hv⟩) fun R0 vs3 e3 hR0 => ?_
  set I := Dv / 2 ^ 180 % 1024
  have hR0b : D.RD.getD I 0 * 2 ^ 178 < 2 ^ 194 := by
    have := ArcLinOK.rd hD (i := I) (Nat.mod_lt _ (by norm_num)); omega
  refine Spec.gen_step (gRecIter_spec .nil (c := c) hD188 4 R0 _ hR0b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR0.mono hv⟩) fun R vs4 e4 hR => ?_
  set Rv := (arcRecStep Dv)^[4] (D.RD.getD I 0 * 2 ^ 178) with hRv
  have hRs : Rv = arcRecStep Dv ((arcRecStep Dv)^[3] (D.RD.getD I 0 * 2 ^ 178)) :=
    Function.iterate_succ_apply' _ _ _
  have hRlt : Rv < 2 ^ 193 := hRs ▸ rec_lt hD188
  have hRf : 4 * Dv * Rv ≤ (2 * aF + 1) ^ 2 := hRs ▸ rec_fine _ _
  set Y1 := Yv * 128 - J * Xv with hY1d
  have hY1X : Y1 ≤ Xv * 128 + J * Yv := by
    have : Yv * 128 ≤ Xv * 128 := Nat.mul_le_mul_right _ hYX
    omega
  have hr : Y1 * Rv / 2 ^ (32 * 6 + 7) < 2 ^ 191 := rec_r_lt hY1X hRf hRlt
  refine Spec.gen_step (gMulShr_spec .nil (c := c) (by norm_num) 6 (by norm_num) 6
      (lt_of_lt_of_le hr (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hR.mono hv⟩) fun rr vs5 e5 hrr => ?_
  set r := Y1 * Rv / 2 ^ (32 * 6 + 7) with hrd
  have hu : r * r / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc r * r < 2 ^ 191 * 2 ^ 191 := Nat.mul_lt_mul'' hr hr
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec .nil (c := c) (by norm_num) 5 (by norm_num) 6 hu)
    (fun vs hv => ⟨hc.mono (by ext_tac), hrr.mono hv, hrr.mono hv⟩) fun u vs6 e6 hU => ?_
  refine Spec.gen_step (gHor_spec .nil (c := c) D.C (ArcLinOK.c hD))
    (fun vs hv => ⟨hc.mono (by ext_tac), hU.mono hv⟩) fun h vs7 e7 ⟨hh, hHb⟩ => ?_
  set H := arcHor (r * r / 2 ^ (32 * 5 + 30)) D.C with hH
  have hm : r * H / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc r * H < 2 ^ 191 * 2 ^ 191 := Nat.mul_lt_mul'' hr hHb
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec .nil (c := c) (by norm_num) 5 (by norm_num) 6 hm)
    (fun vs hv => ⟨hc.mono (by ext_tac), hrr.mono (by ext_tac), hh.mono hv⟩) fun m vs8 e8 hM => ?_
  refine Spec.last (gAdd_spec .nil (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT.mono (by ext_tac), hM.mono hv⟩) fun o vs _ h => h.eq ?_
  rw [hH, e190]
  rfl

/-- **`θ(X, Y)` as a call** of the C function `arc_theta`: from the 6 limbs of `X ∈ [F, 2F)` and of
`Y ≤ X`, the 7 limbs of `arcTheta D X Y`. -/
def gTheta (D : ArcAccData) (X Y : List ℕ) : Gen (List ℕ) :=
  Gen.call "arc_theta" .dontCare (6 + 6) (gThetaBody D) (X ++ Y)
    (params := ["x0", "x1", "x2", "x3", "x4", "x5", "y0", "y1", "y2", "y3", "y4", "y5"])

theorem gTheta_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {X Y : List ℕ} {Xv Yv : ℕ}
    (hX : aF ≤ Xv) (hX2 : Xv < 2 * aF) (hYX : Yv ≤ Xv) :
    Spec ρ₀ (gTheta D X Y) (fun vs => LV vs X 6 Xv ∧ LV vs Y 6 Yv)
      (fun r vs => LV vs r 7 (arcTheta D Xv Yv)) := by
  refine Spec.intro fun vs0 ⟨hXl, hYl⟩ => ?_
  exact (call2_spec ρ₀ (gThetaBody_spec hD hX hX2 hYX) hXl.2.1 hYl.2.1).conseq
    (fun vs h => by subst h; exact ⟨hXl, hYl⟩) fun _ _ h => h

end Mathri.Atan
