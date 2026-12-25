/-
The arctangent `θ'` of the binary64 `atan2` accurate path as a word program, second part: the
series (`gBHor`) and the whole (`gBTheta`): `bTheta D X (Y·2^d) d` in 11 limbs from the 8 limbs of
`X ≥ F` and of `Y` (`Y·2^d < 2^255`) and the word of `d ≤ 57`.

The program scales by `2^d` with products by the limbs of `2^d` (`Mathri.IR.Lin.gPow2`): `Y1` is
`(128·Y - j·X)·2^d`, and `u = r²/2^(254+2d)` is `(r·2^(57-d))²/2^368`. The bounds are crude:
`Y1 < 2^262`, the reciprocal below `2^257`, so `r < 2^256`, `u < 2^258`, every partial sum of
Horner's scheme at most a coefficient (`≤ F`), and `θ' < 2^312`.
-/
module

public import Mathri.Atan2.F64.CR.LinRot

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The series -/

private theorem bC_le : ∀ a ∈ bC, a ≤ 2 ^ 254 := by decide +kernel

/-- `bHor U cs` in 8 limbs, from the 9 limbs of `U`, the coefficients as constants. -/
def gBHor (c : ℕ × ℕ × ℕ) (u : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 8
  | [a] => constLimbs a 8
  | a :: a' :: cs => do
      let h ⇐ gBHor c u (a' :: cs)
      let p ⇐ Gen.noted "Horner step: a - u*h." (gMulShr c u h 7 30 9)
      let k ⇐ constLimbs a 9
      let t ⇐ gSubSat c k p
      return t.take 8

private theorem gBHor_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {u : List ℕ} {U : ℕ} :
    ∀ cs : List ℕ, (∀ a ∈ cs, a ≤ 2 ^ 254) →
      Spec ρ₀ (gBHor c u cs) (fun vs => Cst vs c ∧ LV vs u 9 U)
        (fun o vs => LV vs o 8 (bHor U cs) ∧ bHor U cs ≤ 2 ^ 254)
  | [], _ => by
      unfold gBHor
      exact (gConst_spec ρ₀ (by norm_num)).conseq (fun _ _ => trivial)
        fun _ _ h => ⟨h, by simp [bHor]⟩
  | [a], ha => by
      unfold gBHor
      have h1 := ha a (by simp)
      exact (gConst_spec ρ₀ (lt_of_le_of_lt h1 (by norm_num))).conseq (fun _ _ => trivial)
        fun _ _ h => ⟨h, h1⟩
  | a :: a' :: cs, ha => by
      unfold gBHor
      refine Spec.start fun vs0 ⟨hc, hu⟩ => ?_
      have hUlt := hu.lt
      have h1 := ha a (by simp)
      refine Spec.gen_step (gBHor_spec ρ₀ (a' :: cs) (fun b hb => ha b (List.mem_cons_of_mem _ hb)))
        (fun vs hv => ⟨hc.mono hv, hu.mono hv⟩) fun h vs1 e1 ⟨hh, hHb⟩ => ?_
      have hp : U * bHor U (a' :: cs) / 2 ^ (32 * 7 + 30) < 2 ^ (32 * 9) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc U * bHor U (a' :: cs) ≤ U * 2 ^ 254 := Nat.mul_le_mul_left _ hHb
          _ < 2 ^ (32 * 9) * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right hUlt (by positivity)
          _ = _ := by norm_num
      refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 7 (by norm_num) 9 hp)
        (fun vs hv => ⟨hc.mono (by ext_tac), hu.mono (by ext_tac), hh.mono hv⟩) fun p vs2 e2 hP => ?_
      refine Spec.gen_step (gConst_spec ρ₀ (c := a) (n := 9) (lt_of_le_of_lt h1 (by norm_num)))
        (fun _ _ => trivial) fun k vs3 e3 hk => ?_
      refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
        (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hP.mono (by ext_tac)⟩) fun t vs4 e4 ht => ?_
      have hle : a - U * bHor U (a' :: cs) / 2 ^ (32 * 7 + 30) ≤ 2 ^ 254 :=
        le_trans (Nat.sub_le _ _) h1
      refine Spec.ret fun vs hv =>
        ⟨(ht.take 8 (by norm_num) (lt_of_le_of_lt hle (by norm_num))).mono hv, hle⟩

/-! ## The arctangent -/

/-- `θ'` from the 8 limbs of `X` and `Y` and the word `dw` of `d`, in 11 limbs. -/
def gBTheta (D : A2AccData) (c : ℕ × ℕ × ℕ) (X Y : List ℕ) (dw : ℕ) : Gen (List ℕ) := do
  let r ⇐ Gen.noted "theta = arctan(Y*2^d / X) at F = 2^254, scaled by 2^d: rotate by j/128," <|
          Gen.noted "then a series in the small rest." (gBRot D c X Y)
  let R0 ⇐ Gen.noted "R = F^2/Dd by a seed and five Newton steps." (gBSeed c D.RD r.2.2.1)
  let R ⇐ gBRecIter c r.2.2.1 5 R0
  let pd ⇐ Gen.noted "\nrr = (Y1 * 2^d) * R / 2^263, about Y1/X1 * 2^d * F." (gPow2 c dw 2)
  let y1 ⇐ mulLimbs c.1 r.2.2.2 pd
  let rr ⇐ gMulShr c (y1.take 9) R 8 7 8
  let c57 ⇐ Gen.noted "u = (rr/2^d)^2 at scale F, computed as the square of rr*2^(57 - d)."
    (Gen.emit (.const (ow 57)))
  let s2 ⇐ gSubW c c57 dw
  let pq ⇐ gPow2 c s2 2
  let r2 ⇐ mulLimbs c.1 rr pq
  let u ⇐ gMulShr c r2 r2 11 16 9
  let h ⇐ Gen.noted "\nSeries: h = c1 - u*(c3 - u*(c5 - ...)) with c_k = F/k, 18 terms."
    (gBHor c u bC)
  let m ⇐ gMulShr c rr h 7 30 8
  let tp ⇐ Gen.noted "Result: T[j]*2^d + rr*h/F." (mulLimbs c.1 r.2.1 pd)
  gAdd c tp (m ++ List.replicate 2 c.2.2)

private theorem e254 : (2 : ℕ) ^ (32 * 7 + 30) = bF := by norm_num [bF]

/-- `u` by the scale `2^(57-d)`. -/
private theorem b_u_eq (r d : ℕ) (hd : d ≤ 57) :
    r * 2 ^ (57 - d) * (r * 2 ^ (57 - d)) / 2 ^ (32 * 11 + 16) = r * r / 2 ^ (254 + 2 * d) := by
  have e : 2 ^ (32 * 11 + 16) = 2 ^ (254 + 2 * d) * (2 ^ (57 - d) * 2 ^ (57 - d)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e, show r * 2 ^ (57 - d) * (r * 2 ^ (57 - d)) = r * r * (2 ^ (57 - d) * 2 ^ (57 - d)) by ring,
    Nat.mul_div_mul_right _ _ (by positivity)]

/-- **`θ'` as a word program.** -/
theorem gBTheta_spec (ρ₀ : Env Γ₀) {D : A2AccData} (hD : A2LinOK D = true) {c : ℕ × ℕ × ℕ}
    {X Y : List ℕ} {dw Xv Yv d : ℕ} (hX : bF ≤ Xv) (hd : d ≤ 57) (hYd : Yv * 2 ^ d < 2 ^ 255) :
    Spec ρ₀ (gBTheta D c X Y dw)
      (fun vs => Cst vs c ∧ LV vs X 8 Xv ∧ LV vs Y 8 Yv ∧ Has vs dw (ow d))
      (fun o vs => LV vs o 11 (bTheta D Xv (Yv * 2 ^ d) d)) := by
  unfold gBTheta
  refine Spec.start fun vs0 ⟨hc, hXl, hYl, hdw⟩ => ?_
  have hY : Yv < 2 ^ 255 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hYd
  refine Spec.gen_step (gBRot_spec ρ₀ hD (c := c) hY)
    (fun vs hv => ⟨hc.mono hv, hXl.mono hv, hYl.mono hv⟩)
    fun r vs1 e1 ⟨hJl, hj, hT, hDd, hY1⟩ => ?_
  set J := bJ D Xv Yv with hJ
  set Dv := (Xv * 128 + J * Yv) / 2 ^ 9 with hDv
  have hD252 : 2 ^ 252 ≤ Dv := by
    rw [hDv, Nat.le_div_iff_mul_le (by norm_num)]
    norm_num [bF] at hX
    omega
  refine Spec.gen_step (gBSeed_spec ρ₀ (c := c) (A := D.RD) (A2LinOK.rd hD))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono hv⟩) fun R0 vs2 e2 hR0 => ?_
  set I := Dv / 2 ^ 244 % 1024
  have hR0b : D.RD.getD I 0 * 2 ^ 242 < 2 ^ 257 := by
    have := A2LinOK.rd hD I; omega
  refine Spec.gen_step (gBRecIter_spec ρ₀ (c := c) hD252 5 R0 _ hR0b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR0.mono hv⟩) fun R vs3 e3 hR => ?_
  set Rv := (bRecStep Dv)^[5] (D.RD.getD I 0 * 2 ^ 242) with hRv
  have hRlt : Rv < 2 ^ 257 := by
    rw [hRv, Function.iterate_succ_apply']; exact b_rec_lt hD252
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := d) (by omega) 2 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdw.mono (by ext_tac)⟩) fun pd vs4 e4 hpd => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hpd
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hpd.mono hv⟩) fun y1 vs5 e5 hy1 => ?_
  set Y1 := (Yv * 128 - J * Xv) * 2 ^ d with hY1d
  have hY1b : Y1 < 2 ^ 262 := by
    have h1 : Y1 ≤ Yv * 128 * 2 ^ d := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : Yv * 128 * 2 ^ d = 128 * (Yv * 2 ^ d) := by ring
    omega
  have hy9 := hy1.take 9 (by norm_num) (lt_of_lt_of_le hY1b (by norm_num))
  have hr : Y1 * Rv / 2 ^ (32 * 8 + 7) < 2 ^ (32 * 8) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Y1 * Rv < 2 ^ 262 * 2 ^ 257 := Nat.mul_lt_mul'' hY1b hRlt
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 8 (by norm_num) 8 hr)
    (fun vs hv => ⟨hc.mono (by ext_tac), hy9.mono hv, hR.mono (by ext_tac)⟩) fun rr vs6 e6 hrr => ?_
  set rv := Y1 * Rv / 2 ^ (32 * 8 + 7) with hrv
  refine Spec.emit_step (w := ow 57) (fun _ _ => rfl) fun c57 vs7 e7 hc57 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 57) (B := d) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc57.mono hv, hdw.mono (by ext_tac)⟩) fun s2 vs8 e8 hs2 => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 57 - d) (by omega) 2 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs2.mono hv⟩) fun pq vs9 e9 hpq => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hpq
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hrr.mono (by ext_tac), hpq.mono hv⟩) fun r2 vs10 e10 hr2 => ?_
  have hu : rv * 2 ^ (57 - d) * (rv * 2 ^ (57 - d)) / 2 ^ (32 * 11 + 16) < 2 ^ (32 * 9) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h1 := hr2.lt
    calc rv * 2 ^ (57 - d) * (rv * 2 ^ (57 - d)) < 2 ^ (32 * (8 + 2)) * 2 ^ (32 * (8 + 2)) :=
          Nat.mul_lt_mul'' h1 h1
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 11 (by norm_num) 9 hu)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr2.mono hv, hr2.mono hv⟩) fun u vs11 e11 hU => ?_
  rw [b_u_eq rv d hd] at hU
  refine Spec.gen_step (gBHor_spec ρ₀ (c := c) bC bC_le)
    (fun vs hv => ⟨hc.mono (by ext_tac), hU.mono hv⟩) fun h vs12 e12 ⟨hh, hHb⟩ => ?_
  set H := bHor (rv * rv / 2 ^ (254 + 2 * d)) bC with hH
  have hm : rv * H / 2 ^ (32 * 7 + 30) < 2 ^ (32 * 8) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc rv * H ≤ rv * 2 ^ 254 := Nat.mul_le_mul_left _ hHb
      _ < 2 ^ (32 * 8) * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right hr (by positivity)
      _ = _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 7 (by norm_num) 8 hm)
    (fun vs hv => ⟨hc.mono (by ext_tac), hrr.mono (by ext_tac), hh.mono hv⟩) fun m vs13 e13 hM => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT.mono (by ext_tac), hpd.mono (by ext_tac)⟩)
    fun tp vs14 e14 htp => ?_
  have hM10 := (hM.mono e14).pad (hc.2.2.mono (by ext_tac)) 2
  refine Spec.last (gAdd_spec ρ₀ (c := c) (n := 8 + 2))
    (fun vs hv => ⟨hc.mono (by ext_tac), htp.mono hv, hM10.mono hv⟩) fun o vs _ hO => hO.eq ?_
  -- the model
  have hdiv : Yv * 2 ^ d / 2 ^ d = Yv := Nat.mul_div_cancel _ (by positivity)
  have hY1e : Yv * 2 ^ d * 128 - J * (Xv * 2 ^ d) = Y1 := by
    rw [hY1d, Nat.sub_mul, show Yv * 2 ^ d * 128 = Yv * 128 * 2 ^ d by ring,
      show J * (Xv * 2 ^ d) = J * Xv * 2 ^ d by ring]
  simp only [bTheta, hdiv, ← hJ, hY1e, bRec, ← hDv]
  rw [e254]

end Mathri.Atan2
