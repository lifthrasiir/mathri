/-
The input of the binary64 `atan`/`asin`/`acos` accurate path as a word program: the fields of the
word `w` (`gDec`), `A = |x|·F` in 6 limbs (`gA`: the 2 limbs of `M` times the 6 limbs of
`2^(E - 885)`, `0` exponent below zero as on naturals), `M·2^138` (`gXB`); and what the word
programs need of `w` (`ArcPreAtan`, `ArcPreAsin`, `ArcPreAcos`), on the value `V` that `arcOut`
rounds (`atanV`, `asinV`, `acosV`) and, for `asin` and `acos`, on `A` and the arguments
`(X, Y)` of `θ` (`arcSinXY`).
-/
module

import Mathri.Atan.F64.CR.LinThetaFn
public import Mathri.Atan.F64.CR.LinOut

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The values and the preconditions -/

/-- The value `V` that `atan` rounds. -/
def atanV (D : ArcAccData) (w : ℕ) : ℕ :=
  if w % 2 ^ 63 ≤ 0x3ff0000000000000 then arcTheta D aF (arcA w)
  else D.PI2 - arcTheta D (arcM w * 2 ^ 138) (2 ^ (1213 - arcE w))

theorem atanAcc_eq (D : ArcAccData) (w : ℕ) : atanAcc D w = arcOut (atanV D w) (arcS w) := by
  unfold atanAcc atanV; split_ifs <;> rfl

/-- **What the word program of `atan` needs of `w`**: `V ∈ [2^134, 2^192)`. -/
def ArcPreAtan (D : ArcAccData) (w : ℕ) : Prop := 2 ^ 134 ≤ atanV D w ∧ atanV D w < 2 ^ 192

/-- The arguments `(X, Y)` of `θ` in `asin` and `acos`. -/
def arcSinXY (D : ArcAccData) (w : ℕ) : ℕ × ℕ :=
  if w % 2 ^ 63 < wISq2N then (2 * arcSqrt D (arcA w), 2 * arcA w)
  else (2 * arcA w, 2 * arcSqrt D (arcA w))

theorem arcSinTheta_eq (D : ArcAccData) (w : ℕ) :
    arcSinTheta D w = arcTheta D (arcSinXY D w).1 (arcSinXY D w).2 := by
  unfold arcSinTheta arcSinXY; split_ifs <;> rfl

/-- The value `V` that `asin` rounds. -/
def asinV (D : ArcAccData) (w : ℕ) : ℕ :=
  if w % 2 ^ 63 < wISq2N then arcSinTheta D w else D.PI2 - arcSinTheta D w

theorem asinAcc_eq (D : ArcAccData) (w : ℕ) : asinAcc D w = arcOut (asinV D w) (arcS w) := by
  unfold asinAcc asinV; split_ifs <;> rfl

/-- The value `V` that `acos` rounds. -/
def acosV (D : ArcAccData) (w : ℕ) : ℕ :=
  if arcS w then
    (if w % 2 ^ 63 < wISq2N then D.PI2 + arcSinTheta D w else 2 * D.PI2 - arcSinTheta D w)
  else (if w % 2 ^ 63 < wISq2N then D.PI2 - arcSinTheta D w else arcSinTheta D w)

theorem acosAcc_eq (D : ArcAccData) (w : ℕ) : acosAcc D w = arcOut (acosV D w) false := by
  unfold acosAcc acosV; split_ifs <;> rfl

/-- What `asin` and `acos` need of `w`: `A ≤ F - 2^137`, `X ∈ [F, 2F)` and `Y ≤ X`. -/
def ArcPreSin (D : ArcAccData) (w : ℕ) : Prop :=
  arcA w + 2 ^ 137 ≤ aF ∧ aF ≤ (arcSinXY D w).1 ∧ (arcSinXY D w).1 < 2 * aF ∧
    (arcSinXY D w).2 ≤ (arcSinXY D w).1

/-- **What the word program of `asin` needs of `w`.** -/
def ArcPreAsin (D : ArcAccData) (w : ℕ) : Prop :=
  ArcPreSin D w ∧ 2 ^ 134 ≤ asinV D w ∧ asinV D w < 2 ^ 192

/-- **What the word program of `acos` needs of `w`.** -/
def ArcPreAcos (D : ArcAccData) (w : ℕ) : Prop :=
  ArcPreSin D w ∧ 2 ^ 134 ≤ acosV D w ∧ acosV D w < 2 ^ 192

/-! ## The fields -/

/-- From the word `xb` of `w`: the words of `w mod 2^63`, `E`, `M`, the 2 limbs of `M` and the
word of the sign. -/
def gDec (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (ℕ × ℕ × ℕ × List ℕ × ℕ) := do
  let cM ⇐ Gen.noted
      "Fields of x: ix = |x|, sg = sign, E = exponent, M = 53-bit significand (2 limbs)." <|
      Gen.emit (.const (ow (2 ^ 63 - 1)))
  let ix ⇐ Gen.emit (.and xb cM)
  let sg ⇐ Gen.emit (.shr xb 63)
  let E ⇐ Gen.emit (.shr ix 52)
  let cF ⇐ Gen.emit (.const (ow (2 ^ 52 - 1)))
  let f ⇐ Gen.emit (.and xb cF)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let M ⇐ Gen.emit (.add f c52)
  let m0 ⇐ Gen.emit (.and M c.1)
  let m1 ⇐ Gen.emit (.shr M 32)
  return (ix, E, M, [m0, m1], sg)

theorem arcM_lt (w : ℕ) : arcM w < 2 ^ 53 := by
  have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); unfold arcM; omega

theorem arcE_lt (w : ℕ) : arcE w < 2 ^ 11 := by
  have := Nat.mod_lt w (show 0 < 2 ^ 63 by norm_num)
  unfold arcE; rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega

theorem gDec_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64) :
    Spec ρ₀ (gDec c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w))
      (fun o vs => Has vs o.1 (ow (w % 2 ^ 63)) ∧ Has vs o.2.1 (ow (arcE w)) ∧
        Has vs o.2.2.1 (ow (arcM w)) ∧ LV vs o.2.2.2.1 2 (arcM w) ∧
        Has vs o.2.2.2.2 (if arcS w then 1 else 0)) := by
  unfold gDec
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  have hM := arcM_lt w
  refine Spec.emit_step (w := ow (2 ^ 63 - 1)) (fun _ _ => rfl) fun cM vs1 e1 hcM => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 63))
    (fun vs hv => by rw [sem_and (hx.mono (by ext_tac)) (hcM.mono hv), ow_and hw (by norm_num)])
    fun ix vs2 e2 hix => ?_
  refine Spec.emit_step (w := ow (w / 2 ^ 63))
    (fun vs hv => by rw [sem_shr (hx.mono (by ext_tac)), ow_shr hw]) fun sg vs3 e3 hsg => ?_
  refine Spec.emit_step (w := ow (arcE w))
    (fun vs hv => by rw [sem_shr (hix.mono (by ext_tac)), ow_shr (by omega)]) fun E vs4 e4 hE => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun cF vs5 e5 hcF => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hx.mono (by ext_tac)) (hcF.mono hv), ow_and hw (by norm_num)])
    fun f vs6 e6 hf => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs7 e7 hc52 => ?_
  refine Spec.emit_step (w := ow (arcM w))
    (fun vs hv => by rw [sem_add (hf.mono (by ext_tac)) (hc52.mono hv), ow_add, Nat.add_comm])
    fun M vs8 e8 hMw => ?_
  refine Spec.emit_step (w := ow (arcM w % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hMw.mono hv) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun m0 vs9 e9 hm0 => ?_
  refine Spec.emit_step (w := ow (arcM w / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hMw.mono (by ext_tac)), ow_shr (by omega)]) fun m1 vs10 e10 hm1 => ?_
  refine Spec.ret fun vs hv => ⟨hix.mono (by ext_tac), hE.mono (by ext_tac), hMw.mono (by ext_tac), ?_, ?_⟩
  · have h0 := LV.single (hm0.mono (by ext_tac : Ext vs9 vs)) (Nat.mod_lt _ (by norm_num))
    have h1 := LV.single (hm1.mono hv) (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
    exact (h0.append h1).eq (by have := Nat.mod_add_div (arcM w) (2 ^ 32); omega)
  · have h := hsg.mono (show Ext vs3 vs by ext_tac)
    refine ⟨h.1, h.2.trans ?_⟩
    by_cases h : 2 ^ 63 ≤ w
    · rw [show w / 2 ^ 63 = 1 by omega]; simp; omega
    · rw [show w / 2 ^ 63 = 0 by omega]; simp; omega

/-! ## `A` and the reciprocal's `X` -/

/-- `A = M·2^(E - 885)`, cut to 6 limbs, from the word of `E` and the 2 limbs of `M`. -/
def gA (c : ℕ × ℕ × ℕ) (E : ℕ) (m : List ℕ) : Gen (List ℕ) := do
  let c885 ⇐ Gen.noted
      "A = |x|*F = M*2^(E - 885), F = 2^190, in 6 limbs." <|
      Gen.emit (.const (ow 885))
  let s ⇐ gSubW c E c885
  let pw ⇐ gPow2 c s 6
  let p ⇐ mulLimbs c.1 m pw
  return p.take 6

theorem gA_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {E : ℕ} {m : List ℕ} {Ev Mv : ℕ} (hE : Ev < 2 ^ 11) :
    Spec ρ₀ (gA c E m) (fun vs => Cst vs c ∧ Has vs E (ow Ev) ∧ LV vs m 2 Mv)
      (fun o vs => LV vs o 6 (Mv * (2 ^ (Ev - 885) % 2 ^ (32 * 6)) % 2 ^ (32 * 6))) := by
  unfold gA
  refine Spec.start fun vs0 ⟨hc, hEw, hm⟩ => ?_
  refine Spec.emit_step (w := ow 885) (fun _ _ => rfl) fun c885 vs1 e1 hc885 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := Ev) (B := 885) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono (by ext_tac), hc885.mono hv⟩) fun s vs2 e2 hs => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := Ev - 885) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun pw vs3 e3 hpw => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono (by ext_tac), hpw.mono hv⟩) fun p vs4 e4 hp => ?_
  refine Spec.ret fun vs hv => ?_
  have hp' := hp.mono hv
  exact ⟨Limbs.take hp'.1 6, by simp [hp'.2.1], by rw [lval_take hp'.1, hp'.2.2]⟩

/-- `A` is right when it fits. -/
theorem gA_val {Mv s : ℕ} (h : Mv * 2 ^ s < 2 ^ 192) (hM : 1 ≤ Mv) :
    Mv * (2 ^ s % 2 ^ (32 * 6)) % 2 ^ (32 * 6) = Mv * 2 ^ s := by
  have hs : 2 ^ s < 2 ^ 192 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hM) h
  rw [show 32 * 6 = 192 from rfl, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt h]

/-- `M·2^138` in 6 limbs, from the word of `M < 2^53`. -/
def gXB (c : ℕ × ℕ × ℕ) (M : ℕ) : Gen (List ℕ) := do
  let t ⇐ Gen.noted "M*2^138 in 6 limbs: the X of atan for |x| > 1." <| Gen.emit (.shl M 10)
  let l4 ⇐ Gen.emit (.and t c.1)
  let l5 ⇐ Gen.emit (.shr t 32)
  return [c.2.2, c.2.2, c.2.2, c.2.2, l4, l5]

theorem gXB_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {M Mv : ℕ} (hM : Mv < 2 ^ 53) :
    Spec ρ₀ (gXB c M) (fun vs => Cst vs c ∧ Has vs M (ow Mv)) (fun o vs => LV vs o 6 (Mv * 2 ^ 138)) := by
  unfold gXB
  refine Spec.start fun vs0 ⟨hc, hMw⟩ => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 10))
    (fun vs hv => by rw [sem_shl (hMw.mono hv), ow_shl]) fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 10 % 2 ^ 32))
    (fun vs hv => by rw [sem_and (ht.mono hv) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun l4 vs2 e2 hl4 => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 10 / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (ht.mono (by ext_tac)), ow_shr (by omega)]) fun l5 vs3 e3 hl5 => ?_
  refine Spec.ret fun vs hv => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs by ext_tac)
  have h4 := LV.single (hl4.mono (by ext_tac : Ext vs2 vs)) (Nat.mod_lt _ (by norm_num))
  have h5 := LV.single (hl5.mono hv) (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
  have h := ((LV.zeros hz 4).append (h4.append h5))
  refine ⟨h.1, rfl, ?_⟩
  rw [show [c.2.2, c.2.2, c.2.2, c.2.2, l4, l5] = List.replicate 4 c.2.2 ++ ([l4] ++ [l5]) from rfl, h.2.2]
  have := Nat.mod_add_div (Mv * 2 ^ 10) (2 ^ 32)
  norm_num
  omega

end Mathri.Atan
