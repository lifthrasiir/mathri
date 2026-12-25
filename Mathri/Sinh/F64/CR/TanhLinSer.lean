/-
The series of the binary64 `tanh` accurate path as a word program (`gThSer`): from the word `xb` of
`w` (the word of `a < 1/8`), `A = arcA w` in 6 limbs (`atan`'s `gDec`, `gA`), `U = ⌊A²/F⌋`, Horner's
schemes `Hc`, `Hs` (`gThHor`, every partial value below `2F`), and the 7 limbs of `X1 = 128·Hc` and
`Y1 = ⌊A·Hs/2^183⌋`, i.e. `thSerXY w`.
-/
module

public import Mathri.Sinh.F64.CR.TanhAccPoly
import Mathri.Sinh.F64.CR.TanhLinDiv
public import Mathri.Atan.F64.CR.LinDec

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin
open Mathri.Atan (aF arcA arcE arcM gDec gDec_spec gA gA_spec gA_val arcE_lt arcM_lt)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `thCRHor U f k m` in 6 limbs, from the 6 limbs of `U`. -/
def gThHor (c : ℕ × ℕ × ℕ) (u : List ℕ) (f : ℕ → ℕ) : ℕ → ℕ → Gen (List ℕ)
  | _, 0 => constLimbs 0 6
  | k, m + 1 => do
      let h ⇐ gThHor c u f (k + 1) m
      let p ⇐ gMulShr c u h 5 30 6
      let a ⇐ constLimbs (thCRc (f k)) 6
      let t ⇐ gAdd c a p
      return t.take 6

private theorem gThHor_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {u : List ℕ} {U : ℕ} (hU : U * 64 ≤ aF)
    (f : ℕ → ℕ) : ∀ m k,
      Spec ρ₀ (gThHor c u f k m) (fun vs => Cst vs c ∧ LV vs u 6 U)
        (fun o vs => LV vs o 6 (thCRHor U f k m))
  | 0, k => by
      unfold gThHor
      exact (gConst_spec ρ₀ (by norm_num)).conseq (fun _ _ => trivial) fun _ _ h => h
  | m + 1, k => by
      unfold gThHor
      refine Spec.start fun vs0 ⟨hc, hu⟩ => ?_
      refine Spec.gen_step (gThHor_spec ρ₀ hU f m (k + 1))
        (fun vs hv => ⟨hc.mono hv, hu.mono hv⟩) fun h vs1 e1 hh => ?_
      have hHb := thCRHor_le hU f m (k + 1)
      have hUlt : U < 2 ^ 190 := by norm_num [aF] at hU; omega
      have hp : U * thCRHor U f (k + 1) m / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 6) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc U * thCRHor U f (k + 1) m < 2 ^ 190 * 2 ^ 192 :=
              Nat.mul_lt_mul_of_lt_of_le hUlt (by norm_num [aF] at hHb ⊢; omega) (by positivity)
          _ ≤ _ := by norm_num
      refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6 hp)
        (fun vs hv => ⟨hc.mono (by ext_tac), hu.mono (by ext_tac), hh.mono hv⟩) fun p vs2 e2 hP => ?_
      have hck := thCRc_le (f k)
      refine Spec.gen_step (gConst_spec ρ₀ (c := thCRc (f k)) (n := 6)
          (lt_of_le_of_lt hck (by norm_num [aF]))) (fun _ _ => trivial) fun a vs3 e3 ha => ?_
      refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
        (fun vs hv => ⟨hc.mono (by ext_tac), ha.mono hv, hP.mono (by ext_tac)⟩) fun t vs4 e4 ht => ?_
      have hv : thCRc (f k) + U * thCRHor U f (k + 1) m / 2 ^ (32 * 5 + 30) = thCRHor U f k (m + 1) := rfl
      rw [hv] at ht
      have hle := thCRHor_le hU f (m + 1) k
      exact Spec.ret fun vs hv' => (ht.take 6 (by norm_num) (by norm_num [aF] at hle ⊢; omega)).mono hv'

/-- The series, from the word `xb` of `w`: the 7 limbs of `X1` and of `Y1`. -/
def gThSer (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (List ℕ × List ℕ) := do
  let d ⇐ Gen.noted
    "tanh a for a < 1/8 by series, in fixed point (190 fraction bits): A = a, U = a^2"
    (gDec c xb)
  let A ⇐ gA c d.2.1 d.2.2.2.1
  let U ⇐ gMulShr c A A 5 30 6
  let Hc ⇐ Gen.noted "Hc = cosh series, Hs = sinh a / a series, 11 terms each in U (Horner)"
    (gThHor c U (fun k => 2 * k) 0 11)
  let Hs ⇐ gThHor c U (fun k => 2 * k + 1) 0 11
  let c128 ⇐ Gen.emit (.const (ow 128))
  let X1 ⇐ mulLimbs c.1 [c128] Hc
  let Y1 ⇐ Gen.noted "X1 = 128 Hc ~ cosh a, Y1 = A Hs >> 183 ~ sinh a (scale 2^197)"
    (gMulShr c A Hs 5 23 7)
  return (X1, Y1)

/-- **The series as a word program**, for `A = arcA w ≤ F/8`. -/
theorem gThSer_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64) (hA : arcA w * 8 ≤ aF) :
    Spec ρ₀ (gThSer c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w))
      (fun o vs => LV vs o.1 7 (thSerXY w).1 ∧ LV vs o.2 7 (thSerXY w).2) := by
  unfold gThSer
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono hv⟩)
    fun d vs1 e1 ⟨_, hE, _, hm, _⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun A vs2 e2 hAl => ?_
  have hM1 : 1 ≤ arcM w := by unfold arcM; omega
  have hA192 : arcM w * 2 ^ (arcE w - 885) < 2 ^ 192 := by
    show arcA w < 2 ^ 192
    norm_num [aF] at hA; omega
  rw [gA_val hA192 hM1] at hAl
  set Av := arcA w with hAv
  have hAF : Av < 2 ^ 188 := by norm_num [aF] at hA; omega
  have hAA : Av * Av ≤ 2 ^ 188 * 2 ^ 188 := Nat.mul_le_mul hAF.le hAF.le
  have hAA' : Av * Av / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_le_of_lt hAA (by norm_num)
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6 hAA')
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono hv, hAl.mono hv⟩) fun U vs3 e3 hUl => ?_
  set Uv := Av * Av / 2 ^ (32 * 5 + 30) with hUv
  have hU64 : Uv * 64 ≤ aF := by
    have : Av * Av * 64 ≤ aF * aF := by
      have : Av * 8 * (Av * 8) ≤ aF * aF := Nat.mul_le_mul hA hA
      nlinarith only [this]
    have h1 : Uv * aF ≤ Av * Av := by rw [hUv]; exact Nat.div_mul_le_self _ _
    have h2 : Uv * 64 * aF ≤ aF * aF := by nlinarith only [h1, this]
    exact Nat.le_of_mul_le_mul_right h2 (by norm_num [aF])
  refine Spec.gen_step (gThHor_spec ρ₀ (c := c) hU64 (fun k => 2 * k) 11 0)
    (fun vs hv => ⟨hc.mono (by ext_tac), hUl.mono hv⟩) fun Hc vs4 e4 hHc => ?_
  refine Spec.gen_step (gThHor_spec ρ₀ (c := c) hU64 (fun k => 2 * k + 1) 11 0)
    (fun vs hv => ⟨hc.mono (by ext_tac), hUl.mono (by ext_tac)⟩) fun Hs vs5 e5 hHs => ?_
  refine Spec.emit_step (w := ow 128) (fun _ _ => rfl) fun c128 vs6 e6 h128 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (na := 1) (nb := 6) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), (LV.single h128 (by norm_num)).mono hv, hHc.mono (by ext_tac)⟩)
    fun X1 vs7 e7 hX1 => ?_
  have hHsb := thCRHor_le hU64 (fun k => 2 * k + 1) 11 0
  have hY : Av * thCRHor Uv (fun k => 2 * k + 1) 0 11 / 2 ^ (32 * 5 + 23) < 2 ^ (32 * 7) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Av * thCRHor Uv (fun k => 2 * k + 1) 0 11 ≤ 2 ^ 188 * (2 * aF) :=
          Nat.mul_le_mul hAF.le hHsb
      _ < _ := by norm_num [aF]
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 7 hY)
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono (by ext_tac), hHs.mono (by ext_tac)⟩)
    fun Y1 vs8 e8 hY1 => ?_
  refine Spec.ret fun vs hv => ⟨(hX1.mono (by ext_tac)).eq ?_, (hY1.mono hv).eq ?_⟩
  · simp only [thSerXY, ← hAv, aF]; ring
  · simp only [thSerXY, ← hAv, aF, hUv]

end Mathri.Sinh
