/-
The series accurate path of the correctly rounded binary64 `2^x - 1` on `2^-53 ≤ |x| < 23/256` as
a straight-line word program, proved to compute its Nat model: from the word `w` of `x`,
`A = ⌊arcA w·L/2^192⌋ ≈ |x|·log 2·2^190` (`atan`'s `gDec`, `gA`, `L = ⌊log 2·2^192⌋`), `tanh`'s
series on `A` (`Mathri.Sinh.gThHor`; `gSerXY`), `V = smV (arcS w) A` and `atan`'s output, one
program per sign (`gE2SP`, `gE2SN`) as in `expm1` (`Mathri.Expm1.gEmSP`).
-/
module

public import Mathri.Exp2m1.F64.CR.AccS
public import Mathri.Sinh.F64.CR.TanhLinSer
public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (aF arcA arcE arcM arcS arcOut gDec gDec_spec gA gA_spec gA_val arcE_lt arcM_lt gArcOut
  gArcOut_spec)
open Mathri.Sinh (thCRHor thCRHor_le thCRc thCRc_le gThHor)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊log 2·2^192⌋`. -/
def wL192 : ℕ := Mathri.Real.ln2N256 / 2 ^ 64

/-- `A ≈ |x|·log 2·2^190`, from the word `w` of `x`. -/
def e2A (w : ℕ) : ℕ := arcA w * wL192 / 2 ^ 192

/-- The output word of the series path. -/
def e2AccSW (w : ℕ) : ℕ := arcOut (smV (arcS w) (e2A w)) (arcS w)

private theorem gHor_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {u : List ℕ} {U : ℕ} (hU : U * 64 ≤ aF)
    (f : ℕ → ℕ) : ∀ m k,
      Spec ρ₀ (gThHor c u f k m) (fun vs => Cst vs c ∧ LV vs u 6 U)
        (fun o vs => LV vs o 6 (thCRHor U f k m))
  | 0, k => by
      unfold gThHor
      exact (gConst_spec ρ₀ (by norm_num)).conseq (fun _ _ => trivial) fun _ _ h => h
  | m + 1, k => by
      unfold gThHor
      refine Spec.start fun vs0 ⟨hc, hu⟩ => ?_
      refine Spec.gen_step (gHor_spec ρ₀ hU f m (k + 1))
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

/-- The 7 limbs of `X1` and `Y1` of `smXY A`, from the 6 limbs of `A`. -/
def gSerXY (c : ℕ × ℕ × ℕ) (A : List ℕ) : Gen (List ℕ × List ℕ) := do
  let U ⇐ Gen.noted "Hyperbolic series of A (6 limbs, scale 2^190): U = A^2, two Horner sums in"
    (Gen.noted "U"
      (gMulShr c A A 5 30 6))
  let Hc ⇐ gThHor c U (fun k => 2 * k) 0 11
  let Hs ⇐ gThHor c U (fun k => 2 * k + 1) 0 11
  let c128 ⇐ Gen.noted "\nX1 = 128 * Hc ~ cosh(A) * 2^197, Y1 = A * Hs ~ sinh(A) * 2^197"
    (Gen.emit (.const (ow 128)))
  let X1 ⇐ mulLimbs c.1 [c128] Hc
  let Y1 ⇐ gMulShr c A Hs 5 23 7
  return (X1, Y1)

theorem gSerXY_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {A : List ℕ} {Av : ℕ} (hA : Av * 8 ≤ aF) :
    Spec ρ₀ (gSerXY c A) (fun vs => Cst vs c ∧ LV vs A 6 Av)
      (fun o vs => LV vs o.1 7 (smXY Av).1 ∧ LV vs o.2 7 (smXY Av).2) := by
  unfold gSerXY
  refine Spec.start fun vs2 ⟨hc, hAl⟩ => ?_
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
  refine Spec.gen_step (gHor_spec ρ₀ (c := c) hU64 (fun k => 2 * k) 11 0)
    (fun vs hv => ⟨hc.mono (by ext_tac), hUl.mono hv⟩) fun Hc vs4 e4 hHc => ?_
  refine Spec.gen_step (gHor_spec ρ₀ (c := c) hU64 (fun k => 2 * k + 1) 11 0)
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
  · simp only [smXY, aF]; ring
  · simp only [smXY, aF, hUv]

/-- The 6 limbs of `e2A w`, from the word `xb` of `w`. -/
def gSerA (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (List ℕ) := do
  let d ⇐ Gen.noted "A = floor(|x| * log 2 * 2^190): decode x, multiply by floor(log 2 * 2^192)"
    (gDec c xb)
  let A0 ⇐ gA c d.2.1 d.2.2.2.1
  let Cl ⇐ constLimbs wL192 6
  gMulShr c A0 Cl 6 0 6

theorem wL192_lt : wL192 < 2 ^ 192 := by unfold wL192 Mathri.Real.ln2N256; norm_num

theorem gSerA_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64) (hA : arcA w < 2 ^ 192) :
    Spec ρ₀ (gSerA c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w)) (fun o vs => LV vs o 6 (e2A w)) := by
  unfold gSerA
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono hv⟩)
    fun d vs1 e1 ⟨_, hE, _, hm, _⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun A0 vs2 e2 hAl => ?_
  have hM1 : 1 ≤ arcM w := by unfold arcM; omega
  rw [gA_val hA hM1] at hAl
  refine Spec.gen_step (gConst_spec ρ₀ (c := wL192) (n := 6) wL192_lt) (fun _ _ => trivial)
    fun Cl vs3 e3 hCl => ?_
  have hb : arcM w * 2 ^ (arcE w - 885) * wL192 / 2 ^ (32 * 6 + 0) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hA wL192_lt.le (by positivity))
      (by norm_num)
  exact Spec.last (gMulShr_spec ρ₀ (c := c) (by norm_num) 6 (by norm_num) 6 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono (by ext_tac), hCl.mono hv⟩) fun _ _ _ h => h

/-- The series on `x > 0`, from the word `xb` of `x`. -/
def gE2SP (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Series path, x > 0: A = x*log 2 (scale 2^190), X1 ~ cosh A, Y1 ~ sinh A"
    (Gen.noted "(2^197)"
      (gCst))
  let A ⇐ gSerA c xb
  let o ⇐ gSerXY c A
  let T ⇐ Gen.noted "V = (Y1 + X1 - 2^197) / 2^7 ~ (2^x - 1) * 2^190, then convert to binary64"
    (constLimbs (2 ^ 197) 7)
  let Sm ⇐ gAdd c o.2 o.1
  let P ⇐ gSubSat c (Sm.take 7) T
  let V ⇐ gShr c P 0 7 6
  gArcOut c V c.2.2

/-- The series on `x < 0`, from the word `xb` of `x`. -/
def gE2SN (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Series path, x < 0: A = |x|*log 2 (scale 2^190), X1 ~ cosh A, Y1 ~ sinh A"
    (Gen.noted "(2^197)"
      (gCst))
  let A ⇐ gSerA c xb
  let o ⇐ gSerXY c A
  let T ⇐ Gen.noted "V = (Y1 + 2^197 - X1) / 2^7 ~ (1 - 2^x) * 2^190, then convert with a minus"
    (Gen.noted "sign"
      (constLimbs (2 ^ 197) 7))
  let Sm ⇐ gAdd c o.2 T
  let P ⇐ gSubSat c (Sm.take 7) o.1
  let V ⇐ gShr c P 0 7 6
  gArcOut c V c.2.1

/-- What the series needs of the word `w` of `x`. -/
structure E2SOK (w : ℕ) : Prop where
  lt : w < 2 ^ 64
  a192 : arcA w < 2 ^ 192
  a8 : e2A w * 8 ≤ aF
  x : (smXY (e2A w)).1 < 2 ^ 199
  y : (smXY (e2A w)).2 < 2 ^ 199
  v1 : 2 ^ 134 ≤ smV (arcS w) (e2A w)
  v2 : smV (arcS w) (e2A w) < 2 ^ 192

theorem gE2S_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : E2SOK w) :
    Spec ρ₀ (cond (arcS w) (gE2SN xb) (gE2SP xb)) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (e2AccSW w))) := by
  have hX := hok.x
  have hY := hok.y
  by_cases hs : arcS w = true
  · rw [hs]
    unfold gE2SN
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
    refine Spec.last (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := smV (arcS w) (e2A w)) true hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hone.mono hv⟩) fun _ _ _ h => ?_
    unfold e2AccSW; rw [hs]; rw [hs] at h; exact h
  · rw [Bool.eq_false_iff.2 hs]
    unfold gE2SP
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
    refine Spec.last (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := smV (arcS w) (e2A w)) false hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hz.mono hv⟩) fun _ _ _ h => ?_
    unfold e2AccSW; rw [Bool.eq_false_iff.2 hs] at h ⊢; exact h

end Mathri.Exp2m1
