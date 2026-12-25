/-
Stirling's value (`Mathri.Lgamma.stirV`) as a word program (`gStir`), from the word `a` of `|x|`,
the word `r` of `RN(1/|x|)` (the reciprocal's seed `ρ₀ = lgRho a r`), the limbs of `log y` and the
word `plus`: two Newton steps (`Mathri.Lgamma.gNewt`), Horner's scheme for the series, and `V` and
`E` of `L = V·2^E`. It is called as a C function (`Mathri.Lgamma.gStirC`).
-/
module

public import Mathri.Lgamma.F64.CR.LinNewt
public import Mathri.Lgamma.F64.CR.AccData

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The seed `ρ₀ ≈ 2^244/M` of the reciprocal of `|x| = M·2^E` (word `a`) from the word `r` of
`RN(1/|x|)`. -/
def lgRho (a r : ℕ) : ℕ := wM r * 2 ^ (wE r + wE a - 1906)

/-! ## The series -/

/-- The table of Stirling's coefficients. -/
def stirTab : List (BitVec 64) := coefTab [F64.CR.AccData.stir] 19 256

private theorem stir_data :
    decide (F64.CR.AccData.stir.length = 19 ∧ mbnd F64.CR.AccData.stir < 2 ^ 250 ∧
      0 ≤ hl2piW ∧ hl2piW < 2 ^ 195) = true := by
  decide +kernel

theorem stirTab_length : stirTab.length = 256 := coefTab_length _ _ _

/-- The end of `gStir`: `MA·2^E - B` cut to `2^(E - 192)` by the biased exponent `pe` of `y`, `bA` the
sign and the magnitude of `B`; then the word of `E`. -/
def gStirOut (c : ℕ × ℕ × ℕ) (MA : List ℕ) (pe k256 : ℕ) (bA : ℕ × List ℕ) : Gen (List ℕ) := do
  let k1075 ⇐ Gen.noted "y = M*2^Ew if the exponent is positive (MA then stays, B shifts down);" <|
    Gen.noted "otherwise Ew = 0 and MA is shifted down by mE" <|
    Gen.emit (.const (ow 1075))
  let Ew ⇐ gSubW c pe k1075
  let mE ⇐ gSubW c k1075 pe
  let MAs ⇐ gShrVar c MA mE 8
  let k193 ⇐ Gen.emit (.const (ow 193))
  let lt2 ⇐ Gen.emit (.ltu Ew k193)
  let eC ⇐ Gen.emit (.sel lt2 Ew k256)
  let Ba ⇐ gShrVar c bA.2 eC 8
  let Bs ⇐ gCneg c bA.1 Ba
  let V ⇐ gSSub c MAs Bs
  return V ++ [Ew]

/-- The start of `gStir`: the significand `M` of `y` (2 limbs), its biased exponent, and `ρ ≈ 2^244/M`
after two steps of Newton's iteration from `r = 1/y`. -/
def gStirRho (c : ℕ × ℕ × ℕ) (a r : ℕ) : Gen (List ℕ × ℕ × List ℕ) := do
  let p ⇐ Gen.noted "Stirling: L = y(log y - 1) -/+ log y/2 + log(2*pi)/2 + S(1/y), y=|x| >= 32" <|
    Gen.noted "(- for log Gamma(y), + for log Gamma(1 + y): plus = 1). L ~ V*2^(E - 192)." <|
    Gen.noted "p = significand M and biased exponent of y, M as two limbs" <|
    gME c a
  let M0 ⇐ Gen.emit (.and p.1 c.1)
  let M1 ⇐ Gen.emit (.shr p.1 32)
  let q ⇐ Gen.noted "\nfirst reciprocal rho0 ~ 2^244/M, from r = 1/y rounded" <|
    gME c r
  let R0 ⇐ Gen.emit (.and q.1 c.1)
  let R1 ⇐ Gen.emit (.shr q.1 32)
  let es ⇐ Gen.emit (.add q.2 p.2)
  let k1906 ⇐ Gen.emit (.const (ow 1906))
  let sh ⇐ gSubW c es k1906
  let pw ⇐ gPow2 c sh 8
  let P ⇐ mulLimbs c.1 [R0, R1] pw
  let ρ1 ⇐ Gen.noted "two Newton steps" <|
    gNewt c [M0, M1] (P.take 8)
  let ρ2 ⇐ gNewt c [M0, M1] ρ1
  return ([M0, M1], p.2, ρ2)

/-- Stirling's value: `V` (8 limbs) and the word of `E`. -/
def gStir (c : ℕ × ℕ × ℕ) (a r plus : ℕ) (ly : List ℕ) : Gen (List ℕ) := do
  let w ← gStirRho c a r
  let k1023 ⇐ Gen.noted "\n1/y in units of 2^-192: rho >> (exponent of y + 52)," <|
    Gen.noted "the shift at most 256" <|
    Gen.emit (.const (ow 1023))
  let s2 ⇐ gSubW c w.2.1 k1023
  let k256 ⇐ Gen.emit (.const (ow 256))
  let lt ⇐ Gen.emit (.ltu s2 k256)
  let m ⇐ Gen.emit (.sel lt s2 k256)
  let rl ⇐ gShrVar c w.2.2 m 8
  let u ⇐ Gen.noted "series S = (1/y)*H(1/y^2), Horner's scheme on 19 coefficients" <|
    gFmulC c c.2.2 rl rl
  let H ⇐ gFhor c stirTab c.2.2 c.2.2 u 0 18
  let S ⇐ gFmulC c c.2.2 rl H
  let half ⇐ Gen.noted "\nB = -/+ log(y)/2 - (log(2*pi)/2 + S), so that L = y(log y - 1) - B" <|
    gShr c ly 0 1 8
  let K0 ⇐ constLimbs hl2piW.toNat 8
  let K ⇐ gSAdd c K0 S
  let h ⇐ gCneg c plus half
  let B ⇐ gSSub c h K
  let bA ⇐ gAbs c B
  let one ⇐ Gen.noted "\nMA = M*(log y - 1), ie y(log y - 1) without the factor 2^(exponent)" <|
    constLimbs (2 ^ 192) 8
  let lm ⇐ gSSub c ly one
  let MA ⇐ mulLimbs c.1 w.1 lm
  gStirOut c MA w.2.1 k256 bA

/-- `stirV` in the terms the program computes. -/
private theorem stirV_eq {M : ℕ} {E : ℤ} {ρ₀ : ℕ} {ly : ℤ} {plus : Bool} {ρ : ℕ} {r S B : ℤ}
    (hρ : ρ = newt M (newt M ρ₀))
    (hr : r = if E + 52 < 256 then ((ρ / 2 ^ (E + 52).toNat : ℕ) : ℤ) else 0)
    (hS : S = fmul r (fhor (fmul r r) F64.CR.AccData.stir))
    (hB : B = (if plus then -(ly.tdiv 2) else ly.tdiv 2) - (hl2piW + S))
    (hE : -47 ≤ E) (hMA : 0 ≤ (M : ℤ) * (ly - 2 ^ 192)) :
    stirV M E ρ₀ ly plus = ((M : ℤ) * (ly - 2 ^ 192) / 2 ^ (-E).toNat -
        B.tdiv (2 ^ (if E.toNat < 193 then E.toNat else 256)), E.toNat) ∨
      (193 ≤ E.toNat ∧ stirV M E ρ₀ ly plus = ((M : ℤ) * (ly - 2 ^ 192), E.toNat)) := by
  have hu : stirV M E ρ₀ ly plus =
      (if E ≤ 0 then (((M : ℤ) * (ly - 2 ^ 192) * 2 ^ (192 + E).toNat).tdiv (2 ^ 192) - B, 0)
      else ((M : ℤ) * (ly - 2 ^ 192) -
        (B * (if E ≤ 192 then 2 ^ (192 - E).toNat else 0)).tdiv (2 ^ 192), E.toNat)) := by
    unfold stirV
    dsimp only
    rw [← hρ, ← hr, ← hS, ← hB]
  rw [hu]
  set MA := (M : ℤ) * (ly - 2 ^ 192) with hMAd
  by_cases h0 : E ≤ 0
  · left
    have e0 : E.toNat = 0 := by omega
    have e1 : (MA * 2 ^ (192 + E).toNat).tdiv (2 ^ 192) = MA / 2 ^ (-E).toNat := by
      have e2 : (2 : ℤ) ^ 192 = 2 ^ (-E).toNat * 2 ^ (192 + E).toNat := by
        rw [← pow_add]; congr 1; omega
      rw [Int.tdiv_eq_ediv_of_nonneg (mul_nonneg hMA (by positivity)), e2,
        Int.mul_ediv_mul_of_pos_left _ _ (by positivity)]
    rw [ite_eq_left h0, e1, e0]
    simp
  · have e0 : (-E).toNat = 0 := by omega
    rw [ite_eq_right h0, e0, pow_zero, Int.ediv_one]
    by_cases h1 : E ≤ 192
    · left
      have e2 : (B * 2 ^ (192 - E).toNat).tdiv (2 ^ 192) = B.tdiv (2 ^ E.toNat) := by
        have e3 : (2 : ℤ) ^ 192 = 2 ^ E.toNat * 2 ^ (192 - E).toNat := by
          rw [← pow_add]; congr 1; omega
        rw [e3, Int.mul_tdiv_mul_of_pos_left _ _ (by positivity)]
      rw [ite_eq_left h1, e2, ite_eq_left (show E.toNat < 193 by omega)]
    · right
      refine ⟨by omega, ?_⟩
      rw [ite_eq_right h1, mul_zero, Int.zero_tdiv, sub_zero]

private theorem tdiv_sign (B : ℤ) (n : ℕ) :
    (if decide (B < 0) then -((B.natAbs / 2 ^ n : ℕ) : ℤ) else ((B.natAbs / 2 ^ n : ℕ) : ℤ)) =
      B.tdiv (2 ^ n) := by
  have key : ((B.natAbs / 2 ^ n : ℕ) : ℤ) = ((B.natAbs : ℕ) : ℤ).tdiv (2 ^ n) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.natCast_ediv]; push_cast; rfl
  rw [key]
  by_cases h : B < 0
  · have e : (B.natAbs : ℤ) = -B := by omega
    simp only [h, decide_true, ↓reduceIte, e, Int.neg_tdiv, neg_neg]
  · have e : (B.natAbs : ℤ) = B := by omega
    simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, e]

private theorem exp_toNat (be : ℕ) : ((be : ℤ) - 1075 + 52).toNat = be - 1023 := by omega

private theorem exp_lt {be : ℕ} (h : 1028 ≤ be) : (be : ℤ) - 1075 + 52 < 256 ↔ be - 1023 < 256 := by
  omega

private theorem fmul_natAbs (z h : ℤ) : (fmul z h).natAbs = z.natAbs * h.natAbs / 2 ^ 192 := by
  rw [fmul_sign]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

/-- What `gStir` needs: `y = |x| = M·2^E ≥ 32` (word `a`), the seed from the word `r`, and `ly`
between `1` and `712` (as `log y`). -/
structure StirPre (a r : ℕ) (ly : ℤ) : Prop where
  a1 : a < 0x7ff0000000000000
  a0 : 0x4040000000000000 ≤ a
  r1 : r < 2 ^ 63
  ρ : |((wM a : ℤ) * lgRho a r) - 2 ^ 244| ≤ 2 ^ 194
  ly0 : 2 ^ 192 ≤ ly
  ly1 : ly ≤ 712 * 2 ^ 192

/-- **The end**, on `MA ≥ 0` and `|B| ≤ 2^248`: `⌊MA/2^-E⌋ - B/2^E`, `B/2^E` as `0` from `E = 193` on. -/
theorem gStirOut_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {MAl : List ℕ} {pe k256 : ℕ}
    {bA : ℕ × List ℕ} {MA B : ℤ} {be : ℕ} (hbe : 1028 ≤ be ∧ be < 2047) (hMA0 : 0 ≤ MA)
    (hMAb : MA < 2 ^ 255 - 2 ^ 249) (hBn : B.natAbs ≤ 2 ^ 248) :
    Spec ρ₀ (gStirOut c MAl pe k256 bA)
      (fun vs => Cst vs c ∧ LV vs MAl 10 MA.toNat ∧ Has vs pe (ow be) ∧ Has vs k256 (ow 256) ∧
        Has vs bA.1 (ow (if decide (B < 0) then 1 else 0)) ∧ LV vs bA.2 8 B.natAbs)
      (fun o vs => ∃ (V : List ℕ) (e : ℕ), o = V ++ [e] ∧
        SV vs V (MA / 2 ^ (-((be : ℤ) - 1075)).toNat - B.tdiv (2 ^
          (if ((be : ℤ) - 1075).toNat < 193 then ((be : ℤ) - 1075).toNat else 256))) ∧
        Has vs e (ow ((be : ℤ) - 1075).toNat) ∧
        ((be : ℤ) - 1075 < 0 → |MA / 2 ^ (-((be : ℤ) - 1075)).toNat - B.tdiv (2 ^
          (if ((be : ℤ) - 1075).toNat < 193 then ((be : ℤ) - 1075).toNat else 256))| ≤
            2 ^ 254 + 2 ^ 248)) := by
  set E : ℤ := (be : ℤ) - 1075 with hEd
  unfold gStirOut
  refine Spec.start fun vs0 ⟨hc, hMAl, pE, h256, b1, b2⟩ => ?_
  refine Spec.emit_step (w := ow 1075) (fun _ _ => rfl) fun k1075 vs30 e30 h1075 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := pe) (b := k1075) (A := be) (B := 1075)
      (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), pE.mono (by ext_tac), h1075.mono hv⟩)
    fun Ew vs31 e31 hEw => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := k1075) (b := pe) (A := 1075) (B := be)
      (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), h1075.mono (by ext_tac), pE.mono (by ext_tac)⟩)
    fun mEw vs32 e32 hmEw => ?_
  have hEn : be - 1075 = E.toNat := by omega
  have hmEn : 1075 - be = (-E).toNat := by omega
  rw [hEn] at hEw
  rw [hmEn] at hmEw
  have hMAsb : MA.toNat / 2 ^ (-E).toNat < 2 ^ 255 := by
    refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
    have : MA < 2 ^ 255 := lt_trans hMAb (by norm_num)
    omega
  refine Spec.gen_step (gShrVar_spec ρ₀ (c := c) (X := MAl) (s := mEw) (S := (-E).toNat)
      (nx := 2 + 8) (V := MA.toNat) (n := 8) (by omega) (by norm_num) (by norm_num)
      (lt_trans hMAsb (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMAl.mono (by ext_tac), hmEw.mono hv⟩)
    fun MAs vs33 e33 hMAs => ?_
  set MS : ℤ := MA / 2 ^ (-E).toNat with hMS
  have hMSn : ((MA.toNat / 2 ^ (-E).toNat : ℕ) : ℤ) = MS := by
    rw [hMS, Int.natCast_ediv, Int.toNat_of_nonneg hMA0]; push_cast; rfl
  have hMSS : SV vs33 MAs MS := (SV.ofNat hMAs hMAsb).eq hMSn
  refine Spec.emit_step (w := ow 193) (fun _ _ => rfl) fun k193 vs34 e34 h193 => ?_
  have hEb : E.toNat < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if E.toNat < 193 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hEw.mono (by ext_tac)) (h193.mono hv), ow_ltu hEb (by norm_num)])
    fun lt2 vs35 e35 hlt2 => ?_
  set eC := if E.toNat < 193 then E.toNat else 256 with heC
  refine Spec.emit_step (w := ow eC)
    (fun vs hv => by
      rw [sem_sel (hlt2.mono hv) (hEw.mono (by ext_tac)) (h256.mono (by ext_tac)), heC]
      by_cases c : E.toNat < 193
      · rw [ite_eq_left c, ite_eq_left c, ite_eq_left (by decide)]
      · rw [ite_eq_right c, ite_eq_right c, ite_eq_right (by decide)])
    fun eCw vs36 e36 heCw => ?_
  have heC256 : eC ≤ 256 := by rw [heC]; split_ifs <;> omega
  have hBsb : B.natAbs / 2 ^ eC < 2 ^ 255 :=
    lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) hBn)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  refine Spec.gen_step (gShrVar_spec ρ₀ (c := c) (X := bA.2) (s := eCw) (S := eC) (nx := 8)
      (V := B.natAbs) (n := 8) heC256 (by norm_num) (by norm_num)
      (lt_trans hBsb (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), b2.mono (by ext_tac), heCw.mono hv⟩)
    fun Ba vs37 e37 hBa => ?_
  refine Spec.gen_step (gCneg_mag_spec ρ₀ (c := c) (s := bA.1) (b := decide (B < 0)) (x := Ba)
      (n := B.natAbs / 2 ^ eC) hBsb)
    (fun vs hv => ⟨hc.mono (by ext_tac), b1.mono (by ext_tac), hBa.mono hv⟩)
    fun Bs vs38 e38 hBs => ?_
  have hBsS : SV vs38 Bs (B.tdiv (2 ^ eC)) := hBs.eq (tdiv_sign B eC)
  have hBt : |B.tdiv (2 ^ eC)| ≤ 2 ^ 248 := by
    have e : (B.tdiv (2 ^ eC)).natAbs = B.natAbs / 2 ^ eC := by
      rw [← tdiv_sign]; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [Int.abs_eq_natAbs, e]
    exact_mod_cast le_trans (Nat.div_le_self _ _) hBn
  have hMS0 : 0 ≤ MS := Int.ediv_nonneg hMA0 (by positivity)
  have hMSb : MS < 2 ^ 255 - 2 ^ 249 := lt_of_le_of_lt (Int.ediv_le_self _ hMA0) hMAb
  have hVb : |MS - B.tdiv (2 ^ eC)| < 2 ^ 255 := by
    have h1 := abs_le.1 hBt
    have h2 : (2 : ℤ) ^ 248 < 2 ^ 249 := by norm_num
    rw [abs_lt]; constructor <;> omega
  refine Spec.gen_step (gSSub_spec ρ₀ (c := c) (x := MAs) (y := Bs) (a := MS)
      (b := B.tdiv (2 ^ eC)) hVb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hMSS.mono (by ext_tac), hBsS.mono hv⟩)
    fun Vl vs39 e39 hVl => ?_
  refine Spec.ret fun vs hv => ⟨Vl, Ew, rfl, hVl.mono hv, hEw.mono (by ext_tac), fun hneg => ?_⟩
  have hMS2 : MS ≤ 2 ^ 254 := by
    have h2 : (2 : ℤ) ≤ 2 ^ (-E).toNat := by
      have : 1 ≤ (-E).toNat := by clear * - hneg hEd; omega
      exact le_self_pow₀ (by norm_num) (by omega)
    have h3 : MS ≤ MA / 2 := by
      rw [hMS, Int.le_ediv_iff_mul_le (by norm_num)]
      have h4 := Int.ediv_mul_le MA (b := 2 ^ (-E).toNat) (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_left h2 (Int.ediv_nonneg hMA0 (by positivity))) h4
    have h5 : MA < 2 ^ 255 := lt_trans hMAb (by norm_num)
    clear * - h3 h5; omega
  have h1 := abs_le.1 hBt
  change |MS - B.tdiv (2 ^ eC)| ≤ 2 ^ 254 + 2 ^ 248
  rw [abs_le]; constructor <;> (clear * - h1 hMS2 hMS0; omega)

/-- **The start**, with `r = R` close to `1/y`. -/
private theorem gStirRho_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a r A R : ℕ} (hA63 : A < 2 ^ 63)
    (hr1 : R < 2 ^ 63) (hM0 : 2 ^ 52 ≤ wM A) (hbeb : 1028 ≤ wE A ∧ wE A < 2047)
    (hρ : |((wM A : ℤ)) * lgRho A R - 2 ^ 244| ≤ 2 ^ 194) :
    Spec ρ₀ (gStirRho c a r) (fun vs => Cst vs c ∧ Has vs a (ow A) ∧ Has vs r (ow R))
      (fun o vs => LV vs o.1 2 (wM A) ∧ Has vs o.2.1 (ow (wE A)) ∧
        LV vs o.2.2 8 (newt (wM A) (newt (wM A) (lgRho A R))) ∧
        newt (wM A) (newt (wM A) (lgRho A R)) < 2 ^ 193) := by
  have hM := wM_lt A
  set M := wM A with hMd
  set be := wE A with hbed
  have hwER : wE R < 2048 := by unfold wE; omega
  have hRM := wM_lt R
  set ρz := lgRho A R with hρz
  have hρz' : ρz = wM R * 2 ^ (wE R + be - 1906) := rfl
  have hMρ0 : M * ρz ≤ 2 ^ 244 + 2 ^ 194 := by
    have h1 := (abs_le.1 hρ).2
    have : (M : ℤ) * ρz ≤ 2 ^ 244 + 2 ^ 194 := by omega
    exact_mod_cast this
  have hρz193 : ρz < 2 ^ 193 := by
    by_contra hc
    have h1 : 2 ^ 52 * 2 ^ 193 ≤ M * ρz := Nat.mul_le_mul hM0 (by omega)
    have h2 := le_trans h1 hMρ0
    norm_num at h2
  have hρz200 : ρz < 2 ^ 200 := lt_trans hρz193 (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have he0 : |(2 : ℤ) ^ 244 - (M * ρz : ℕ)| ≤ 2 ^ 200 := by
    rw [abs_sub_comm, Nat.cast_mul]
    exact le_trans hρ (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set ρ1 := newt M ρz with hρ1d
  set ρ2 := newt M ρ1 with hρ2d
  have hsh : wE R + be - 1906 < 2 ^ 32 := by omega
  unfold gStirRho
  refine Spec.start fun vs0 ⟨hc, ha, hr⟩ => ?_
  refine Spec.gen_step (gME_spec ρ₀ (c := c) (a := a) hA63) (fun vs hv => ⟨hc.mono hv, ha.mono hv⟩)
    fun p vs1 e1 ⟨pM, pE⟩ => ?_
  rw [← hMd] at pM
  rw [← hbed] at pE
  refine gPair_spec ρ₀ (M := M) (by omega) (hc.mono e1) pM fun M0 M1 vs2 e2 hML => ?_
  refine Spec.gen_step (gME_spec ρ₀ (c := c) (a := r) hr1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono (by ext_tac)⟩) fun q vs3 e3 ⟨qM, qE⟩ => ?_
  refine gPair_spec ρ₀ (M := wM R) (by omega) (hc.mono (by ext_tac)) qM fun R0 R1 vs4 e4 hRL => ?_
  refine Spec.emit_step (w := ow (wE R + be))
    (fun vs hv => by rw [sem_add (qE.mono (by ext_tac)) (pE.mono (by ext_tac)), ow_add])
    fun es vs5 e5 hes => ?_
  refine Spec.emit_step (w := ow 1906) (fun _ _ => rfl) fun k1906 vs6 e6 h1906 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := es) (b := k1906) (A := wE R + be) (B := 1906)
      (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hes.mono (by ext_tac), h1906.mono hv⟩)
    fun sh vs7 e7 hshw => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := sh) (S := wE R + be - 1906) hsh 8
      (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hshw.mono hv⟩) fun pw vs8 e8 hpw => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := c.1) [R0, R1] pw (by rw [hpw.2.1]; norm_num))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), Limbs.mono hRL.1 (by ext_tac), Limbs.mono hpw.1 hv⟩)
    fun P vs9 e9 ⟨x1, x2, x3⟩ => ?_
  have hP : LV vs9 P 10 (wM R * (2 ^ (wE R + be - 1906) % 2 ^ (32 * 8))) :=
    ⟨x1, by rw [x2, hpw.2.1]; rfl, by
      rw [x3, lval_mono hRL.1 (by ext_tac : Ext vs4 vs9), lval_mono hpw.1 e9, hRL.2.2, hpw.2.2]⟩
  have hρ0 : LV vs9 (P.take 8) 8 ρz := by
    refine (LV.takeMod hP 8 (by norm_num)).eq ?_
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hρz', Nat.mod_eq_of_lt]
    exact lt_trans hρz193 (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  refine Spec.gen_step (gNewt_spec ρ₀ (c := c) (Ml := [M0, M1]) (ρl := P.take 8) hM0 hM hρz200 he0)
    (fun vs hv => ⟨hc.mono (by ext_tac), hML.mono (by ext_tac), hρ0.mono hv⟩)
    fun ρ1l vs10 e10 ⟨n1, n2, n3⟩ => ?_
  rw [← hρ1d] at n1 n2 n3
  refine Spec.gen_step (gNewt_spec ρ₀ (c := c) (Ml := [M0, M1]) (ρl := ρ1l) hM0 hM
      (lt_trans n2 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
      (le_trans n3 (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hML.mono (by ext_tac), n1.mono hv⟩)
    fun ρ2l vs11 e11 ⟨m1, m2, m3⟩ => ?_
  rw [← hρ2d] at m1 m2 m3
  exact Spec.ret fun vs hv => ⟨hML.mono (by ext_tac), pE.mono (by ext_tac), m1.mono hv, m2⟩

theorem gStir_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a r plus : ℕ} {lyl : List ℕ} {A R : ℕ}
    {ly : ℤ} {pl : Bool} (h : StirPre A R ly) :
    Spec ρ₀ (gStir c a r plus lyl)
      (fun vs => Cst vs c ∧ Has vs a (ow A) ∧ Has vs r (ow R) ∧
        Has vs plus (ow (if pl then 1 else 0)) ∧ SV vs lyl ly)
      (fun o vs => ∃ (V : List ℕ) (e : ℕ), o = V ++ [e] ∧
        SV vs V (stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).1 ∧
        Has vs e (ow (stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).2) ∧
        ((wE A : ℤ) - 1075 < 0 →
          |(stirV (wM A) ((wE A : ℤ) - 1075) (lgRho A R) ly pl).1| ≤ 2 ^ 254 + 2 ^ 248)) := by
  obtain ⟨ha1, ha0, hr1, hρ, hly0, hly1⟩ := h
  have hbe : 1028 ≤ A / 2 ^ 52 := by omega
  have hbe1 : A / 2 ^ 52 < 2047 := by omega
  have hwE : wE A = A / 2 ^ 52 := by unfold wE; omega
  have hM0 : 2 ^ 52 ≤ wM A := by
    unfold wM; rw [ite_eq_right (show A / 2 ^ 52 ≠ 0 by omega)]; omega
  have hM := wM_lt A
  set M := wM A with hMd
  set be := wE A with hbed
  have hbeb : 1028 ≤ be ∧ be < 2047 := by omega
  have hA63 : A < 2 ^ 63 := by omega
  set ρz := lgRho A R with hρz
  set ρ1 := newt M ρz with hρ1d
  set ρ2 := newt M ρ1 with hρ2d
  have hρ2b : ρ2 < 2 ^ 193 → True := fun _ => trivial
  set E : ℤ := (be : ℤ) - 1075 with hEd
  have hE47 : -47 ≤ E := by omega
  set s2 := be - 1023 with hs2
  set m := if s2 < 256 then s2 else 256 with hm
  set rN : ℕ := ρ2 / 2 ^ m with hrN
  have hsd := of_decide_eq_true stir_data
  obtain ⟨hslen, hsb, hhl0, hhl1⟩ := hsd
  have htl : stirTab.length = 256 := stirTab_length
  unfold gStir
  refine Spec.start fun vs0 ⟨hc, ha, hr, hpl, hlyS⟩ => ?_
  refine Spec.gen_step (gStirRho_spec ρ₀ (c := c) (a := a) (r := r) hA63 hr1 hM0 hbeb hρ)
    (fun vs hv => ⟨hc.mono hv, ha.mono hv, hr.mono hv⟩) fun w vs11 e11 ⟨hML, pE, m1, m2⟩ => ?_
  rw [← hMd] at hML
  rw [← hbed] at pE
  rw [← hMd, ← hρz, ← hρ1d, ← hρ2d] at m1 m2
  refine Spec.emit_step (w := ow 1023) (fun _ _ => rfl) fun k1023 vs12 e12 h1023 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := w.2.1) (b := k1023) (A := be) (B := 1023)
      (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), pE.mono (by ext_tac), h1023.mono hv⟩)
    fun s2w vs13 e13 hs2w => ?_
  rw [← hs2] at hs2w
  refine Spec.emit_step (w := ow 256) (fun _ _ => rfl) fun k256 vs14 e14 h256 => ?_
  have hs2b : s2 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if s2 < 256 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hs2w.mono (by ext_tac)) (h256.mono hv), ow_ltu hs2b (by norm_num)])
    fun lt vs15 e15 hlt => ?_
  refine Spec.emit_step (w := ow m)
    (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (hs2w.mono (by ext_tac)) (h256.mono (by ext_tac)), hm]
      by_cases c : s2 < 256
      · rw [ite_eq_left c, ite_eq_left c, ite_eq_left (by decide)]
      · rw [ite_eq_right c, ite_eq_right c, ite_eq_right (by decide)])
    fun mw vs16 e16 hmw => ?_
  have hm256 : m ≤ 256 := by rw [hm]; split_ifs <;> omega
  have hm5 : 5 ≤ m := by rw [hm]; split_ifs <;> omega
  have hrN188 : rN < 2 ^ 188 := by
    rw [hrN, Nat.div_lt_iff_lt_mul (by positivity)]
    refine lt_of_lt_of_le m2 ?_
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Spec.gen_step (gShrVar_spec ρ₀ (c := c) (X := w.2.2) (s := mw) (S := m) (nx := 8) (V := ρ2)
      (n := 8) hm256 (by norm_num) (by norm_num)
      (lt_trans hrN188 (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), m1.mono (by ext_tac), hmw.mono hv⟩)
    fun rl vs17 e17 hrl => ?_
  rw [← hrN] at hrl
  set rz : ℤ := (rN : ℤ) with hrz
  have hrS : SV vs17 rl rz :=
    SV.ofNat hrl (lt_trans hrN188 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have hrabs : rz.natAbs = rN := by rw [hrz, Int.natAbs_natCast]
  have hrpos : ¬ rz < 0 := by rw [hrz]; omega
  have hz0 : Has vs17 c.2.2 (ow (if decide (rz < 0) then 1 else 0)) := by
    rw [decide_eq_false hrpos]
    exact hc.2.2.mono (by ext_tac)
  set u := fmul rz rz with hud
  have hun : u.natAbs ≤ 2 ^ 184 := by
    rw [hud, fmul_natAbs, hrabs]
    refine Nat.div_le_of_le_mul (le_trans (Nat.mul_le_mul hrN188.le hrN188.le) ?_)
    rw [← Nat.pow_add, ← Nat.pow_add]
  have hu0 : 0 ≤ u := by
    rw [hud, fmul_sign, hrabs]
    simp only [hrpos, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    exact Int.natCast_nonneg _
  refine Spec.gen_step (gFmulC_spec ρ₀ (c := c) (sz := c.2.2) (az := rl) (H := rl) (z := rz)
      (h := rz)
      (by
        rw [hrabs]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hrN188 hrN188)
          (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hz0.mono hv, hrl.mono hv |>.eq hrabs.symm, hrS.mono hv⟩)
    fun ul vs18 e18 hul => ?_
  rw [← hud] at hul
  have hul8 : LV vs18 ul 8 u.natAbs := (hul.nat hu0).eq (by omega)
  have hu192 : u.natAbs ≤ 2 ^ 192 := le_trans hun (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hz1 : Has vs18 c.2.2 (ow (if decide (u < 0) then 1 else 0)) := by
    rw [decide_eq_false (by omega : ¬ u < 0)]; exact hc.2.2.mono (by ext_tac)
  have hz2 : Has vs18 c.2.2 (ow 0) := hc.2.2.mono (by ext_tac)
  refine Spec.gen_step (gFhor_spec ρ₀ (c := c) (ws := stirTab) (coefTab_lt _ _ _) (by omega)
      (base := c.2.2) (sz := c.2.2) (B := ow 0) (az := ul) hu192 F64.CR.AccData.stir 18 0 hslen
      (by rw [ow_toNat (by norm_num)]; omega) (fun j hj => by
        rw [ow_toNat (by norm_num), show 0 + 0 + 8 * j = 8 * (19 * 0 + j) by ring]
        unfold stirTab
        rw [coefTab_val _ (by norm_num) (by omega) (by norm_num)]
        rfl)
      (lt_trans hsb (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
    (fun vs hv => ⟨hc.mono (by ext_tac), hz2.mono hv, hz1.mono hv, hul8.mono hv⟩)
    fun Hl vs19 e19 hH => ?_
  set H := fhor u F64.CR.AccData.stir with hHd
  have hHb : H.natAbs < 2 ^ 250 := by rw [hHd]; exact lt_of_le_of_lt (fhor_abs_le hu192 _) hsb
  clear_value H
  refine Spec.gen_step (gFmulC_spec ρ₀ (c := c) (sz := c.2.2) (az := rl) (H := Hl) (z := rz) (h := H)
      (by
        rw [hrabs]
        refine lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hrN188 hHb) ?_
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hz0.mono (by ext_tac), (hrl.mono (by ext_tac)).eq
        hrabs.symm,
      hH.mono hv⟩) fun Sl vs20 e20 hSl => ?_
  set S := fmul rz H with hSd
  have hSb : S.natAbs ≤ 2 ^ 246 := by
    rw [hSd, fmul_natAbs, hrabs]
    refine Nat.div_le_of_le_mul (le_trans (Nat.mul_le_mul hrN188.le hHb.le) ?_)
    rw [← Nat.pow_add, ← Nat.pow_add]
  have hlypos : 0 ≤ ly := le_trans (by positivity) hly0
  have hlyl := hlyS.nat hlypos
  have hlyn : ly.toNat / 2 ^ (32 * 0 + 1) < 2 ^ (32 * 8) := by
    refine lt_of_le_of_lt (Nat.div_le_self _ _) hlyl.lt
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := lyl) (nx := 8) (vx := ly.toNat) 0 (r := 1)
      (by norm_num) 8 hlyn)
    (fun vs hv => ⟨hc.mono (by ext_tac), hlyl.mono (by ext_tac)⟩) fun hf vs21 e21 hhf => ?_
  set half := ly.tdiv 2 with hhalf
  have hhalfv : half = ((ly.toNat / 2 ^ (32 * 0 + 1) : ℕ) : ℤ) := by
    rw [hhalf, Int.tdiv_eq_ediv_of_nonneg hlypos]; omega
  have hhalfb : 0 ≤ half ∧ half ≤ 356 * 2 ^ 192 := by
    rw [hhalf, Int.tdiv_eq_ediv_of_nonneg hlypos]; omega
  have hhfS : SV vs21 hf half := by
    rw [hhalfv]
    refine SV.ofNat hhf ?_
    have := hhalfb.2
    rw [hhalfv] at this
    exact_mod_cast lt_of_le_of_lt this (show (356 : ℤ) * 2 ^ 192 < 2 ^ 255 by norm_num)
  have hl2n : hl2piW.toNat < 2 ^ (32 * 8) := by
    have : hl2piW.toNat < 2 ^ 195 := by omega
    exact lt_trans this (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  refine Spec.gen_step (gConst_spec ρ₀ (c := hl2piW.toNat) (n := 8) hl2n) (fun _ _ => trivial)
    fun K0 vs22 e22 hK0 => ?_
  have hK0S : SV vs22 K0 hl2piW := by
    have := SV.ofNat hK0 (show hl2piW.toNat < 2 ^ 255 by
      have : hl2piW.toNat < 2 ^ 195 := by omega
      exact lt_trans this (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    exact this.eq (Int.toNat_of_nonneg hhl0)
  have hSabs : |S| ≤ 2 ^ 246 := by rw [Int.abs_eq_natAbs]; exact_mod_cast hSb
  have hKb : |hl2piW + S| ≤ 2 ^ 247 := by
    have h1 : |hl2piW| ≤ 2 ^ 195 := by rw [abs_of_nonneg hhl0]; exact hhl1.le
    exact le_trans (abs_add_le _ _) (le_trans (add_le_add h1 hSabs) (by norm_num))
  refine Spec.gen_step (gSAdd_spec ρ₀ (c := c) (x := K0) (y := Sl) (a := hl2piW) (b := S)
      (lt_of_le_of_lt hKb (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hK0S.mono hv, hSl.mono (by ext_tac)⟩)
    fun Kl vs23 e23 hKl => ?_
  refine Spec.gen_step (gCneg_spec ρ₀ (c := c) (s := plus) (b := pl) (x := hf) (a := half))
    (fun vs hv => ⟨hc.mono (by ext_tac), hpl.mono (by ext_tac), hhfS.mono (by ext_tac)⟩)
    fun hl vs24 e24 hhl => ?_
  set B := (if pl then -half else half) - (hl2piW + S) with hBd
  have hBb : |B| ≤ 2 ^ 248 := by
    have h1 : |if pl then -half else half| ≤ 2 ^ 202 := by
      have h2 : |half| ≤ 2 ^ 202 := by
        rw [abs_of_nonneg hhalfb.1]; exact le_trans hhalfb.2 (by norm_num)
      split_ifs
      · rwa [abs_neg]
      · exact h2
    exact le_trans (abs_sub _ _) (le_trans (add_le_add h1 hKb) (by norm_num))
  refine Spec.gen_step (gSSub_spec ρ₀ (c := c) (x := hl) (y := Kl)
      (a := if pl then -half else half) (b := hl2piW + S)
      (lt_of_le_of_lt hBb (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hhl.mono (by ext_tac), hKl.mono (by ext_tac)⟩)
    fun Bl vs25 e25 hBl => ?_
  rw [← hBd] at hBl
  refine Spec.gen_step (gAbs_spec ρ₀ (c := c) (x := Bl) (a := B))
    (fun vs hv => ⟨hc.mono (by ext_tac), hBl.mono hv⟩) fun bA vs26 e26 ⟨b1, b2⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 192) (n := 8)
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (fun _ _ => trivial)
    fun one vs27 e27 hone => ?_
  have honeS : SV vs27 one (2 ^ 192) := by
    have := SV.ofNat hone (Nat.pow_lt_pow_right (by norm_num) (by norm_num : 192 < 255))
    exact this.eq (by norm_num)
  have hlm0 : 0 ≤ ly - 2 ^ 192 := by omega
  have hlmb : |ly - 2 ^ 192| < 2 ^ 255 := by
    rw [abs_of_nonneg hlm0]
    exact lt_of_le_of_lt (le_trans (sub_le_self _ (by positivity)) hly1) (by norm_num)
  refine Spec.gen_step (gSSub_spec ρ₀ (c := c) (x := lyl) (y := one) (a := ly) (b := 2 ^ 192) hlmb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hlyS.mono (by ext_tac), honeS.mono hv⟩)
    fun lm vs28 e28 hlm => ?_
  have hlmv := hlm.nat hlm0
  set MA : ℤ := (M : ℤ) * (ly - 2 ^ 192) with hMAd
  have hMA0 : 0 ≤ MA := mul_nonneg (Int.natCast_nonneg _) hlm0
  have hMAb : MA < 2 ^ 255 - 2 ^ 249 := by
    have h1 : MA ≤ 2 ^ 53 * (712 * 2 ^ 192) := by
      have hM' : (M : ℤ) ≤ 2 ^ 53 := by exact_mod_cast hM.le
      exact mul_le_mul hM' (le_trans (sub_le_self _ (by positivity)) hly1) hlm0 (by positivity)
    exact lt_of_le_of_lt h1 (by norm_num)
  have hMAn : MA.toNat = M * (ly - 2 ^ 192).toNat := by
    rw [hMAd, Int.toNat_mul (Int.natCast_nonneg _) hlm0, Int.toNat_natCast]
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (a := w.1) (b := lm) (na := 2) (nb := 8)
      (va := M) (vb := (ly - 2 ^ 192).toNat) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hML.mono (by ext_tac), hlmv.mono hv⟩)
    fun MAl vs29 e29 hMAl => ?_
  rw [← hMAn] at hMAl
  have hBn : B.natAbs ≤ 2 ^ 248 := by rw [Int.abs_eq_natAbs] at hBb; exact_mod_cast hBb
  have hrdef : rz = if E + 52 < 256 then ((ρ2 / 2 ^ (E + 52).toNat : ℕ) : ℤ) else 0 := by
    have e1 : (E + 52).toNat = s2 := by rw [hEd, hs2]; exact exp_toNat be
    have e2 : (E + 52 < 256) ↔ s2 < 256 := by rw [hEd, hs2]; exact exp_lt hbeb.1
    rw [hrz, hrN, hm, e1]
    by_cases c : s2 < 256
    · rw [ite_eq_left (e2.2 c), ite_eq_left c]
    · rw [ite_eq_right (fun x => c (e2.1 x)), ite_eq_right c,
        Nat.div_eq_of_lt (lt_trans m2 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))]
      rfl
  have hfin := stirV_eq (M := M) (E := E) (ρ₀ := ρz) (ly := ly) (plus := pl) (ρ := ρ2) (r := rz)
    (S := S) (B := B) (by rw [hρ2d, hρ1d]) hrdef (by rw [hSd, hHd, hud]) hBd hE47 hMA0
  refine Spec.last (gStirOut_spec ρ₀ (c := c) (MA := MA) (B := B) hbeb hMA0 hMAb hBn)
    (fun vs hv => ⟨hc.mono (by ext_tac), hMAl.mono hv, pE.mono (by ext_tac), h256.mono (by ext_tac),
      b1.mono (by ext_tac), b2.mono (by ext_tac)⟩) fun o vs _ ⟨V, e, ho, hV, he, hb⟩ => ?_
  have hB2 : 193 ≤ E.toNat → B.tdiv (2 ^ (if E.toNat < 193 then E.toNat else 256)) = 0 := fun h => by
    rw [ite_eq_right (not_lt.2 h), ← tdiv_sign, Nat.div_eq_of_lt (lt_of_le_of_lt hBn
      (Nat.pow_lt_pow_right (by norm_num) (by norm_num))), Nat.cast_zero, neg_zero, ite_self]
  refine ⟨V, e, ho, ?_⟩
  rcases hfin with hfin | ⟨h193', hfin⟩
  · rw [hfin]; exact ⟨hV, he, hb⟩
  · have e0 : (-E).toNat = 0 := by clear * - h193'; omega
    rw [hfin]
    refine ⟨hV.eq ?_, he, fun hneg => ?_⟩
    · rw [← hEd, hB2 h193', e0, pow_zero, Int.ediv_one, sub_zero]
    · exfalso; clear * - h193' hneg; omega

end Mathri.Lgamma
