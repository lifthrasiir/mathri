/-
The accurate tiny path of the binary64 `atan2pi_cr` and `atan2pi_in` (`x > 0`, `Q = a/b ≤ 2^-55`)
as one straight-line word program (`gA2pTinyG`) on the words `wa` of `a1` (`a`, or `a·2^64` when `a`
is subnormal), `wb` of `b` and the flag `s` of that scaling, proved to compute the model `a2tOut`
(`gA2pTinyX_run`). With `P = Ma/Mb ∈ (1/2, 2)` the ratio of the significands and
`d = Eb + 64·s - Ea` (`Q = P·2^-d`):

    R  = bRec(Mb·2^200) ≈ 2^308/Mb                 (`Mathri.Atan2.bRec`, five Newton steps)
    r  = ⌊Ma·R/2^54⌋ ≈ P·2^254                     within 19
    ρ  = 32·Mb - r·Mb mod 2^64                      the remainder Ma·2^254 + 32·Mb - r·Mb, exactly
    δ  = ⌊ρ·R/2^276⌋ ≈ ρ·2^32/Mb
    q  = (r - 32)·2^32 + δ ≈ P·2^286                within 2
    M0 = ⌊q·IP/2^283⌋ ≈ (P/π)·2^260                 (`IP = ⌊2^257/π⌋`)
    Z  = ⌊r²·2^S/2^516⌋ ≈ Q²·2^256,  S = 264 - 2·min(d, 130)
    G  = ⌊Z·⌊2^256/3⌋/2^256⌋ - ⌊Z²·⌊2^256/5⌋/2^512⌋ ≈ (Q²/3 - Q⁴/5)·2^256
    M  = M0 - ⌊M0·G/2^256⌋ ≈ (arctan(Q)/(πQ))·P·2^260
    k  = [M < 2^259] + [M < 2^258],  N = ⌊M·2^k/8⌋ ∈ [2^256, 2^257)

and the output `out` (`Mathri.Pow.gPOut` for `cr`, `gPOutIn` for `_in`) on `R = N - 2^256` and
`ie' = 2047 + Ea - Eb - 64·s - k` (`0` below), where `N·2^(ie' - 2304) ≈ arctan(Q)/π`.

The model keeps every reduction modulo the width of its limbs (`% 2^(32n)`), so the program computes
it on every input; `Mathri.Atanpi.Atan2TinyAcc` proves the reductions vanish on the tiny range.
-/
module

public import Mathri.Atan2.F64.CR.LinRot
public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Pow.F64.IN.LinOut
public import Mathri.Atanpi.F64.Atan2AccOut

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.Atan Mathri.Atan2 Mathri.Pow

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model on naturals -/

/-- `⌊2^256/3⌋` and `⌊2^256/5⌋`. -/
def a2tT3 : ℕ := 2 ^ 256 / 3
def a2tT5 : ℕ := 2 ^ 256 / 5

/-- `R ≈ 2^308/Mb`. -/
def a2tR (D : A2AccData) (wb : ℕ) : ℕ := bRec D (arcM wb * 2 ^ 200)

/-- `r = ⌊Ma·R/2^54⌋ ≈ P·2^254`. -/
def a2tr (D : A2AccData) (wa wb : ℕ) : ℕ := arcM wa * a2tR D wb / 2 ^ (32 * 1 + 22) % 2 ^ (32 * 8)

/-- The remainder `32·Mb - r·Mb mod 2^64`, as the words compute it. -/
def a2tRho (D : A2AccData) (wa wb : ℕ) : ℕ :=
  (2 ^ 64 - a2tr D wa wb % 2 ^ 64 * arcM wb % 2 ^ 64 + arcM wb * 2 ^ 5 % 2 ^ 64) % 2 ^ 64

/-- `δ = ⌊ρ·R/2^276⌋ ≈ ρ·2^32/Mb`. -/
def a2tDel (D : A2AccData) (wa wb : ℕ) : ℕ :=
  a2tRho D wa wb * a2tR D wb / 2 ^ (32 * 8 + 20) % 2 ^ (32 * 2)

/-- `q = (r - 32)·2^32 + δ ≈ P·2^286`. -/
def a2tq (D : A2AccData) (wa wb : ℕ) : ℕ :=
  (a2tr D wa wb - 32) * 2 ^ 32 + a2tDel D wa wb

/-- `M0 = ⌊q·IP/2^283⌋ ≈ (P/π)·2^260`. -/
def a2tM0 (D : A2AccData) (wa wb : ℕ) : ℕ := a2tq D wa wb * a2pIP / 2 ^ (32 * 8 + 27) % 2 ^ (32 * 9)

/-- `d = Eb + 64·s - Ea`, with `Q = P·2^-d`. -/
def a2tD (wa wb s : ℕ) : ℕ := arcE wb + s * 2 ^ 6 - arcE wa

/-- The scale `S = 264 - 2·min(d, 130)`. -/
def a2tS (wa wb s : ℕ) : ℕ :=
  264 - (if a2tD wa wb s < 130 then a2tD wa wb s else 130) * 2 ^ 1

/-- `Z = ⌊r²·2^S/2^516⌋ ≈ Q²·2^256`. -/
def a2tZ (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  a2tr D wa wb * a2tr D wa wb * (2 ^ a2tS wa wb s % 2 ^ (32 * 5)) / 2 ^ (32 * 16 + 4) % 2 ^ (32 * 5)

/-- `G ≈ (Q²/3 - Q⁴/5)·2^256`. -/
def a2tG (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  a2tZ D wa wb s * a2tT3 / 2 ^ (32 * 8 + 0) % 2 ^ (32 * 5) -
    a2tZ D wa wb s * a2tZ D wa wb s * a2tT5 / 2 ^ (32 * 16 + 0) % 2 ^ (32 * 5)

/-- `M = M0 - ⌊M0·G/2^256⌋`. -/
def a2tM (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  a2tM0 D wa wb - a2tM0 D wa wb * a2tG D wa wb s / 2 ^ (32 * 8 + 0) % 2 ^ (32 * 9)

/-- The top limb of `M`. -/
def a2tH (D : A2AccData) (wa wb s : ℕ) : ℕ := a2tM D wa wb s / 2 ^ (32 * 8) % 2 ^ 32

/-- `k = [M < 2^259] + [M < 2^258]`. -/
def a2tK (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  (if a2tH D wa wb s < 8 then 1 else 0) + (if a2tH D wa wb s < 4 then 1 else 0)

/-- `N - 2^256 = ⌊M·2^k/8⌋ mod 2^256`. -/
def a2tRr (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  if a2tH D wa wb s < 4 then a2tM D wa wb s / 2 ^ (32 * 0 + 1) % 2 ^ (32 * 8)
  else if a2tH D wa wb s < 8 then a2tM D wa wb s / 2 ^ (32 * 0 + 2) % 2 ^ (32 * 8)
  else a2tM D wa wb s / 2 ^ (32 * 0 + 3) % 2 ^ (32 * 8)

/-- `ie' = 2047 + Ea - Eb - 64·s - k`, `0` below. -/
def a2tIE (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  arcE wa + 2047 - (arcE wb + s * 2 ^ 6 + a2tK D wa wb s)

/-- **The model**: the output `F` on `N - 2^256` and `ie'`. -/
def a2tOut (F : ℕ → ℕ → ℕ) (D : A2AccData) (wa wb s : ℕ) : ℕ :=
  F (a2tRr D wa wb s) (a2tIE D wa wb s)

/-! ## The program -/

/-- What an output program computes: `F R ie'` from the 9 limbs of `R < 2^256` and the word of
`ie' < 2^12`. -/
def A2TOutSpec (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie Rv IE : ℕ), IE < 2 ^ 12 →
    Spec ρ₀ (out c R ie) (fun vs => Cst vs c ∧ LV vs R 9 Rv ∧ Rv < 2 ^ 256 ∧ Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (F Rv IE)))

/-- `pow`'s output, to nearest with the undecided word `paUnd`. -/
def gTOut (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := gPOut c.1 c.2.1 R ie

/-- `pow`'s interval output. -/
def gTOutIn (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := gPOutIn c.1 c.2.1 R ie

theorem gTOut_out : A2TOutSpec gTOut paOut := fun ρ₀ c R ie Rv IE hIE =>
  Spec.start fun vs0 ⟨hc, hR, hRv, hie⟩ =>
    Spec.last (gPOut_spec ρ₀ (mask := c.1) (one := c.2.1) (R := R) hR.2.1 hIE)
      (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, Limbs.mono hR.1 hv,
        by rw [lval_mono hR.1 hv, hR.2.2]; omega, hie.mono hv⟩)
      fun o vs hv h => by rw [lval_mono hR.1 hv, hR.2.2] at h; exact h

theorem gTOutIn_out : A2TOutSpec gTOutIn paOutIn := fun ρ₀ c R ie Rv IE hIE =>
  Spec.start fun vs0 ⟨hc, hR, hRv, hie⟩ =>
    Spec.last (gPOutIn_spec ρ₀ (mask := c.1) (one := c.2.1) (R := R) hR.2.1 hIE)
      (fun vs hv => ⟨hc.1.mono hv, hc.2.1.mono hv, Limbs.mono hR.1 hv,
        by rw [lval_mono hR.1 hv, hR.2.2]; omega, hie.mono hv⟩)
      fun o vs hv h => by rw [lval_mono hR.1 hv, hR.2.2] at h; exact h

/-- `M·2^200` in 8 limbs, from the word of `M < 2^53`. -/
def gX200 (c : ℕ × ℕ × ℕ) (M : ℕ) : Gen (List ℕ) := do
  let t ⇐ Gen.noted "M * 2^200 in 32-bit limbs."
    (Gen.emit (.shl M 8))
  let l6 ⇐ Gen.emit (.and t c.1)
  let l7 ⇐ Gen.emit (.shr t 32)
  return List.replicate 6 c.2.2 ++ ([l6] ++ [l7])

private theorem gX200_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {M Mv : ℕ} (hM : Mv < 2 ^ 53) :
    Spec ρ₀ (gX200 c M) (fun vs => Cst vs c ∧ Has vs M (ow Mv))
      (fun o vs => LV vs o 8 (Mv * 2 ^ 200)) := by
  unfold gX200
  refine Spec.start fun vs0 ⟨hc, hMw⟩ => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 8))
    (fun vs hv => by rw [sem_shl (hMw.mono hv), ow_shl]) fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 8 % 2 ^ 32))
    (fun vs hv => by rw [sem_and (ht.mono hv) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun l6 vs2 e2 hl6 => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 8 / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (ht.mono (by ext_tac)), ow_shr (by omega)]) fun l7 vs3 e3 hl7 => ?_
  refine Spec.ret fun vs hv => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs by ext_tac)
  have h6 := LV.single (hl6.mono (by ext_tac : Ext vs2 vs)) (Nat.mod_lt _ (by norm_num))
  have h7 := LV.single (hl7.mono hv) (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
  have h := ((LV.zeros hz 6).append (h6.append h7))
  refine ⟨h.1, rfl, ?_⟩
  rw [h.2.2]
  have := Nat.mod_add_div (Mv * 2 ^ 8) (2 ^ 32)
  norm_num
  omega

/-- The truncated product `⌊a·b/2^(32k + r)⌋ mod 2^(32n)`. -/
private theorem gMulShrM_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a b : List ℕ} {na nb va vb : ℕ}
    (hab : na * nb ≤ 2 ^ 20) (k : ℕ) {r : ℕ} (hr : r ≤ 32) (n : ℕ) :
    Spec ρ₀ (gMulShr c a b k r n) (fun vs => Cst vs c ∧ LV vs a na va ∧ LV vs b nb vb)
      (fun o vs => LV vs o n (va * vb / 2 ^ (32 * k + r) % 2 ^ (32 * n))) :=
  gMulShr_spec_mod ρ₀ hab k hr n

/-- **The accurate tiny path** on the words `wa`, `wb`, `sw`, with the output `out`. -/
def gA2pTinyG (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (D : A2AccData) (wa wb sw : ℕ) : Gen ℕ := do
  let c ⇐
    Gen.noted
      "\nTiny path, x > 0, Q = a/b = P*2^-d <= 2^-55: atan(Q)/pi in integers, P = Ma/Mb."
    (gCst)
  let da ⇐ gDec c wa
  let db ⇐ gDec c wb
  let Dd ⇐ Gen.noted "R ~= 2^308/Mb by Newton's iteration."
    (gX200 c db.2.2.1)
  let s0 ⇐ gBSeed c D.RD Dd
  let R ⇐ gBRecIter c Dd 5 s0
  let r ⇐ Gen.noted "\nr = floor(Ma*R/2^54) ~= P * 2^254, within 19."
    (gMulShr c da.2.2.2.1 R 1 22 8)
  let h1 ⇐ Gen.noted "rho = 32*Mb - r*Mb mod 2^64: the exact remainder Ma*2^254 + 32*Mb - r*Mb."
    (Gen.emit (.shl (r.getD 1 0) 32))
  let r0 ⇐ Gen.emit (.add (r.getD 0 0) h1)
  let t1 ⇐ Gen.emit (.mul r0 db.2.2.1)
  let m32 ⇐ Gen.emit (.shl db.2.2.1 5)
  let rho ⇐ Gen.emit (.sub m32 t1)
  let p0 ⇐ Gen.emit (.and rho c.1)
  let p1 ⇐ Gen.emit (.shr rho 32)
  let del ⇐ Gen.noted "\nq = (r - 32)*2^32 + del ~= P * 2^286 within 2, del = floor(rho*R/2^276)."
    (gMulShr c [p0, p1] R 8 20 2)
  let k32 ⇐ constLimbs 32 8
  let t ⇐ gSubSat c r k32
  let q ⇐ gAdd c ([c.2.2] ++ t) (del ++ List.replicate 7 c.2.2)
  let IP ⇐ Gen.noted "M0 = floor(q*IP/2^283) ~= P/pi * 2^260, IP = floor(2^257/pi)."
    (constLimbs a2pIP 8)
  let M0 ⇐ gMulShr c q IP 8 27 9
  let e64 ⇐
    Gen.noted
      "\nd = Eb + 64*s - Ea (s: a scaled by 2^64); Z ~= Q^2*2^256."
    (Gen.emit (.shl sw 6))
  let eb ⇐ Gen.emit (.add db.2.1 e64)
  let d ⇐ gSubW c eb da.2.1
  let c130 ⇐ Gen.emit (.const (ow 130))
  let lt ⇐ Gen.emit (.ltu d c130)
  let dd ⇐ Gen.emit (.sel lt d c130)
  let d2 ⇐ Gen.emit (.shl dd 1)
  let c264 ⇐ Gen.emit (.const (ow 264))
  let S ⇐ gSubW c c264 d2
  let pw ⇐ gPow2 c S 5
  let r2 ⇐ mulLimbs c.1 r r
  let Z ⇐ gMulShr c r2 pw 16 4 5
  let T3 ⇐
    Gen.noted
      "\natan(Q)/Q = 1 - Q^2/3 + Q^4/5 - ...: G ~= (Q^2/3 - Q^4/5) * 2^256, M = M0 - M0*G/2^256."
    (constLimbs a2tT3 8)
  let Y ⇐ gMulShr c Z T3 8 0 5
  let Z2 ⇐ mulLimbs c.1 Z Z
  let T5 ⇐ constLimbs a2tT5 8
  let Y2 ⇐ gMulShr c Z2 T5 16 0 5
  let G ⇐ gSubSat c Y Y2
  let MG ⇐ gMulShr c M0 G 8 0 9
  let M ⇐ gSubSat c M0 MG
  let c8 ⇐
    Gen.noted
      "\nNormalize: k = [M < 2^259] + [M < 2^258], N = floor(M * 2^k / 8) in [2^256, 2^257)."
    (Gen.emit (.const (ow 8)))
  let c4 ⇐ Gen.emit (.const (ow 4))
  let lt8 ⇐ Gen.emit (.ltu (M.getD 8 0) c8)
  let lt4 ⇐ Gen.emit (.ltu (M.getD 8 0) c4)
  let k ⇐ Gen.emit (.add lt8 lt4)
  let N0 ⇐ gShr c M 0 3 8
  let N1 ⇐ gShr c M 0 2 8
  let N2 ⇐ gShr c M 0 1 8
  let Na ⇐ selLimbs lt8 N1 N0
  let Nr ⇐ selLimbs lt4 N2 Na
  let c2047 ⇐
    Gen.noted "Biased exponent ie = 2047 + Ea - Eb - 64*s - k (0 below); output from N - 2^256."
    (Gen.emit (.const (ow 2047)))
  let ea ⇐ Gen.emit (.add da.2.1 c2047)
  let ek ⇐ Gen.emit (.add eb k)
  let ie ⇐ gSubW c ea ek
  out c (Nr ++ [c.2.2]) ie

/-! ## The program computes the model -/

private theorem low64 (r : ℕ) : r / 2 ^ (32 * 0) % 2 ^ 32 + r / 2 ^ (32 * 1) % 2 ^ 32 * 2 ^ 32 = r % 2 ^ 64 := by
  have h1 := Nat.mod_add_div r (2 ^ 32)
  have h2 := Nat.mod_add_div (r / 2 ^ 32) (2 ^ 32)
  have h3 := Nat.mod_add_div r (2 ^ 64)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
  norm_num at h1 h2 h3 ⊢
  omega

private theorem rho_eq (rv Mb : ℕ) : (ow (Mb * 2 ^ 5) - ow (rv % 2 ^ 64 * Mb)) =
    ow ((2 ^ 64 - rv % 2 ^ 64 * Mb % 2 ^ 64 + Mb * 2 ^ 5 % 2 ^ 64) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem sel_ow {c : Prop} [Decidable c] {α : Type} (x y : α) :
    (if 0 < (ow (if c then 1 else 0)).toNat then x else y) = if c then x else y := by
  split_ifs with h1 h2 h2 <;> simp_all

/-- **The accurate tiny path as a word program**, with the output `out` computing `F`. -/
theorem gA2pTinyG_spec (ρ₀ : Env Γ₀) {out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ} {F : ℕ → ℕ → ℕ}
    (hout : A2TOutSpec out F) {D : A2AccData} (hD : A2LinOK D = true) {wa wb sw Wa Wb Sw : ℕ}
    (hWa : Wa < 2 ^ 64) (hWb : Wb < 2 ^ 64) (hSw : Sw < 2) :
    Spec ρ₀ (gA2pTinyG out D wa wb sw)
      (fun vs => Has vs wa (ow Wa) ∧ Has vs wb (ow Wb) ∧ Has vs sw (ow Sw))
      (fun o vs => Has vs o (ow (a2tOut F D Wa Wb Sw))) := by
  unfold gA2pTinyG
  refine Spec.start fun vs0 ⟨hwa, hwb, hsw⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hWa) (fun vs hv => ⟨hc.mono hv, hwa.mono (by ext_tac)⟩)
    fun da vs2 e2 ⟨_, hEa, _, hma, _⟩ => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hWb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hwb.mono (by ext_tac)⟩)
    fun db vs3 e3 ⟨_, hEb, hMb, _, _⟩ => ?_
  have hEa11 : arcE Wa < 2 ^ 11 := arcE_lt Wa
  have hEb11 : arcE Wb < 2 ^ 11 := arcE_lt Wb
  have hMa53 : arcM Wa < 2 ^ 53 := arcM_lt Wa
  have hMb53 : arcM Wb < 2 ^ 53 := arcM_lt Wb
  have hMb52 : 2 ^ 52 ≤ arcM Wb := by unfold arcM; omega
  refine Spec.gen_step (gX200_spec ρ₀ (c := c) hMb53)
    (fun vs hv => ⟨hc.mono (by ext_tac), hMb.mono hv⟩) fun Dd vs4 e4 hDd => ?_
  have hDv : 2 ^ 252 ≤ arcM Wb * 2 ^ 200 := by
    calc 2 ^ 252 = 2 ^ 52 * 2 ^ 200 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ hMb52
  have hDlt : arcM Wb * 2 ^ 200 < 2 ^ 256 := by
    calc arcM Wb * 2 ^ 200 < 2 ^ 53 * 2 ^ 200 := Nat.mul_lt_mul_of_pos_right hMb53 (by positivity)
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gBSeed_spec ρ₀ (c := c) (A := D.RD) (A2LinOK.rd hD))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono hv⟩) fun s0 vs5 e5 hs0 => ?_
  have hs0l : D.RD.getD (arcM Wb * 2 ^ 200 / 2 ^ 244 % 1024) 0 * 2 ^ 242 < 2 ^ 257 := by
    have := A2LinOK.rd hD (arcM Wb * 2 ^ 200 / 2 ^ 244 % 1024)
    calc _ < 2 ^ 14 * 2 ^ 242 := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gBRecIter_spec ρ₀ (c := c) (Dd := Dd) hDv 5 s0 _ hs0l)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hs0.mono hv⟩) fun R vs6 e6 hR => ?_
  have hRe : (bRecStep (arcM Wb * 2 ^ 200))^[5]
      (D.RD.getD (arcM Wb * 2 ^ 200 / 2 ^ 244 % 1024) 0 * 2 ^ 242) = a2tR D Wb := rfl
  rw [hRe] at hR
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 1 (by norm_num) 8)
    (fun vs hv => ⟨hc.mono (by ext_tac), hma.mono (by ext_tac), hR.mono hv⟩) fun r vs7 e7 hr => ?_
  have hrv : arcM Wa * a2tR D Wb / 2 ^ (32 * 1 + 22) % 2 ^ (32 * 8) = a2tr D Wa Wb := rfl
  rw [hrv] at hr
  set rv := a2tr D Wa Wb with hrvd
  have hr0 := hr.limb (k := 0) (by norm_num)
  have hr1 := hr.limb (k := 1) (by norm_num)
  refine Spec.emit_step (w := ow (rv / 2 ^ (32 * 1) % 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (hr1.mono hv), ow_shl]) fun h1 vs8 e8 hh1 => ?_
  refine Spec.emit_step (w := ow (rv % 2 ^ 64))
    (fun vs hv => by rw [sem_add (hr0.mono (by ext_tac)) (hh1.mono hv), ow_add, low64])
    fun r0 vs9 e9 hr0w => ?_
  refine Spec.emit_step (w := ow (rv % 2 ^ 64 * arcM Wb))
    (fun vs hv => by rw [sem_mul (hr0w.mono hv) (hMb.mono (by ext_tac)), ow_mul])
    fun t1 vs10 e10 ht1 => ?_
  refine Spec.emit_step (w := ow (arcM Wb * 2 ^ 5))
    (fun vs hv => by rw [sem_shl (hMb.mono (by ext_tac)), ow_shl]) fun m32 vs11 e11 hm32 => ?_
  refine Spec.emit_step (w := ow (a2tRho D Wa Wb))
    (fun vs hv => by
      rw [sem_sub (hm32.mono hv) (ht1.mono (by ext_tac)), rho_eq]; rfl)
    fun rho vs12 e12 hrho => ?_
  have hrho64 : a2tRho D Wa Wb < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  refine Spec.emit_step (w := ow (a2tRho D Wa Wb % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hrho.mono hv) (hc.1.mono (by ext_tac)), ow_and32 hrho64])
    fun p0 vs13 e13 hp0 => ?_
  refine Spec.emit_step (w := ow (a2tRho D Wa Wb / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hrho.mono (by ext_tac)), ow_shr hrho64]) fun p1 vs14 e14 hp1 => ?_
  have hP : LV vs14 [p0, p1] 2 (a2tRho D Wa Wb) := by
    have h := (LV.single (hp0.mono e14) (Nat.mod_lt _ (by norm_num))).append
      (LV.single hp1 (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega))
    refine h.eq ?_
    have := Nat.mod_add_div (a2tRho D Wa Wb) (2 ^ 32)
    norm_num; omega
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 8 (by norm_num) 2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv, hR.mono (by ext_tac)⟩) fun del vs15 e15 hdel => ?_
  have hdv : a2tRho D Wa Wb * a2tR D Wb / 2 ^ (32 * 8 + 20) % 2 ^ (32 * 2) = a2tDel D Wa Wb := rfl
  rw [hdv] at hdel
  refine Spec.gen_step (gConst_spec ρ₀ (c := 32) (n := 8) (by norm_num))
    (fun _ _ => trivial) fun k32 vs16 e16 hk32 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono (by ext_tac), hk32.mono hv⟩) fun t vs17 e17 ht => ?_
  have hz17 := hc.2.2.mono (show Ext vs1 vs17 by ext_tac)
  have hqa : LV vs17 ([c.2.2] ++ t) 9 ((rv - 32) * 2 ^ 32) :=
    ((LV.zeros hz17 1).append ht).eq (by ring)
  have hqb : LV vs17 (del ++ List.replicate 7 c.2.2) 9 (a2tDel D Wa Wb) :=
    ((hdel.mono (by ext_tac)).append (LV.zeros hz17 7)).eq (by ring)
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hqa.mono hv, hqb.mono hv⟩) fun q vs18 e18 hq => ?_
  have hqv : (rv - 32) * 2 ^ 32 + a2tDel D Wa Wb = a2tq D Wa Wb := rfl
  rw [hqv] at hq
  refine Spec.gen_step (gConst_spec ρ₀ (c := a2pIP) (n := 8) (by have := a2pIP_lt; norm_num at this ⊢; omega))
    (fun _ _ => trivial) fun IP vs19 e19 hIP => ?_
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 8 (by norm_num) 9)
    (fun vs hv => ⟨hc.mono (by ext_tac), hq.mono (by ext_tac), hIP.mono hv⟩) fun M0 vs20 e20 hM0 => ?_
  have hM0v : a2tq D Wa Wb * a2pIP / 2 ^ (32 * 8 + 27) % 2 ^ (32 * 9) = a2tM0 D Wa Wb := rfl
  rw [hM0v] at hM0
  refine Spec.emit_step (w := ow (Sw * 2 ^ 6))
    (fun vs hv => by rw [sem_shl (hsw.mono (by ext_tac)), ow_shl]) fun e64 vs21 e21 he64 => ?_
  refine Spec.emit_step (w := ow (arcE Wb + Sw * 2 ^ 6))
    (fun vs hv => by rw [sem_add (hEb.mono (by ext_tac)) (he64.mono hv), ow_add])
    fun eb vs22 e22 heb => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := arcE Wb + Sw * 2 ^ 6) (B := arcE Wa)
      (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), heb.mono hv, hEa.mono (by ext_tac)⟩) fun d vs23 e23 hd => ?_
  have hdd : arcE Wb + Sw * 2 ^ 6 - arcE Wa = a2tD Wa Wb Sw := rfl
  rw [hdd] at hd
  have hD12 : a2tD Wa Wb Sw < 2 ^ 12 := by unfold a2tD; omega
  refine Spec.emit_step (w := ow 130) (fun _ _ => rfl) fun c130 vs24 e24 hc130 => ?_
  refine Spec.emit_step (w := ow (if a2tD Wa Wb Sw < 130 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hd.mono (by ext_tac)) (hc130.mono hv), ow_ltu (by omega) (by norm_num)])
    fun lt vs25 e25 hlt => ?_
  refine Spec.emit_step (w := ow (if a2tD Wa Wb Sw < 130 then a2tD Wa Wb Sw else 130))
    (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (hd.mono (by ext_tac)) (hc130.mono (by ext_tac)), sel_ow]
      split_ifs <;> rfl)
    fun dd vs26 e26 hdd2 => ?_
  set DD := (if a2tD Wa Wb Sw < 130 then a2tD Wa Wb Sw else 130) with hDD
  have hDD130 : DD ≤ 130 := by rw [hDD]; split_ifs <;> omega
  refine Spec.emit_step (w := ow (DD * 2 ^ 1))
    (fun vs hv => by rw [sem_shl (hdd2.mono hv), ow_shl]) fun d2 vs27 e27 hd2 => ?_
  refine Spec.emit_step (w := ow 264) (fun _ _ => rfl) fun c264 vs28 e28 hc264 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 264) (B := DD * 2 ^ 1) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc264.mono hv, hd2.mono (by ext_tac)⟩) fun S vs29 e29 hS => ?_
  have hSv : 264 - DD * 2 ^ 1 = a2tS Wa Wb Sw := rfl
  rw [hSv] at hS
  have hS264 : a2tS Wa Wb Sw ≤ 264 := by unfold a2tS; omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := a2tS Wa Wb Sw) (by omega) 5 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS.mono hv⟩) fun pw vs30 e30 hpw => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hr.mono (by ext_tac), hr.mono (by ext_tac)⟩)
    fun r2 vs31 e31 hr2 => ?_
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 16 (by norm_num) 5)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr2.mono hv, hpw.mono (by ext_tac)⟩) fun Z vs32 e32 hZ => ?_
  have hZv : rv * rv * (2 ^ a2tS Wa Wb Sw % 2 ^ (32 * 5)) / 2 ^ (32 * 16 + 4) % 2 ^ (32 * 5) =
      a2tZ D Wa Wb Sw := rfl
  rw [hZv] at hZ
  refine Spec.gen_step (gConst_spec ρ₀ (c := a2tT3) (n := 8) (by norm_num [a2tT3]))
    (fun _ _ => trivial) fun T3 vs33 e33 hT3 => ?_
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 8 (by norm_num) 5)
    (fun vs hv => ⟨hc.mono (by ext_tac), hZ.mono (by ext_tac), hT3.mono hv⟩) fun Y vs34 e34 hY => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hZ.mono (by ext_tac), hZ.mono (by ext_tac)⟩)
    fun Z2 vs35 e35 hZ2 => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := a2tT5) (n := 8) (by norm_num [a2tT5]))
    (fun _ _ => trivial) fun T5 vs36 e36 hT5 => ?_
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 16 (by norm_num) 5)
    (fun vs hv => ⟨hc.mono (by ext_tac), hZ2.mono (by ext_tac), hT5.mono hv⟩) fun Y2 vs37 e37 hY2 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hY.mono (by ext_tac), hY2.mono hv⟩) fun G vs38 e38 hG => ?_
  have hGv : a2tZ D Wa Wb Sw * a2tT3 / 2 ^ (32 * 8 + 0) % 2 ^ (32 * 5) -
      a2tZ D Wa Wb Sw * a2tZ D Wa Wb Sw * a2tT5 / 2 ^ (32 * 16 + 0) % 2 ^ (32 * 5) =
      a2tG D Wa Wb Sw := rfl
  rw [hGv] at hG
  refine Spec.gen_step (gMulShrM_spec ρ₀ (c := c) (by norm_num) 8 (by norm_num) 9)
    (fun vs hv => ⟨hc.mono (by ext_tac), hM0.mono (by ext_tac), hG.mono hv⟩) fun MG vs39 e39 hMG => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hM0.mono (by ext_tac), hMG.mono hv⟩) fun M vs40 e40 hM => ?_
  have hMv : a2tM0 D Wa Wb - a2tM0 D Wa Wb * a2tG D Wa Wb Sw / 2 ^ (32 * 8 + 0) % 2 ^ (32 * 9) =
      a2tM D Wa Wb Sw := rfl
  rw [hMv] at hM
  have hM8 := hM.limb (k := 8) (by norm_num)
  have hHv : a2tM D Wa Wb Sw / 2 ^ (32 * 8) % 2 ^ 32 = a2tH D Wa Wb Sw := rfl
  rw [hHv] at hM8
  have hH32 : a2tH D Wa Wb Sw < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  refine Spec.emit_step (w := ow 8) (fun _ _ => rfl) fun c8 vs41 e41 hc8 => ?_
  refine Spec.emit_step (w := ow 4) (fun _ _ => rfl) fun c4 vs42 e42 hc4 => ?_
  refine Spec.emit_step (w := ow (if a2tH D Wa Wb Sw < 8 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hM8.mono (by ext_tac)) (hc8.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun lt8 vs43 e43 hlt8 => ?_
  refine Spec.emit_step (w := ow (if a2tH D Wa Wb Sw < 4 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hM8.mono (by ext_tac)) (hc4.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun lt4 vs44 e44 hlt4 => ?_
  refine Spec.emit_step (w := ow (a2tK D Wa Wb Sw))
    (fun vs hv => by rw [sem_add (hlt8.mono (by ext_tac)) (hlt4.mono hv), ow_add]; rfl)
    fun k vs45 e45 hk => ?_
  have hK2 : a2tK D Wa Wb Sw ≤ 2 := by unfold a2tK; split_ifs <;> omega
  refine Spec.gen_step (gShr_spec ρ₀ (c := c) 0 (r := 3) (by norm_num) 8)
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac)⟩) fun N0 vs46 e46 hN0 => ?_
  refine Spec.gen_step (gShr_spec ρ₀ (c := c) 0 (r := 2) (by norm_num) 8)
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac)⟩) fun N1 vs47 e47 hN1 => ?_
  refine Spec.gen_step (gShr_spec ρ₀ (c := c) 0 (r := 1) (by norm_num) 8)
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac)⟩) fun N2 vs48 e48 hN2 => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := lt8))
    (fun vs hv => ⟨hlt8.mono (by ext_tac), hN1.mono (by ext_tac), hN0.mono (by ext_tac)⟩)
    fun Na vs49 e49 hNa => ?_
  rw [sel_ow] at hNa
  refine Spec.gen_step (gSel_spec ρ₀ (s := lt4))
    (fun vs hv => ⟨hlt4.mono (by ext_tac), hN2.mono (by ext_tac), hNa.mono hv⟩) fun Nr vs50 e50 hNr => ?_
  rw [sel_ow] at hNr
  have hNrv : (if a2tH D Wa Wb Sw < 4 then a2tM D Wa Wb Sw / 2 ^ (32 * 0 + 1) % 2 ^ (32 * 8)
      else if a2tH D Wa Wb Sw < 8 then a2tM D Wa Wb Sw / 2 ^ (32 * 0 + 2) % 2 ^ (32 * 8)
      else a2tM D Wa Wb Sw / 2 ^ (32 * 0 + 3) % 2 ^ (32 * 8)) = a2tRr D Wa Wb Sw := rfl
  rw [hNrv] at hNr
  refine Spec.emit_step (w := ow 2047) (fun _ _ => rfl) fun c2047 vs51 e51 hc2047 => ?_
  refine Spec.emit_step (w := ow (arcE Wa + 2047))
    (fun vs hv => by rw [sem_add (hEa.mono (by ext_tac)) (hc2047.mono hv), ow_add])
    fun ea vs52 e52 hea => ?_
  refine Spec.emit_step (w := ow (arcE Wb + Sw * 2 ^ 6 + a2tK D Wa Wb Sw))
    (fun vs hv => by rw [sem_add (heb.mono (by ext_tac)) (hk.mono (by ext_tac)), ow_add])
    fun ek vs53 e53 hek => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := arcE Wa + 2047)
      (B := arcE Wb + Sw * 2 ^ 6 + a2tK D Wa Wb Sw) (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hea.mono (by ext_tac), hek.mono hv⟩) fun ie vs54 e54 hie => ?_
  have hz54 := hc.2.2.mono (show Ext vs1 vs54 by ext_tac)
  have hN9 : LV vs54 (Nr ++ [c.2.2]) 9 (a2tRr D Wa Wb Sw) :=
    ((hNr.mono (by ext_tac)).append (LV.zeros hz54 1)).eq (by ring)
  have hIE : a2tIE D Wa Wb Sw < 2 ^ 12 := by unfold a2tIE; omega
  exact Spec.last (hout ρ₀ c _ ie _ _ hIE)
    (fun vs hv => ⟨hc.mono (by ext_tac), hN9.mono hv, hNr.lt, hie.mono hv⟩) fun _ _ _ h => h

/-! ## The chain -/

/-- The accurate tiny path on the input words `inp 0` (`wa`), `inp 1` (`wb`), `inp 2` (`s`). -/
def gA2pTinyX (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (D : A2AccData) : Gen ℕ := do
  let wa ⇐ Gen.emit (.inp 0)
  let wb ⇐ Gen.emit (.inp 1)
  let sw ⇐ Gen.emit (.inp 2)
  gA2pTinyG out D wa wb sw

/-- **The chain of the accurate tiny path**: on an environment whose words `0`, `1`, `2` are `wa`,
`wb`, `s < 2`, its last word is `a2tOut F D wa wb s`. -/
theorem gA2pTinyX_run (ρ : Env Γ₀) {out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ} {F : ℕ → ℕ → ℕ}
    (hout : A2TOutSpec out F) {D : A2AccData} (hD : A2LinOK D = true) {wa wb sw : BitVec 64}
    (h0 : ρ.word 0 = wa) (h1 : ρ.word 1 = wb) (h2 : ρ.word 2 = sw) (hs : sw.toNat < 2) :
    (Lin.run ρ (gA2pTinyX out D 0).1 []).getD (gA2pTinyX out D 0).2 0 =
      ow (a2tOut F D wa.toNat wb.toNat sw.toNat) := by
  have hS : Spec ρ (gA2pTinyX out D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (a2tOut F D wa.toNat wb.toNat sw.toNat))) := by
    unfold gA2pTinyX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := ow wa.toNat) (fun _ _ => by
      simp only [Ins.sem]; rw [h0]; exact BitVec.eq_of_toNat_eq (ow_toNat wa.isLt).symm)
      fun a vs1 e1 ha => ?_
    refine Spec.emit_step (w := ow wb.toNat) (fun _ _ => by
      simp only [Ins.sem]; rw [h1]; exact BitVec.eq_of_toNat_eq (ow_toNat wb.isLt).symm)
      fun b vs2 e2 hb => ?_
    refine Spec.emit_step (w := ow sw.toNat) (fun _ _ => by
      simp only [Ins.sem]; rw [h2]; exact BitVec.eq_of_toNat_eq (ow_toNat sw.isLt).symm)
      fun q vs3 e3 hq => ?_
    exact Spec.last (gA2pTinyG_spec ρ hout hD wa.isLt wb.isLt hs)
      (fun vs hv => ⟨ha.mono (by ext_tac), hb.mono (by ext_tac), hq.mono hv⟩) fun _ _ _ h => h
  have hS0 := hS [] rfl
  rw [List.length_nil] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  rw [List.nil_append] at hrun hhas
  rw [hrun, hhas.2]

end Mathri.Atanpi
