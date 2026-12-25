/-
The accurate path of the binary64 `atan2_cr` as one straight-line word program (`gA2`), proved to
compute the word `a2Acc D wa wb xpos inv` (`Mathri.Atan2.a2Acc`, `0` for a failure) from the words
`wa`, `wb` of `A`, `B` and the word `a2Code xpos inv` of the quadrant; and the chain it compiles
to (`a2AccChain`), on the input words `inp 0`, `inp 1`, `inp 2`.

The program decodes both words (`Mathri.Atan.gDec`), puts `X = M_b·2^202` and
`Y = M_a·2^(202-d)` in 8 limbs, runs `θ'` (`gBTheta`), forms the four candidates `θ'`,
`PI2 - θ'/2^d`, `PI2 + θ'/2^d` and `2·PI2 - θ'/2^d`, selects one by the code, and rounds it
(`gA2Out`). It needs of the words only what `A2AccPre` states: `d ≤ 57`, and `θ'` and the value
rounded below `2^256`.
-/
module

public import Mathri.Atan2.F64.CR.LinOut
public import Mathri.Atan.F64.CR.LinAtan

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin
open Mathri.Atan (gDec gDec_spec arcM_lt arcE_lt)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## What the program needs -/

/-- The word of the quadrant: bit 0 `xpos`, bit 1 `inv`. -/
def a2Code (xpos inv : Bool) : ℕ := (if xpos then 1 else 0) + (if inv then 2 else 0)

private theorem a2M_ge (w : ℕ) : 2 ^ 52 ≤ a2M w := by unfold a2M Mathri.Atan.arcM; omega

/-- The value rounded and its exponent as the program selects them. -/
private theorem a2N_sel (D : A2AccData) (wa wb : ℕ) (xpos inv : Bool) (hP : A2AccPre D wa wb xpos inv) :
    (if inv then
        (if xpos then D.PI2 - a2Th D wa wb / 2 ^ (a2E wb - a2E wa)
          else (D.PI2 + a2Th D wa wb / 2 ^ (a2E wb - a2E wa)) % 2 ^ (32 * 8))
      else (if xpos then a2Th D wa wb else 2 * D.PI2 - a2Th D wa wb / 2 ^ (a2E wb - a2E wa))) =
      (a2N D wa wb xpos inv).1 ∧
    (if inv then 0 else (if xpos then a2E wb - a2E wa else 0)) = (a2N D wa wb xpos inv).2 := by
  obtain ⟨-, -, hN⟩ := hP
  cases xpos <;> cases inv <;> simp only [a2N, Bool.false_eq_true, ↓reduceIte] at hN ⊢ <;>
    refine ⟨?_, ?_⟩ <;> first | trivial | exact Nat.mod_eq_of_lt hN

private theorem a2Code_lt (xpos inv : Bool) : a2Code xpos inv < 2 ^ 64 := by
  unfold a2Code; split_ifs <;> norm_num

private theorem a2Code_xpos (xpos inv : Bool) :
    ow (a2Code xpos inv) &&& 1 = ow (if xpos then 1 else 0) := by
  cases xpos <;> cases inv <;> rfl

private theorem a2Code_inv (xpos inv : Bool) :
    ow (a2Code xpos inv) >>> 1 = ow (if inv then 1 else 0) := by
  cases xpos <;> cases inv <;> rfl

/-! ## The operands of `θ'` -/

/-- `M·2^202` in 8 limbs, from the word of `M < 2^53`. -/
def gX8 (c : ℕ × ℕ × ℕ) (M : ℕ) : Gen (List ℕ) := do
  let t ⇐ Gen.noted "M*2^202 in eight 32-bit limbs: six zeros and M*2^10 in two."
    (Gen.emit (.shl M 10))
  let l6 ⇐ Gen.emit (.and t c.1)
  let l7 ⇐ Gen.emit (.shr t 32)
  return List.replicate 6 c.2.2 ++ ([l6] ++ [l7])

private theorem gX8_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {M Mv : ℕ} (hM : Mv < 2 ^ 53) :
    Spec ρ₀ (gX8 c M) (fun vs => Cst vs c ∧ Has vs M (ow Mv)) (fun o vs => LV vs o 8 (Mv * 2 ^ 202)) := by
  unfold gX8
  refine Spec.start fun vs0 ⟨hc, hMw⟩ => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 10))
    (fun vs hv => by rw [sem_shl (hMw.mono hv), ow_shl]) fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 10 % 2 ^ 32))
    (fun vs hv => by rw [sem_and (ht.mono hv) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun l6 vs2 e2 hl6 => ?_
  refine Spec.emit_step (w := ow (Mv * 2 ^ 10 / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (ht.mono (by ext_tac)), ow_shr (by omega)]) fun l7 vs3 e3 hl7 => ?_
  refine Spec.ret fun vs hv => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs by ext_tac)
  have h6 := LV.single (hl6.mono (by ext_tac : Ext vs2 vs)) (Nat.mod_lt _ (by norm_num))
  have h7 := LV.single (hl7.mono hv) (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
  have h := ((LV.zeros hz 6).append (h6.append h7))
  refine ⟨h.1, rfl, ?_⟩
  rw [h.2.2]
  have := Nat.mod_add_div (Mv * 2 ^ 10) (2 ^ 32)
  norm_num
  omega

/-! ## The program -/

/-- The accurate path of `atan2` from the words `wa`, `wb` and the code `qw`, with the output
`out` on the limbs of `N` and the word of `e` (`gA2Out` for `cr`). -/
def gA2G (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (D : A2AccData) (wa wb qw : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of atan2: theta = arctan(a/b) at F = 2^254, a <= b the" <|
          Gen.noted "magnitudes, then the quadrant and the rounding. dw = E_b - E_a." gCst
  let da ⇐ Gen.noted "Decode a and b." (gDec c wa)
  let db ⇐ gDec c wb
  let dw ⇐ gSubW c db.2.1 da.2.1
  let X ⇐ Gen.noted "X = M_b*2^202 and Y = M_a*2^(202 - d), with d = dw, so Y/X = a/b."
    (gX8 c db.2.2.1)
  let c202 ⇐ Gen.emit (.const (ow 202))
  let s ⇐ gSubW c c202 dw
  let pw ⇐ gPow2 c s 7
  let p ⇐ mulLimbs c.1 da.2.2.2.1 pw
  let th ⇐ Gen.noted "th = arctan(Y/X) * 2^d * F." (gBTheta D c X (p.take 8) dw)
  let th8 := th.take 8
  let c57 ⇐ Gen.noted "\nq = th / 2^d = arctan(a/b) * F, by the product with 2^(57 - d) and a" <|
            Gen.noted "shift." (Gen.emit (.const (ow 57)))
  let s2 ⇐ gSubW c c57 dw
  let pq ⇐ gPow2 c s2 2
  let tq ⇐ mulLimbs c.1 th8 pq
  let q ⇐ gShr c tq 1 25 8
  let P ⇐ Gen.noted "\nQuadrant: the four candidates th, pi/2 - q, pi/2 + q and pi - q; qw bit" <|
          Gen.noted "0 is x > 0, bit 1 is |y| > |x|." (constLimbs D.PI2 8)
  let P2 ⇐ constLimbs (2 * D.PI2) 8
  let S1 ⇐ gSubSat c P q
  let A1 ⇐ gAdd c P q
  let S2 ⇐ gSubSat c P2 q
  let xp ⇐ Gen.emit (.and qw c.2.1)
  let iv ⇐ Gen.emit (.shr qw 1)
  let Vt ⇐ selLimbs xp S1 (A1.take 8)
  let Vf ⇐ selLimbs xp th8 S2
  let V ⇐ selLimbs iv Vt Vf
  let e1 ⇐ Gen.noted "In the first octant th keeps the factor 2^d, for more bits: e = d is" <|
           Gen.noted "taken off the exponent in the rounding." (Gen.emit (.sel xp dw c.2.2))
  let e ⇐ Gen.emit (.sel iv c.2.2 e1)
  out c V e

/-- The accurate path of `atan2_cr`. -/
abbrev gA2 (D : A2AccData) (wa wb qw : ℕ) : Gen ℕ := gA2G gA2Out D wa wb qw

/-- `θ'/2^d` by the scale `2^(57-d)`. -/
private theorem b_q_eq (t d : ℕ) (hd : d ≤ 57) : t * 2 ^ (57 - d) / 2 ^ (32 * 1 + 25) = t / 2 ^ d := by
  rw [show (2 : ℕ) ^ (32 * 1 + 25) = 2 ^ d * 2 ^ (57 - d) by rw [← pow_add]; congr 1; omega,
    Nat.mul_div_mul_right _ _ (by positivity)]

/-- What an output `out` computes: the word `F N e` from the 8 limbs of `N` and the word of
`e ≤ 700`. -/
def A2OutSpec (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (c : ℕ × ℕ × ℕ) (N : List ℕ) (ew Nv e : ℕ), e ≤ 700 →
    Spec ρ₀ (out c N ew) (fun vs => Cst vs c ∧ LV vs N 8 Nv ∧ Has vs ew (ow e))
      (fun o vs => Has vs o (ow (F Nv e)))

theorem gA2Out_out : A2OutSpec gA2Out a2Out := fun ρ₀ _ _ _ _ _ he => gA2Out_spec ρ₀ he

/-- **The accurate path of `atan2` as a word program**, with the output `out` computing `F`. -/
private theorem gA2G_spec (ρ₀ : Env Γ₀) {out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ} {F : ℕ → ℕ → ℕ}
    (hout : A2OutSpec out F) {D : A2AccData} (hD : A2LinOK D = true) {wa wb qw Wa Wb : ℕ}
    {xpos inv : Bool} (hWa : Wa < 2 ^ 64) (hWb : Wb < 2 ^ 64) (hP : A2AccPre D Wa Wb xpos inv) :
    Spec ρ₀ (gA2G out D wa wb qw)
      (fun vs => Has vs wa (ow Wa) ∧ Has vs wb (ow Wb) ∧ Has vs qw (ow (a2Code xpos inv)))
      (fun o vs => Has vs o (ow (F (a2N D Wa Wb xpos inv).1 (a2N D Wa Wb xpos inv).2))) := by
  unfold gA2G
  obtain ⟨hNv, heq⟩ := a2N_sel D Wa Wb xpos inv hP
  obtain ⟨hd, hth, -⟩ := hP
  set d := a2E Wb - a2E Wa with hdd
  refine Spec.start fun vs0 ⟨hwa, hwb, hqw⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hWa) (fun vs hv => ⟨hc.mono hv, hwa.mono (by ext_tac)⟩)
    fun da vs2 e2 ⟨_, hEa, _, hma, _⟩ => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hWb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hwb.mono (by ext_tac)⟩)
    fun db vs3 e3 ⟨_, hEb, hMb, _, _⟩ => ?_
  have hEa11 : a2E Wa < 2 ^ 11 := arcE_lt Wa
  have hEb11 : a2E Wb < 2 ^ 11 := arcE_lt Wb
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := a2E Wb) (B := a2E Wa) (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hEb.mono hv, hEa.mono (by ext_tac)⟩) fun dw vs4 e4 hdw => ?_
  refine Spec.gen_step (gX8_spec ρ₀ (c := c) (arcM_lt Wb))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMb.mono (by ext_tac)⟩) fun X vs5 e5 hX => ?_
  refine Spec.emit_step (w := ow 202) (fun _ _ => rfl) fun c202 vs6 e6 hc202 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 202) (B := d) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc202.mono hv, hdw.mono (by ext_tac)⟩) fun s vs7 e7 hs => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 202 - d) (by omega) 7 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun pw vs8 e8 hpw => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hpw
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hma.mono (by ext_tac), hpw.mono hv⟩) fun p vs9 e9 hp => ?_
  have hMa : a2M Wa < 2 ^ 53 := arcM_lt Wa
  have hYb : a2M Wa * 2 ^ (202 - d) < 2 ^ (32 * 8) := by
    calc a2M Wa * 2 ^ (202 - d) < 2 ^ 53 * 2 ^ 202 :=
          Nat.mul_lt_mul_of_lt_of_le hMa (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by norm_num
  have hY8 := hp.take 8 (by norm_num) hYb
  have hYd : a2M Wa * 2 ^ (202 - d) * 2 ^ d = a2M Wa * 2 ^ 202 := by
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hXF : bF ≤ a2M Wb * 2 ^ 202 := by
    have := a2M_ge Wb; norm_num [bF]; omega
  refine Spec.gen_step (gBTheta_spec ρ₀ hD (c := c) hXF hd
      (by rw [hYd]; have := hMa; norm_num; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hX.mono (by ext_tac), hY8.mono hv, hdw.mono (by ext_tac)⟩)
    fun th vs10 e10 hthl => ?_
  rw [hYd, show bTheta D (a2M Wb * 2 ^ 202) (a2M Wa * 2 ^ 202) d = a2Th D Wa Wb from rfl] at hthl
  have hth8 := hthl.take 8 (by norm_num) hth
  refine Spec.emit_step (w := ow 57) (fun _ _ => rfl) fun c57 vs11 e11 hc57 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 57) (B := d) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc57.mono hv, hdw.mono (by ext_tac)⟩) fun s2 vs12 e12 hs2 => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 57 - d) (by omega) 2 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs2.mono hv⟩) fun pq vs13 e13 hpq => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hpq
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hth8.mono (by ext_tac), hpq.mono hv⟩) fun tq vs14 e14 htq => ?_
  set Q := a2Th D Wa Wb / 2 ^ d with hQ
  have hQb : Q < 2 ^ (32 * 8) := lt_of_le_of_lt (Nat.div_le_self _ _) hth
  have hq1 : a2Th D Wa Wb * 2 ^ (57 - d) / 2 ^ (32 * 1 + 25) < 2 ^ (32 * 8) := by
    rw [b_q_eq _ _ hd]; exact hQb
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 1 (by norm_num) 8 hq1)
    (fun vs hv => ⟨hc.mono (by ext_tac), htq.mono hv⟩) fun q vs15 e15 hq => ?_
  rw [b_q_eq _ _ hd] at hq
  have hPI := A2LinOK.pi hD
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 8) (by norm_num; omega))
    (fun _ _ => trivial) fun P vs16 e16 hPl => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * D.PI2) (n := 8) (by norm_num; omega))
    (fun _ _ => trivial) fun P2 vs17 e17 hP2 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPl.mono (by ext_tac), hq.mono (by ext_tac)⟩)
    fun S1 vs18 e18 hS1 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPl.mono (by ext_tac), hq.mono (by ext_tac)⟩)
    fun A1 vs19 e19 hA1 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP2.mono (by ext_tac), hq.mono (by ext_tac)⟩)
    fun S2 vs20 e20 hS2 => ?_
  refine Spec.emit_step (w := ow (if xpos then 1 else 0))
    (fun vs hv => by
      rw [sem_and (hqw.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), a2Code_xpos])
    fun xp vs21 e21 hxp => ?_
  refine Spec.emit_step (w := ow (if inv then 1 else 0))
    (fun vs hv => by rw [sem_shr (hqw.mono (by ext_tac)), a2Code_inv]) fun iv vs22 e22 hiv => ?_
  have hA8 : LV vs22 (A1.take 8) 8 ((D.PI2 + Q) % 2 ^ (32 * 8)) := by
    have h := hA1.mono (by ext_tac : Ext vs19 vs22)
    exact ⟨Limbs.take h.1 8, by simp [h.2.1], by rw [lval_take h.1, h.2.2]⟩
  refine Spec.gen_step (gSel_spec ρ₀ (s := xp))
    (fun vs hv => ⟨hxp.mono (by ext_tac), hS1.mono (by ext_tac), hA8.mono hv⟩) fun Vt vs23 e23 hVt => ?_
  rw [sel01] at hVt
  refine Spec.gen_step (gSel_spec ρ₀ (s := xp))
    (fun vs hv => ⟨hxp.mono (by ext_tac), hth8.mono (by ext_tac), hS2.mono (by ext_tac)⟩)
    fun Vf vs24 e24 hVf => ?_
  rw [sel01] at hVf
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono (by ext_tac), hVt.mono (by ext_tac), hVf.mono hv⟩) fun V vs25 e25 hV => ?_
  rw [sel01, hNv] at hV
  refine Spec.emit_step (w := ow (if xpos then d else 0))
    (fun vs hv => by
      rw [sem_sel (hxp.mono (by ext_tac)) (hdw.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)), sel01]
      split_ifs <;> rfl)
    fun e1 vs26 e26 he1 => ?_
  refine Spec.emit_step (w := ow (a2N D Wa Wb xpos inv).2)
    (fun vs hv => by
      rw [sem_sel (hiv.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (he1.mono hv), sel01, ← heq]
      split_ifs <;> rfl)
    fun e vs27 e27 he => ?_
  have he700 : (a2N D Wa Wb xpos inv).2 ≤ 700 := by rw [← heq]; split_ifs <;> omega
  exact Spec.last (hout ρ₀ c V e _ _ he700)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono (by ext_tac), he.mono hv⟩) fun _ _ _ h => h

/-! ## The chain -/

/-- The accurate path of `atan2` on the input words `inp 0` (`wa`), `inp 1` (`wb`) and `inp 2`
(the code), with the output `out`. -/
def gA2XG (out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ) (D : A2AccData) : Gen ℕ := do
  let wa ⇐ Gen.emit (.inp 0)
  let wb ⇐ Gen.emit (.inp 1)
  let qw ⇐ Gen.emit (.inp 2)
  gA2G out D wa wb qw

/-- The accurate path of `atan2_cr` on the input words. -/
abbrev gA2X (D : A2AccData) : Gen ℕ := gA2XG gA2Out D

/-- **The chain of the accurate path**: on an environment whose words `0`, `1`, `2` are `wa`,
`wb` and the code, its last word is `F N e` on `a2N D wa wb xpos inv`. -/
theorem gA2XG_run (ρ : Env Γ₀) {out : ℕ × ℕ × ℕ → List ℕ → ℕ → Gen ℕ} {F : ℕ → ℕ → ℕ}
    (hout : A2OutSpec out F) {D : A2AccData} (hD : A2LinOK D = true) {wa wb : BitVec 64}
    {xpos inv : Bool} (h0 : ρ.word 0 = wa) (h1 : ρ.word 1 = wb)
    (h2 : ρ.word 2 = ow (a2Code xpos inv)) (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    (Lin.run ρ (gA2XG out D 0).1 []).getD (gA2XG out D 0).2 0 =
      ow (F (a2N D wa.toNat wb.toNat xpos inv).1 (a2N D wa.toNat wb.toNat xpos inv).2) := by
  have hS : Spec ρ (gA2XG out D) (fun vs => vs = [])
      (fun o vs => Has vs o
        (ow (F (a2N D wa.toNat wb.toNat xpos inv).1 (a2N D wa.toNat wb.toNat xpos inv).2))) := by
    unfold gA2XG
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := ow wa.toNat) (fun _ _ => by
      simp only [Ins.sem]; rw [h0]; exact BitVec.eq_of_toNat_eq (ow_toNat wa.isLt).symm)
      fun a vs1 e1 ha => ?_
    refine Spec.emit_step (w := ow wb.toNat) (fun _ _ => by
      simp only [Ins.sem]; rw [h1]; exact BitVec.eq_of_toNat_eq (ow_toNat wb.isLt).symm)
      fun b vs2 e2 hb => ?_
    refine Spec.emit_step (w := ow (a2Code xpos inv)) (fun _ _ => by simp only [Ins.sem]; rw [h2])
      fun q vs3 e3 hq => ?_
    exact Spec.last (gA2G_spec ρ hout hD wa.isLt wb.isLt hP)
      (fun vs hv => ⟨ha.mono (by ext_tac), hb.mono (by ext_tac), hq.mono hv⟩) fun _ _ _ h => h
  have hS0 := hS [] rfl
  rw [List.length_nil] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  rw [List.nil_append] at hrun hhas
  rw [hrun, hhas.2]

/-- **The chain of the accurate path of `atan2_cr`**: its last word is `a2Acc D wa wb xpos inv`. -/
theorem gA2X_run (ρ : Env Γ₀) {D : A2AccData} (hD : A2LinOK D = true) {wa wb : BitVec 64}
    {xpos inv : Bool} (h0 : ρ.word 0 = wa) (h1 : ρ.word 1 = wb)
    (h2 : ρ.word 2 = ow (a2Code xpos inv)) (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    (Lin.run ρ (gA2X D 0).1 []).getD (gA2X D 0).2 0 = ow (a2Acc D wa.toNat wb.toNat xpos inv) :=
  gA2XG_run ρ gA2Out_out hD h0 h1 h2 hP

end Mathri.Atan2
