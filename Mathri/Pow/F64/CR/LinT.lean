/-
The exponent of the accurate path of the correctly rounded binary64 `pow` as a straight-line word
program (`gPT`), proved to compute `Mathri.Pow.paToff` from the 11 limbs of `S1` and `S2` and the word
of `y`.

`|S1 - S2|` is one of the two differences, by the top limb of `S1 - S2 + 2^352`. The variable shift
`⌊Y·S/2^(1139 - e)⌋` (`953 ≤ e ≤ 1086`) is a product: `Y·S·2^r·2^(32q)`, `e - 953 = 32q + r`, with
`2^r` a word shifted by `r` and `2^(32q)` read from a table of 5 entries of 5 limbs, then shifted
right by the constant `186`. `Toff = 2048·2^256 ± T` in 9 limbs, for `T ≤ 2^267`.
-/
import Mathri.Pow.F64.CR.LinLog

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `2^(32i)` for `i < 5`. -/
def powL : List ℕ := [1, 2 ^ 32, 2 ^ 64, 2 ^ 96, 2 ^ 128]

theorem powL_getD {i : ℕ} (h : i < 5) : powL.getD i 0 = 2 ^ (32 * i) := by
  interval_cases i <;> rfl

theorem ow_xor01 (a b : Bool) :
    ow (if a then 1 else 0) ^^^ ow (if b then 1 else 0) = ow (if a != b then 1 else 0) := by
  cases a <;> cases b <;> rfl

/-- `x·2^d/2^186 = x/2^(186 - d)`. -/
theorem mul_pow_div186 (x d : ℕ) (hd : d ≤ 186) : x * 2 ^ d / 2 ^ 186 = x / 2 ^ (186 - d) := by
  rw [show (2 : ℕ) ^ 186 = 2 ^ (186 - d) * 2 ^ d by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_div_mul_right _ _ (by positivity)]

/-- `Toff` from the 11 limbs of `S1`, `S2` and the word `wy` of `y`. -/
def gPT (mask one : ℕ) (S1 S2 : List ℕ) (wy : ℕ) : Gen (List ℕ) := do
  let d1 ← subLimbs mask one S1 S2
  let d2 ← subLimbs mask one S2 S1
  let S ← selLimbs (d1.getD 11 0) (d1.take 11) (d2.take 11)
  let cM ← Gen.emit (.const (ow (2 ^ 52 - 1)))
  let fr ← Gen.emit (.and wy cM)
  let c52 ← Gen.emit (.const (ow (2 ^ 52)))
  let Y ← Gen.emit (.add fr c52)
  let y0 ← Gen.emit (.and Y mask)
  let y1 ← Gen.emit (.shr Y 32)
  let e1 ← Gen.emit (.shr wy 52)
  let cE ← Gen.emit (.const (ow (2 ^ 11 - 1)))
  let be ← Gen.emit (.and e1 cE)
  let c953 ← Gen.emit (.const (ow 953))
  let d ← Gen.emit (.sub be c953)
  let c31 ← Gen.emit (.const (ow (2 ^ 5 - 1)))
  let r ← Gen.emit (.and d c31)
  let q ← Gen.emit (.shr d 5)
  let p ← Gen.emit (.shlv one r)
  let c5 ← Gen.emit (.const (ow 5))
  let qb ← Gen.emit (.mul q c5)
  let Q ← tabLimbs (limbTab powL 5 32) qb 0 5
  let P1 ← mulLimbs mask [y0, y1] S
  let P2 ← mulLimbs mask [p] P1
  let P3 ← mulLimbs mask Q P2
  let k26 ← Gen.emit (.const (ow 26))
  let U ← shrWin mask k26 (P3.drop 5)
  let sg ← Gen.emit (.shr wy 63)
  let ng ← Gen.emit (.xor (d1.getD 11 0) one)
  let tn ← Gen.emit (.xor ng sg)
  let C ← constLimbs (2048 * 2 ^ 256) 9
  let A ← addRow mask none C (U.take 9)
  let B ← subLimbs mask one C (U.take 9)
  selLimbs tn (B.take 9) (A.take 9)

/-- **The exponent as a word program.** -/
theorem gPT_spec (ρ₀ : Env Γ₀) {mask one wy : ℕ} {S1 S2 : List ℕ} {Wy : ℕ} (hWy : Wy < 2 ^ 64)
    (hS1 : S1.length = 11) (hS2 : S2.length = 11)
    (hbe1 : 953 ≤ Wy / 2 ^ 52 % 2048) (hbe2 : Wy / 2 ^ 52 % 2048 ≤ 1086) :
    Spec ρ₀ (gPT mask one S1 S2 wy)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs S1 ∧ Limbs vs S2 ∧ Has vs wy (ow Wy) ∧
        paTAbs (lval vs S1) (lval vs S2) Wy ≤ 2 ^ 267)
      (fun o vs => Limbs vs o ∧ o.length = 9 ∧ lval vs o = paToff (lval vs S1) (lval vs S2) Wy) := by
  unfold gPT
  refine Spec.start fun vs0 ⟨hm, hone, hs1, hs2, hwy, hTle⟩ => ?_
  set V1 := lval vs0 S1 with hV1
  set V2 := lval vs0 S2 with hV2
  have hV1lt : V1 < 2 ^ 352 := by have := lval_lt hs1; rwa [hS1] at this
  have hV2lt : V2 < 2 ^ 352 := by have := lval_lt hs2; rwa [hS2] at this
  -- the two differences
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) S1 S2 (by rw [hS1, hS2]))
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hs1 hv, Limbs.mono hs2 hv⟩)
    fun d1 vs1 e1 ⟨hd11, hd12, hd13⟩ => ?_
  rw [hS1] at hd12
  have hd1v : lval vs1 d1 = V1 + 2 ^ (32 * 11) - V2 := by
    rw [lval_mono hs2 e1, lval_mono hs1 e1, hS1] at hd13; omega
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) S2 S1 (by rw [hS1, hS2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hs2 (by ext_tac),
      Limbs.mono hs1 (by ext_tac)⟩)
    fun d2 vs2 e2 ⟨hd21, hd22, hd23⟩ => ?_
  rw [hS2] at hd22
  have hd2v : lval vs2 d2 = V2 + 2 ^ (32 * 11) - V1 := by
    rw [lval_mono hs1 (by ext_tac), lval_mono hs2 (by ext_tac), hS2] at hd23; omega
  -- the top limb of `d1`: `1` exactly when `S2 ≤ S1`
  set ge : ℕ := if V2 ≤ V1 then 1 else 0 with hge
  have hge2 : ge < 2 ^ 64 := by rw [hge]; split_ifs <;> norm_num
  have htop : lval vs1 d1 / 2 ^ (32 * 11) % 2 ^ 32 = ge := by
    rw [hd1v, hge]; split_ifs with h
    · rw [show V1 + 2 ^ (32 * 11) - V2 = (V1 - V2) + 2 ^ (32 * 11) * 1 by omega,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]; norm_num
    · rw [Nat.div_eq_of_lt (by omega)]; simp
  have hgeH : Has vs2 (d1.getD 11 0) (ow ge) := by
    have h := limbs_has hd11 (k := 11) (by omega)
    have hv := lval_limb hd11 (k := 11) (by omega)
    exact Has.mono ⟨h.1, BitVec.eq_of_toNat_eq (by rw [hv, htop, ow_toNat hge2])⟩ (by ext_tac)
  set SV := if V1 < V2 then V2 - V1 else V1 - V2 with hSV
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := d1.getD 11 0) (w := ow ge) (d1.take 11) (d2.take 11)
      (by simp [hd12, hd22]))
    (fun vs hv => ⟨hgeH.mono hv, Limbs.mono (Limbs.take hd11 11) (by ext_tac), Limbs.mono (Limbs.take hd21 11) hv⟩)
    fun S vs3 e3 ⟨hS1', hS2', hS3'⟩ => ?_
  have hSv : lval vs3 S = SV := by
    rw [hS3', lval_mono (Limbs.take hd11 11) (by ext_tac), lval_take hd11,
      lval_mono (Limbs.take hd21 11) (by ext_tac), lval_take hd21, ow_toNat hge2, hSV, hge, hd1v, hd2v]
    by_cases h : V2 ≤ V1
    · rw [ite_eq_left h, ite_eq_left (by norm_num), ite_eq_right (by omega),
        show V1 + 2 ^ (32 * 11) - V2 = (V1 - V2) + 2 ^ (32 * 11) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by norm_num), ite_eq_left (by omega),
        show V2 + 2 ^ (32 * 11) - V1 = (V2 - V1) + 2 ^ (32 * 11) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hSn : S.length = 11 := by rw [hS2']; simp [hd12]
  -- `Y` in two limbs
  set Yv := 2 ^ 52 + Wy % 2 ^ 52 with hYv
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun cM vs4 e4 hcM => ?_
  refine Spec.emit_step (w := ow (Wy % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hwy.mono (by ext_tac)) (hcM.mono hv), ow_and hWy (by norm_num)])
    fun fr vs5 e5 hfr => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs6 e6 hc52 => ?_
  refine Spec.emit_step (w := ow Yv)
    (fun vs hv => by rw [sem_add (hfr.mono (by ext_tac)) (hc52.mono hv), ow_add, hYv, Nat.add_comm])
    fun Y vs7 e7 hY => ?_
  have hYlt : Yv < 2 ^ 53 := by omega
  refine Spec.emit_step (w := ow (Yv % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hY.mono hv) (hm.mono (by ext_tac)), ow_and32 (by omega)])
    fun y0 vs8 e8 hy0 => ?_
  refine Spec.emit_step (w := ow (Yv / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hY.mono (by ext_tac)), ow_shr (by omega)]) fun y1 vs9 e9 hy1 => ?_
  have hYl : Limbs vs9 [y0, y1] :=
    Limbs.append (Limbs.of_has (hy0.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; omega))
      (Limbs.of_has hy1 (by rw [ow_toNat (by omega)]; omega))
  have hYlv : lval vs9 [y0, y1] = Yv := by
    rw [lval_cons, lval_single, (hy0.mono (by ext_tac)).2, hy1.2, ow_toNat (by omega), ow_toNat (by omega)]
    omega
  -- the exponent field and `e - 953 = 32q + r`
  set be := Wy / 2 ^ 52 % 2048 with hbe
  refine Spec.emit_step (w := ow (Wy / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hwy.mono (by ext_tac)), ow_shr hWy]) fun e1w vs10 e10 he1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun cE vs11 e11 hcE => ?_
  refine Spec.emit_step (w := ow be)
    (fun vs hv => by
      rw [sem_and (he1.mono (by ext_tac)) (hcE.mono hv), ow_and (by omega) (by norm_num), hbe]; norm_num)
    fun bw vs12 e12 hbw => ?_
  refine Spec.emit_step (w := ow 953) (fun _ _ => rfl) fun c953 vs13 e13 hc953 => ?_
  set dv := be - 953 with hdv
  refine Spec.emit_step (w := ow dv)
    (fun vs hv => by rw [sem_sub (hbw.mono (by ext_tac)) (hc953.mono hv), ow_sub hbe1 (by omega)])
    fun dw vs14 e14 hd => ?_
  refine Spec.emit_step (w := ow (2 ^ 5 - 1)) (fun _ _ => rfl) fun c31 vs15 e15 hc31 => ?_
  refine Spec.emit_step (w := ow (dv % 2 ^ 5))
    (fun vs hv => by rw [sem_and (hd.mono (by ext_tac)) (hc31.mono hv), ow_and (by omega) (by norm_num)])
    fun rw' vs16 e16 hr => ?_
  refine Spec.emit_step (w := ow (dv / 2 ^ 5))
    (fun vs hv => by rw [sem_shr (hd.mono (by ext_tac)), ow_shr (by omega)]) fun qw vs17 e17 hq => ?_
  refine Spec.emit_step (w := ow (2 ^ (dv % 2 ^ 5)))
    (fun vs hv => by
      rw [sem_shlv (hone.mono (by ext_tac)) (hr.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64) = ow 1 from rfl, ow_shl, Nat.one_mul])
    fun pw vs18 e18 hp => ?_
  have hpl : Limbs vs18 [pw] := Limbs.of_has hp (by
    rw [ow_toNat (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hplv : lval vs18 [pw] = 2 ^ (dv % 2 ^ 5) := by
    rw [lval_single, hp.2, ow_toNat (Nat.pow_lt_pow_right (by norm_num) (by omega))]
  refine Spec.emit_step (w := ow 5) (fun _ _ => rfl) fun c5 vs19 e19 hc5 => ?_
  refine Spec.emit_step (w := ow (dv / 2 ^ 5 * 5))
    (fun vs hv => by rw [sem_mul (hq.mono (by ext_tac)) (hc5.mono hv), ow_mul]) fun qb vs20 e20 hqb => ?_
  have vqb : (ow (dv / 2 ^ 5 * 5)).toNat = 5 * (dv / 2 ^ 5) := by rw [ow_toNat (by omega)]; ring
  have hq5 : dv / 2 ^ 5 < 5 := by omega
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab powL 5 32) (base := qb) (b := ow (dv / 2 ^ 5 * 5))
    (limbTab_lt powL 5 32) 0 5 (by rw [vqb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hqb.mono hv) fun Q vs21 e21 ⟨hQ1, hQ2, hQ3⟩ => ?_
  rw [vqb, Nat.add_zero, limbTab_val _ hq5 (by norm_num), powL_getD hq5,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hQ3
  -- the products
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [y0, y1] S (by rw [hSn]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hYl (by ext_tac), Limbs.mono hS1' (by ext_tac)⟩)
    fun P1 vs22 e22 ⟨hP11, hP12, hP13⟩ => ?_
  rw [lval_mono hYl (by ext_tac), hYlv, lval_mono hS1' (by ext_tac), hSv] at hP13
  rw [hSn] at hP12
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [pw] P1 (by rw [hP12]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hpl (by ext_tac), Limbs.mono hP11 hv⟩)
    fun P2 vs23 e23 ⟨hP21, hP22, hP23⟩ => ?_
  rw [lval_mono hpl (by ext_tac), hplv, lval_mono hP11 e23, hP13] at hP23
  rw [hP12] at hP22
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) Q P2 (by rw [hQ2, hP22]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hQ1 (by ext_tac), Limbs.mono hP21 hv⟩)
    fun P3 vs24 e24 ⟨hP31, hP32, hP33⟩ => ?_
  rw [lval_mono hQ1 (by ext_tac), hQ3, lval_mono hP21 e24, hP23] at hP33
  rw [hQ2, hP22] at hP32
  refine Spec.emit_step (w := ow 26) (fun _ _ => rfl) fun k26 vs25 e25 hk26 => ?_
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := k26) (K := ow 26) (r := 26) rfl (by norm_num)
      (P3.drop 5))
    (fun vs hv => ⟨hm.mono (by ext_tac), hk26.mono hv, Limbs.mono (Limbs.drop hP31 5) (by ext_tac)⟩)
    fun U vs26 e26 ⟨hU1, hU2, hU3⟩ => ?_
  rw [lval_mono (Limbs.drop hP31 5) (by ext_tac), lval_drop hP31] at hU3
  simp only [List.length_drop, hP32] at hU2 hU3
  -- `T`
  set TV := paTAbs V1 V2 Wy with hTV
  have hT : lval vs26 (U.take 9) = TV := by
    have e : 2 ^ (32 * (dv / 2 ^ 5)) * (2 ^ (dv % 2 ^ 5) * (Yv * SV)) = Yv * SV * 2 ^ dv := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show 32 * (dv / 2 ^ 5) + dv % 2 ^ 5 = dv by omega]; ring
    have hTv : lval vs26 U = TV % 2 ^ (32 * 13) := by
      rw [hU3, hP33, e, Nat.div_div_eq_div_mul, ← Nat.pow_add, mul_pow_div186 _ _ (by omega), hTV]
      simp only [paTAbs, ← hSV, ← hYv, ← hbe, show 186 - dv = 1139 - be by omega, List.length_cons,
        List.length_nil]
    rw [lval_take hU1, hTv, Nat.mod_eq_of_lt (lt_of_le_of_lt hTle (by norm_num)),
      Nat.mod_eq_of_lt (lt_of_le_of_lt hTle (by norm_num))]
  have hTl : Limbs vs26 (U.take 9) := Limbs.take hU1 9
  have hTn : (U.take 9).length = 9 := by simp [hU2]
  -- the sign
  have hsgv : Wy / 2 ^ 63 = if Wy / 2 ^ 63 % 2 = 1 then 1 else 0 := by split_ifs <;> omega
  refine Spec.emit_step (w := ow (if Wy / 2 ^ 63 % 2 = 1 then 1 else 0))
    (fun vs hv => by rw [sem_shr (hwy.mono (by ext_tac)), ow_shr hWy, ← hsgv]) fun sg vs27 e27 hsg => ?_
  refine Spec.emit_step (w := ow (if decide (V1 < V2) then 1 else 0))
    (fun vs hv => by
      rw [sem_xor (hgeH.mono (by ext_tac)) (hone.mono (by ext_tac)), hge]
      have : (1 : BitVec 64) = ow (if true then 1 else 0) := rfl
      rw [this, show (if V2 ≤ V1 then 1 else 0 : ℕ) = if decide (V2 ≤ V1) then 1 else 0 by simp, ow_xor01]
      congr 2; by_cases h : V1 < V2 <;> simp [h, Nat.not_le.2, Nat.le_of_not_lt])
    fun ng vs28 e28 hng => ?_
  refine Spec.emit_step (w := ow (if paTNeg V1 V2 Wy then 1 else 0))
    (fun vs hv => by
      rw [sem_xor (hng.mono (by ext_tac)) (hsg.mono (by ext_tac)),
        show (if Wy / 2 ^ 63 % 2 = 1 then 1 else 0 : ℕ) = if decide (Wy / 2 ^ 63 % 2 = 1) then 1 else 0 by simp,
        ow_xor01]; rfl)
    fun tn vs29 e29 htn => ?_
  -- `Toff`
  refine Spec.gen_step (constLimbs_spec ρ₀ (2048 * 2 ^ 256) 9) (fun _ _ => trivial)
    fun C vs30 e30 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hC3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) C (U.take 9) (by rw [hC2, hTn]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hC1 hv, Limbs.mono hTl (by ext_tac)⟩)
    fun A vs31 e31 ⟨hA1, hA2, hA3⟩ => ?_
  rw [lval_mono hC1 e31, hC3, lval_mono hTl (by ext_tac), hT, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.add_zero] at hA3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) C (U.take 9) (by rw [hC2, hTn]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hC1 (by ext_tac),
      Limbs.mono hTl (by ext_tac)⟩)
    fun B vs32 e32 ⟨hB1, hB2, hB3⟩ => ?_
  rw [lval_mono hC1 (by ext_tac), hC3, lval_mono hTl (by ext_tac), hT, hC2] at hB3
  refine Spec.last (selLimbs_spec ρ₀ (c := tn) (w := ow (if paTNeg V1 V2 Wy then 1 else 0)) (B.take 9) (A.take 9)
      (by simp [hB2, hA2, hC2]))
    (fun vs hv => ⟨htn.mono (by ext_tac), Limbs.mono (Limbs.take hB1 9) (by ext_tac),
      Limbs.mono (Limbs.take hA1 9) (by ext_tac)⟩)
    fun o vs hv ⟨ho1, ho2, ho3⟩ => ?_
  refine ⟨ho1, by simp [ho2, hB2, hC2], ?_⟩
  rw [ho3, lval_mono (Limbs.take hB1 9) (by ext_tac), lval_take hB1, lval_mono (Limbs.take hA1 9) (by ext_tac),
    lval_take hA1, ow_sel (by split_ifs <;> norm_num), ite_pos01, lval_mono hs1 (by ext_tac),
    lval_mono hs2 (by ext_tac), ← hV1, ← hV2, hA3]
  unfold paToff
  rw [← hTV]
  split_ifs
  · rw [show lval vs32 B = (2048 * 2 ^ 256 - TV) + 2 ^ (32 * 9) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

end Mathri.Pow
