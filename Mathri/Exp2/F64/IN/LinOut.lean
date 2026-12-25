/-
The output of the accurate path of the binary64 `exp2_in` as a straight-line word program
(`gOutIn`), proved to compute `Mathri.Exp2.a64OutIn`: `gOut` of `mathri_exp2_cr` (`J`, the shift
`a`, the exponent `E` and the barrel shifter `gShr`), with `⌊⌊J/2^a⌋/2⌋` in place of the rounding
`⌊(⌊J/2^a⌋ + 1)/2⌋` and the bit 63 set when one of the limbs 0–4 of `R < 2^130` is nonzero.
-/
module

public import Mathri.Exp2.F64.CR.LinAcc
public import Mathri.Exp2.F64.IN.Acc
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin FloatLib.Floats

variable {Γ₀ : List Ty}

/-- `R < 2^160` is zero exactly when its limbs 0–4 sum to zero. -/
private theorem limbs_sum_zero (R : ℕ) (h : R < 2 ^ 160) :
    (R % 2 ^ 32 + R / 2 ^ 32 % 2 ^ 32 + R / 2 ^ 64 % 2 ^ 32 + R / 2 ^ 96 % 2 ^ 32 +
      R / 2 ^ 128 % 2 ^ 32 = 0 ↔ R = 0) := by
  have d2 : R / 2 ^ 64 = R / 2 ^ 32 / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have d3 : R / 2 ^ 96 = R / 2 ^ 64 / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have d4 : R / 2 ^ 128 = R / 2 ^ 96 / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have d5 : R / 2 ^ 160 = R / 2 ^ 128 / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have z5 : R / 2 ^ 160 = 0 := Nat.div_eq_of_lt h
  have m0 := Nat.mod_add_div R (2 ^ 32)
  have m1 := Nat.mod_add_div (R / 2 ^ 32) (2 ^ 32)
  have m2 := Nat.mod_add_div (R / 2 ^ 64) (2 ^ 32)
  have m3 := Nat.mod_add_div (R / 2 ^ 96) (2 ^ 32)
  have m4 := Nat.mod_add_div (R / 2 ^ 128) (2 ^ 32)
  rw [← d2] at m1
  rw [← d3] at m2
  rw [← d4] at m3
  rw [← d5, z5] at m4
  generalize R / 2 ^ 32 = q1 at *
  generalize R / 2 ^ 64 = q2 at *
  generalize R / 2 ^ 96 = q3 at *
  generalize R / 2 ^ 128 = q4 at *
  omega

/-- The output word from the 6 limbs of `R` and the word of `ie'`. -/
def gOutIn (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let one ⇐ Gen.noted "Truncated output: 2^x = (1 + R/2^128) * 2^(ie - 2048). Returns the"
    (Gen.noted "truncation c in bits 0-62, and bit 63 = 1 if it is inexact"
      (Gen.emit (.const 1)))
  let zr ⇐ Gen.emit (.const 0)
  let a2 ⇐ Gen.noted "\nJ = 2^53 + floor(R / 2^75), the significand with one extra bit"
    (Gen.emit (.shr (R.getD 2 0) 11))
  let a3 ⇐ Gen.emit (.shl (R.getD 3 0) 21)
  let a4 ⇐ Gen.emit (.shl (R.getD 4 0) 53)
  let s1 ⇐ Gen.emit (.add a2 a3)
  let s2 ⇐ Gen.emit (.add s1 a4)
  let c53 ⇐ Gen.emit (.const 0x20000000000000)
  let J ⇐ Gen.emit (.add s2 c53)
  let c1026 ⇐ Gen.noted "\nBelow ie = 1026 the result is subnormal: shift right by a = 1026 - ie"
    (Gen.noted "and use exponent E = 0; else a = 0 and E = ie - 1026"
      (Gen.emit (.const 1026)))
  let lt ⇐ Gen.emit (.ltu ie c1026)
  let d ⇐ Gen.emit (.sub c1026 ie)
  let a ⇐ Gen.emit (.sel lt d zr)
  let e1 ⇐ Gen.emit (.sub ie c1026)
  let E ⇐ Gen.emit (.sel lt zr e1)
  let sh ⇐ Gen.noted "Shift J right by a (barrel shifter); dropping one more bit truncates"
    (gShr one a J 0 6)
  let q2 ⇐ Gen.emit (.shr sh 1)
  let e52 ⇐ Gen.emit (.shl E 52)
  let t1 ⇐ Gen.noted "\nInexact if any of the limbs 0-4 of R (the bits below 2^160) is nonzero"
    (Gen.emit (.add (R.getD 0 0) (R.getD 1 0)))
  let t2 ⇐ Gen.emit (.add t1 (R.getD 2 0))
  let t3 ⇐ Gen.emit (.add t2 (R.getD 3 0))
  let t4 ⇐ Gen.emit (.add t3 (R.getD 4 0))
  let nz ⇐ Gen.emit (.ltu zr t4)
  let top ⇐ Gen.emit (.shl nz 63)
  let o1 ⇐ Gen.emit (.add q2 e52)
  Gen.emit (.add o1 top)

theorem gOutIn_spec (ρ₀ : Env Γ₀) {R : List ℕ} {ie IE : ℕ} (hR6 : R.length = 6)
    (hie : 973 ≤ IE) (hie' : IE ≤ 3071) :
    Spec ρ₀ (gOutIn R ie) (fun vs => Limbs vs R ∧ lval vs R < 2 ^ 128 ∧ Has vs ie (BitVec.ofNat 64 IE))
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64OutIn (lval vs R) IE))) := by
  unfold gOutIn
  refine Spec.start fun vs0 ⟨hR, hRv8, hie0⟩ => ?_
  have hRv : lval vs0 R < 2 ^ 130 := lt_trans hRv8 (by norm_num)
  set RV := lval vs0 R with hRV
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs1 e1 hone => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs2 e2 hzr => ?_
  have h2 := limbs_has hR (k := 2) (by omega)
  have h3 := limbs_has hR (k := 3) (by omega)
  have h4 := limbs_has hR (k := 4) (by omega)
  set R2 := vs0.getD (R.getD 2 0) 0
  set R3 := vs0.getD (R.getD 3 0) 0
  set R4 := vs0.getD (R.getD 4 0) 0
  have v2 : R2.toNat = RV / 2 ^ 64 % 2 ^ 32 := lval_limb hR (by omega)
  have v3 : R3.toNat = RV / 2 ^ 96 % 2 ^ 32 := lval_limb hR (by omega)
  have v4 : R4.toNat = RV / 2 ^ 128 % 2 ^ 32 := lval_limb hR (by omega)
  refine Spec.emit_step (w := R2 >>> 11) (fun vs hv => sem_shr (h2.mono (by ext_tac)) 11)
    fun a2 vs3 e3 ha2 => ?_
  refine Spec.emit_step (w := R3 <<< 21) (fun vs hv => sem_shl (h3.mono (by ext_tac)) 21)
    fun a3 vs4 e4 ha3 => ?_
  refine Spec.emit_step (w := R4 <<< 53) (fun vs hv => sem_shl (h4.mono (by ext_tac)) 53)
    fun a4 vs5 e5 ha4 => ?_
  refine Spec.emit_step (w := (R2 >>> 11) + (R3 <<< 21))
    (fun vs hv => sem_add (ha2.mono (by ext_tac)) (ha3.mono (by ext_tac))) fun s1 vs6 e6 hs1 => ?_
  refine Spec.emit_step (w := (R2 >>> 11) + (R3 <<< 21) + (R4 <<< 53))
    (fun vs hv => sem_add (hs1.mono (by ext_tac)) (ha4.mono (by ext_tac))) fun s2 vs7 e7 hs2 => ?_
  refine Spec.emit_step (w := 0x20000000000000) (fun _ _ => rfl) fun c53 vs8 e8 hc53 => ?_
  set JV := 2 ^ 53 + RV / 2 ^ 75 with hJV
  have t2 : (R2 >>> 11).toNat = RV / 2 ^ 64 % 2 ^ 32 / 2 ^ 11 := by rw [bv_shr, v2]
  have t3 : (R3 <<< 21).toNat = RV / 2 ^ 96 % 2 ^ 32 * 2 ^ 21 := by
    rw [bv_shl (by rw [v3]; omega), v3]
  have t4 : (R4 <<< 53).toNat = RV / 2 ^ 128 % 2 ^ 32 * 2 ^ 53 := by
    rw [bv_shl (by rw [v4]; omega), v4]
  have t12 : ((R2 >>> 11) + (R3 <<< 21)).toNat = RV / 2 ^ 64 % 2 ^ 32 / 2 ^ 11 + RV / 2 ^ 96 % 2 ^ 32 * 2 ^ 21 := by
    rw [bv_add (by rw [t2, t3]; omega), t2, t3]
  have t124 : ((R2 >>> 11) + (R3 <<< 21) + (R4 <<< 53)).toNat = RV / 2 ^ 75 := by
    rw [bv_add (by rw [t12, t4]; omega), t12, t4, out_J _ hRv]
  have tJ : ((R2 >>> 11) + (R3 <<< 21) + (R4 <<< 53) + 0x20000000000000).toNat = JV := by
    rw [bv_add (by rw [t124]; norm_num; omega), t124,
      show (0x20000000000000 : BitVec 64).toNat = 2 ^ 53 from rfl, hJV, Nat.add_comm]
  refine Spec.emit_step (w := BitVec.ofNat 64 JV)
    (fun vs hv => by
      rw [sem_add (hs2.mono (by ext_tac)) (hc53.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [tJ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    fun J vs9 e9 hJ => ?_
  -- the exponent words
  refine Spec.emit_step (w := 1026) (fun _ _ => rfl) fun c1026 vs10 e10 hc1026 => ?_
  have hIE : (BitVec.ofNat 64 IE).toNat = IE := by rw [BitVec.toNat_ofNat]; omega
  set LT : BitVec 64 := if IE < 1026 then 1 else 0 with hLT
  refine Spec.emit_step (w := LT)
    (fun vs hv => by
      rw [sem_ltu (hie0.mono (by ext_tac)) (hc1026.mono (by ext_tac)), hIE]; rfl) fun lt vs11 e11 hlt => ?_
  refine Spec.emit_step (w := 1026 - BitVec.ofNat 64 IE)
    (fun vs hv => sem_sub (hc1026.mono (by ext_tac)) (hie0.mono (by ext_tac))) fun d vs12 e12 hd => ?_
  set AV := if 1026 ≤ IE then 0 else 1026 - IE with hAV
  set EV := if 1026 ≤ IE then IE - 1026 else 0 with hEV
  have hAV53 : AV ≤ 53 := by rw [hAV]; split_ifs <;> omega
  have hEVb : EV ≤ 2045 := by rw [hEV]; split_ifs <;> omega
  refine Spec.emit_step (w := BitVec.ofNat 64 AV)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hd.mono (by ext_tac)) (hzr.mono (by ext_tac)), hLT, hAV]
      by_cases h : IE < 1026
      · rw [ite_t h, ite_f (show ¬ 1026 ≤ IE by omega), ite_t (show 0 < (1 : BitVec 64).toNat by decide)]
        refine BitVec.eq_of_toNat_eq ?_
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hIE]; exact le_trans h.le (by decide)), hIE,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rfl
      · rw [ite_f h, ite_t (show 1026 ≤ IE by omega), ite_f (show ¬ 0 < (0 : BitVec 64).toNat by decide)]
        rfl) fun a vs13 e13 ha => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 IE - 1026)
    (fun vs hv => sem_sub (hie0.mono (by ext_tac)) (hc1026.mono (by ext_tac))) fun e1' vs14 e14 he1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 EV)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hzr.mono (by ext_tac)) (he1.mono (by ext_tac)), hLT, hEV]
      by_cases h : IE < 1026
      · rw [ite_t h, ite_f (show ¬ 1026 ≤ IE by omega), ite_t (show 0 < (1 : BitVec 64).toNat by decide)]
        rfl
      · rw [ite_f h, ite_t (show 1026 ≤ IE by omega), ite_f (show ¬ 0 < (0 : BitVec 64).toNat by decide)]
        refine BitVec.eq_of_toNat_eq ?_
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hIE]; exact le_trans (by decide) (Nat.le_of_not_lt h)),
          hIE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rfl) fun E vs15 e15 hE => ?_
  -- the shift
  have hJ56 : JV < 2 ^ 56 := by omega
  have hA : (BitVec.ofNat 64 AV).toNat = AV := by rw [BitVec.toNat_ofNat]; omega
  refine Spec.gen_step (gShr_spec ρ₀ (one := one) (a := a) (A := BitVec.ofNat 64 AV) (V := JV) (by omega) 6 J 0)
    (fun vs hv => ⟨hone.mono (by ext_tac), ha.mono (by ext_tac), by
      rw [Nat.pow_zero, Nat.mod_one, Nat.pow_zero, Nat.div_one]; exact hJ.mono (by ext_tac)⟩)
    fun sh vs16 e16 hsh => ?_
  rw [hA, Nat.zero_add, Nat.mod_eq_of_lt (by omega : AV < 2 ^ 6)] at hsh
  have hsh56 : JV / 2 ^ AV < 2 ^ 56 := lt_of_le_of_lt (Nat.div_le_self _ _) hJ56
  refine Spec.emit_step (w := BitVec.ofNat 64 (JV / 2 ^ AV) >>> 1)
    (fun vs hv => sem_shr (hsh.mono hv) 1) fun q2 vs17 e17 hq2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 EV <<< 52)
    (fun vs hv => sem_shl (hE.mono (by ext_tac)) 52) fun e52 vs18 e18 he52 => ?_
  -- the sum of the limbs 0–4
  have h0 := limbs_has hR (k := 0) (by omega)
  have h1 := limbs_has hR (k := 1) (by omega)
  set R0 := vs0.getD (R.getD 0 0) 0
  set R1 := vs0.getD (R.getD 1 0) 0
  have v0 : R0.toNat = RV / 2 ^ (32 * 0) % 2 ^ 32 := lval_limb hR (by omega)
  have v1 : R1.toNat = RV / 2 ^ (32 * 1) % 2 ^ 32 := lval_limb hR (by omega)
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at v0
  rw [Nat.mul_one] at v1
  refine Spec.emit_step (w := R0 + R1)
    (fun vs hv => sem_add (h0.mono (by ext_tac)) (h1.mono (by ext_tac))) fun t1 vs19 e19 ht1 => ?_
  refine Spec.emit_step (w := R0 + R1 + R2)
    (fun vs hv => sem_add (ht1.mono hv) (h2.mono (by ext_tac))) fun t2 vs20 e20 ht2 => ?_
  refine Spec.emit_step (w := R0 + R1 + R2 + R3)
    (fun vs hv => sem_add (ht2.mono hv) (h3.mono (by ext_tac))) fun t3 vs21 e21 ht3 => ?_
  refine Spec.emit_step (w := R0 + R1 + R2 + R3 + R4)
    (fun vs hv => sem_add (ht3.mono hv) (h4.mono (by ext_tac))) fun t4 vs22 e22 ht4 => ?_
  set SV := RV % 2 ^ 32 + RV / 2 ^ 32 % 2 ^ 32 + RV / 2 ^ 64 % 2 ^ 32 + RV / 2 ^ 96 % 2 ^ 32 +
    RV / 2 ^ 128 % 2 ^ 32 with hSV
  have hS : (R0 + R1 + R2 + R3 + R4).toNat = SV := by
    have l1 : (R0 + R1).toNat = R0.toNat + R1.toNat := bv_add (by omega)
    have l2 : (R0 + R1 + R2).toNat = R0.toNat + R1.toNat + R2.toNat := by
      rw [bv_add (by rw [l1]; omega), l1]
    have l3 : (R0 + R1 + R2 + R3).toNat = R0.toNat + R1.toNat + R2.toNat + R3.toNat := by
      rw [bv_add (by rw [l2]; omega), l2]
    rw [bv_add (by rw [l3]; omega), l3, v0, v1, v2, v3, v4]
  set NZ : BitVec 64 := if RV = 0 then 0 else 1 with hNZ
  refine Spec.emit_step (w := NZ)
    (fun vs hv => by
      rw [sem_ltu (hzr.mono (by ext_tac)) (ht4.mono hv), hS, hNZ]
      have := limbs_sum_zero RV (lt_trans hRv (by norm_num))
      by_cases h : RV = 0
      · rw [ite_t h, ite_f (by simp; omega)]
      · rw [ite_f h, ite_t (by simp; omega)]) fun nz vs23 e23 hnz => ?_
  refine Spec.emit_step (w := NZ <<< 63)
    (fun vs hv => sem_shl (hnz.mono hv) 63) fun top vs24 e24 htop => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 (JV / 2 ^ AV) >>> 1) + (BitVec.ofNat 64 EV <<< 52))
    (fun vs hv => sem_add (hq2.mono (by ext_tac)) (he52.mono (by ext_tac))) fun o1 vs25 e25 ho1 => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial)
      (i := .add o1 top) (w := (BitVec.ofNat 64 (JV / 2 ^ AV) >>> 1) + (BitVec.ofNat 64 EV <<< 52) +
        (NZ <<< 63)))
    (fun vs hv => ⟨sem_add (ho1.mono hv) (htop.mono (by ext_tac)), trivial⟩) fun o vs hv ⟨ho, _⟩ => ?_
  have hout : a64OutIn RV IE = JV / 2 ^ AV / 2 + EV * 2 ^ 52 + (if RV = 0 then 0 else 2 ^ 63) := rfl
  rw [lval_mono hR (by ext_tac)]
  refine ⟨ho.1, ho.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
  have hE52 : (BitVec.ofNat 64 EV <<< 52).toNat = EV * 2 ^ 52 := by
    rw [bv_shl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hQ : (BitVec.ofNat 64 (JV / 2 ^ AV) >>> 1).toNat = JV / 2 ^ AV / 2 := by
    rw [bv_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have hT : (NZ <<< 63).toNat = if RV = 0 then 0 else 2 ^ 63 := by
    rw [hNZ]; split_ifs <;> rfl
  have hlow : JV / 2 ^ AV / 2 + EV * 2 ^ 52 < 2 ^ 63 := by
    have := Nat.div_le_self JV (2 ^ AV)
    have h128 : RV < 2 ^ 128 := hRv8
    by_cases h : 1026 ≤ IE
    · have : EV = IE - 1026 := by rw [hEV, ite_t h]
      omega
    · have : EV = 0 := by rw [hEV, ite_f h]
      omega
  have hlt64 : a64OutIn RV IE < 2 ^ 64 := by rw [hout]; split_ifs <;> omega
  have hO1 : ((BitVec.ofNat 64 (JV / 2 ^ AV) >>> 1) + (BitVec.ofNat 64 EV <<< 52)).toNat =
      JV / 2 ^ AV / 2 + EV * 2 ^ 52 := by
    rw [bv_add (by rw [hQ, hE52]; omega), hQ, hE52]
  rw [bv_add (by rw [hO1, hT]; split_ifs <;> omega), hO1, hT, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt64, hout]

end Mathri.Exp2
