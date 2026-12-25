/-
The output of the accurate path of the correctly rounded binary64 `exp2` as a straight-line word
program (`gOut`), proved to compute `Mathri.Exp2.a64Out`.

`J = 2^53 + ⌊R/2^75⌋` is assembled in one word from the limbs 2–4 of `R < 2^130`. The variable shift
`⌊J/2^a⌋` (`a ≤ 53`) is a barrel shifter (`gShr`): six stages, each shifting by `2^i` where the bit
`i` of `a` is set.
-/
module

public import Mathri.Exp2.F64.CR.LinRed
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

/-! ## The barrel shifter -/

/-- Stages `i, i + 1, …` (`n` of them) of the shift of the word `x` right by the word `a`; `one`
holds `1`. -/
def gShr (one a : ℕ) : ℕ → ℕ → ℕ → Gen ℕ
  | x, _, 0 => return x
  | x, i, n + 1 => do
      let b ⇐ Gen.emit (.shr a i)
      let bb ⇐ Gen.emit (.and b one)
      let y ⇐ Gen.emit (.shr x (2 ^ i))
      let z ⇐ Gen.emit (.sel bb y x)
      gShr one a z (i + 1) n

/-- One stage: the bit `i` of `A` adds `2^i` to the shift. -/
private theorem shr_stage (V A i : ℕ) :
    (if 0 < A / 2 ^ i % 2 then V / 2 ^ (A % 2 ^ i) / 2 ^ 2 ^ i else V / 2 ^ (A % 2 ^ i)) =
      V / 2 ^ (A % 2 ^ (i + 1)) := by
  rw [Nat.pow_succ, Nat.mod_mul]
  have : A / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : A / 2 ^ i % 2 = 0
  · rw [ite_f (by omega), h]; simp
  · rw [ite_t (by omega), show A / 2 ^ i % 2 = 1 by omega, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    simp

theorem gShr_spec (ρ₀ : Env Γ₀) {one a : ℕ} {A : BitVec 64} {V : ℕ} (hV : V < 2 ^ 64) :
    ∀ (n x i : ℕ), Spec ρ₀ (gShr one a x i n)
      (fun vs => Has vs one 1 ∧ Has vs a A ∧ Has vs x (BitVec.ofNat 64 (V / 2 ^ (A.toNat % 2 ^ i))))
      (fun z vs => Has vs z (BitVec.ofNat 64 (V / 2 ^ (A.toNat % 2 ^ (i + n)))))
  | 0, x, i => by
      unfold gShr
      exact Spec.pure fun vs h => h.2.2
  | n + 1, x, i => by
      unfold gShr
      refine Spec.start fun vs0 ⟨h1, ha, hx⟩ => ?_
      refine Spec.emit_step (w := A >>> i) (fun vs hv => sem_shr (ha.mono hv) i) fun b vs1 e1 hb => ?_
      refine Spec.emit_step (w := (A >>> i) &&& 1)
        (fun vs hv => sem_and (hb.mono hv) (h1.mono (by ext_tac))) fun bb vs2 e2 hbb => ?_
      refine Spec.emit_step (w := BitVec.ofNat 64 (V / 2 ^ (A.toNat % 2 ^ i)) >>> 2 ^ i)
        (fun vs hv => sem_shr (hx.mono (by ext_tac)) _) fun y vs3 e3 hy => ?_
      refine Spec.emit_step (w := BitVec.ofNat 64 (V / 2 ^ (A.toNat % 2 ^ (i + 1))))
        (fun vs hv => ?_) fun z vs4 e4 hz => ?_
      · rw [sem_sel (hbb.mono (by ext_tac)) (hy.mono (by ext_tac)) (hx.mono (by ext_tac)), ← shr_stage]
        have vbb : ((A >>> i) &&& 1).toNat = A.toNat / 2 ^ i % 2 := by
          have := bv_and_mask (A >>> i) 1 (by norm_num); rw [bv_shr] at this; exact this
        have hlt : ∀ k, V / 2 ^ k < 2 ^ 64 := fun k => lt_of_le_of_lt (Nat.div_le_self _ _) hV
        rw [vbb]
        split_ifs
        · refine BitVec.eq_of_toNat_eq ?_
          rw [bv_shr, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _),
            Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mod_eq_of_lt (hlt _)]
        · rfl
      refine Spec.last (gShr_spec ρ₀ hV n z (i + 1))
        (fun vs hv => ⟨h1.mono (by ext_tac), ha.mono (by ext_tac), hz.mono hv⟩) fun r vs _ h => ?_
      rw [show i + (n + 1) = i + 1 + n by omega]; exact h

/-! ## The arithmetic of the output -/

/-- `⌊R/2^75⌋` from the limbs 2, 3 and 4 of `R < 2^130`. -/
theorem out_J (R : ℕ) (h : R < 2 ^ 130) :
    R / 2 ^ 64 % 2 ^ 32 / 2 ^ 11 + R / 2 ^ 96 % 2 ^ 32 * 2 ^ 21 + R / 2 ^ 128 % 2 ^ 32 * 2 ^ 53 =
      R / 2 ^ 75 := by
  omega

/-! ## The output program -/

/-- The output word from the 6 limbs of `R` and the word of `ie'`. -/
def gOut (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let one ⇐ Gen.noted "\nOutput: J = 2^53 + floor(R / 2^75) holds the" <|
      Gen.noted "53-bit significand and one rounding bit." <|
      (Gen.emit (.const 1))
  let zr ⇐ Gen.emit (.const 0)
  let a2 ⇐ Gen.emit (.shr (R.getD 2 0) 11)
  let a3 ⇐ Gen.emit (.shl (R.getD 3 0) 21)
  let a4 ⇐ Gen.emit (.shl (R.getD 4 0) 53)
  let s1 ⇐ Gen.emit (.add a2 a3)
  let s2 ⇐ Gen.emit (.add s1 a4)
  let c53 ⇐ Gen.emit (.const 0x20000000000000)
  let J ⇐ Gen.emit (.add s2 c53)
  let c1026 ⇐ Gen.noted "Biased exponent ie below 1026: subnormal result," <|
      Gen.noted "shift J right by 1026 - ie; else E = ie - 1026." <|
      (Gen.emit (.const 1026))
  let lt ⇐ Gen.emit (.ltu ie c1026)
  let d ⇐ Gen.emit (.sub c1026 ie)
  let a ⇐ Gen.emit (.sel lt d zr)
  let e1 ⇐ Gen.emit (.sub ie c1026)
  let E ⇐ Gen.emit (.sel lt zr e1)
  let sh ⇐ gShr one a J 0 6
  let q1 ⇐ Gen.noted "Round to nearest on the last bit, then add the exponent field." <|
      (Gen.emit (.add sh one))
  let q2 ⇐ Gen.emit (.shr q1 1)
  let e52 ⇐ Gen.emit (.shl E 52)
  Gen.emit (.add q2 e52)

theorem gOut_spec (ρ₀ : Env Γ₀) {R : List ℕ} {ie IE : ℕ} (hR6 : R.length = 6)
    (hie : 973 ≤ IE) (hie' : IE ≤ 3071) :
    Spec ρ₀ (gOut R ie) (fun vs => Limbs vs R ∧ lval vs R < 2 ^ 130 ∧ Has vs ie (BitVec.ofNat 64 IE))
      (fun o vs => Has vs o (BitVec.ofNat 64 (a64Out (lval vs R) IE)) ∧ a64Out (lval vs R) IE < 2 ^ 64) := by
  unfold gOut
  refine Spec.start fun vs0 ⟨hR, hRv, hie0⟩ => ?_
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
  refine Spec.emit_step (w := BitVec.ofNat 64 (JV / 2 ^ AV) + 1)
    (fun vs hv => sem_add (hsh.mono hv) (hone.mono (by ext_tac))) fun q1 vs17 e17 hq1 => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 (JV / 2 ^ AV) + 1) >>> 1)
    (fun vs hv => sem_shr (hq1.mono hv) 1) fun q2 vs18 e18 hq2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 EV <<< 52)
    (fun vs hv => sem_shl (hE.mono (by ext_tac)) 52) fun e52 vs19 e19 he52 => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial)
      (i := .add q2 e52) (w := ((BitVec.ofNat 64 (JV / 2 ^ AV) + 1) >>> 1) + (BitVec.ofNat 64 EV <<< 52)))
    (fun vs hv => ⟨sem_add (hq2.mono (by ext_tac)) (he52.mono hv), trivial⟩) fun o vs hv ⟨ho, _⟩ => ?_
  have hout : a64Out RV IE = (JV / 2 ^ AV + 1) / 2 + EV * 2 ^ 52 := rfl
  have hlt64 : a64Out RV IE < 2 ^ 64 := by rw [hout]; omega
  rw [lval_mono hR (by ext_tac)]
  refine ⟨⟨ho.1, ho.2.trans (BitVec.eq_of_toNat_eq ?_)⟩, hlt64⟩
  have hE52 : (BitVec.ofNat 64 EV <<< 52).toNat = EV * 2 ^ 52 := by
    rw [bv_shl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hQ : ((BitVec.ofNat 64 (JV / 2 ^ AV) + 1) >>> 1).toNat = (JV / 2 ^ AV + 1) / 2 := by
    rw [bv_shr, bv_add (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [bv_add (by rw [hQ, hE52]; omega), hQ, hE52, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hout]

end Mathri.Exp2
