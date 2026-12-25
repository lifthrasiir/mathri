/-
The output of the binary64 `atan2_in` accurate path as a word program (`gA2OutZ`): the word
`a2OutZ N e` from the 8 limbs of `N` and the word of `e`, as `cr`'s `gA2Out` without the round bit
and the failure test. `gA2XZ` is `cr`'s accurate path (`Mathri.Atan2.gA2XG`) with this output.
-/
module

public import Mathri.Atan2.F64.CR.LinAcc
public import Mathri.Atan2.F64.IN.AccOut

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word `a2OutZ N e` from the 8 limbs of `N` and the word `ew` of `e`. -/
def gA2OutZ (c : ℕ × ℕ × ℕ) (N : List ℕ) (ew : ℕ) : Gen ℕ := do
  let c31 ⇐ Gen.noted "Truncate N to a double: count its leading zeros k, at most 3."
    (Gen.emit (.const (ow (2 ^ 31))))
  let c30 ⇐ Gen.emit (.const (ow (2 ^ 30)))
  let c29 ⇐ Gen.emit (.const (ow (2 ^ 29)))
  let b1 ⇐ Gen.emit (.ltu (N.getD 7 0) c31)
  let b2 ⇐ Gen.emit (.ltu (N.getD 7 0) c30)
  let b3 ⇐ Gen.emit (.ltu (N.getD 7 0) c29)
  let k1 ⇐ Gen.emit (.add b1 b2)
  let k ⇐ Gen.emit (.add k1 b3)
  let p ⇐ Gen.noted "Shift N left by k." (Gen.emit (.shlv c.2.1 k))
  let Np ⇐ mulLimbs c.1 [p] N
  let n7 ⇐ Gen.noted "K: the top 53 bits of N, truncated, the leading one adding to the exponent."
    (Gen.emit (.shl (Np.getD 7 0) 21))
  let n6 ⇐ Gen.emit (.shr (Np.getD 6 0) 11)
  let K ⇐ Gen.emit (.add n7 n6)
  let c1023 ⇐ Gen.noted "Add the exponent field (1023 - k - e) << 52." (Gen.emit (.const (ow 1023)))
  let e1 ⇐ Gen.emit (.sub c1023 k)
  let e2 ⇐ Gen.emit (.sub e1 ew)
  let ex ⇐ Gen.emit (.shl e2 52)
  Gen.emit (.add ex K)

/-- **The truncating output as a word program.** -/
theorem gA2OutZ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {N : List ℕ} {ew Nv e : ℕ} (he : e ≤ 700) :
    Spec ρ₀ (gA2OutZ c N ew) (fun vs => Cst vs c ∧ LV vs N 8 Nv ∧ Has vs ew (ow e))
      (fun o vs => Has vs o (ow (a2OutZ Nv e))) := by
  unfold gA2OutZ
  refine Spec.start fun vs0 ⟨hc, hN, hew⟩ => ?_
  have hNlt : Nv < 2 ^ 256 := hN.lt
  have h7 := hN.limb (k := 7) (by norm_num)
  set top := Nv / 2 ^ (32 * 7) % 2 ^ 32 with htop
  have htop32 : top < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  refine Spec.emit_step (w := ow (2 ^ 31)) (fun _ _ => rfl) fun c31 vs1 e1 hc31 => ?_
  refine Spec.emit_step (w := ow (2 ^ 30)) (fun _ _ => rfl) fun c30 vs2 e2 hc30 => ?_
  refine Spec.emit_step (w := ow (2 ^ 29)) (fun _ _ => rfl) fun c29 vs3 e3 hc29 => ?_
  refine Spec.emit_step (w := ow (if top < 2 ^ 31 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (h7.mono (by ext_tac)) (hc31.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun b1 vs4 e4 hb1 => ?_
  refine Spec.emit_step (w := ow (if top < 2 ^ 30 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (h7.mono (by ext_tac)) (hc30.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun b2 vs5 e5 hb2 => ?_
  refine Spec.emit_step (w := ow (if top < 2 ^ 29 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (h7.mono (by ext_tac)) (hc29.mono (by ext_tac)), ow_ltu (by omega) (by norm_num)])
    fun b3 vs6 e6 hb3 => ?_
  refine Spec.emit_step (w := ow ((if top < 2 ^ 31 then 1 else 0) + (if top < 2 ^ 30 then 1 else 0)))
    (fun vs hv => by rw [sem_add (hb1.mono (by ext_tac)) (hb2.mono (by ext_tac)), ow_add])
    fun k1 vs7 e7 hk1 => ?_
  have hK := a2K_top hNlt
  rw [← htop] at hK
  have hKle := a2K_le Nv
  refine Spec.emit_step (w := ow (a2K Nv))
    (fun vs hv => by rw [sem_add (hk1.mono hv) (hb3.mono (by ext_tac)), ow_add, hK])
    fun k vs8 e8 hk => ?_
  refine Spec.emit_step (w := ow (2 ^ a2K Nv)) (fun vs hv => by
      rw [sem_shlv (hc.2.1.mono (by ext_tac)) (hk.mono hv)]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_shiftLeft, ow_toNat (by omega),
        ow_toNat (Nat.pow_lt_pow_right (by norm_num) (by omega)),
        Nat.mod_eq_of_lt (a := a2K Nv) (by omega), show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))])
    fun p vs9 e9 hp => ?_
  have hpv : LV vs9 [p] 1 (2 ^ a2K Nv) :=
    LV.single hp (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hKle) (by norm_num))
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hpv.mono hv, hN.mono (by ext_tac)⟩) fun Np vs10 e10 hNp => ?_
  set Npv := Nv * 2 ^ a2K Nv with hNpv
  have hNpb : Npv < 2 ^ 256 := a2K_shift hNlt
  have hNp8 := (hNp.eq (Nat.mul_comm _ _)).take 8 (by norm_num) hNpb
  have hN7 := hNp8.limb (k := 7) (by norm_num)
  have hN6 := hNp8.limb (k := 6) (by norm_num)
  have hN6' : List.getD (Np.take 8) 6 0 = Np.getD 6 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by norm_num),
      ← List.getD_eq_getElem?_getD]
  have hN7' : List.getD (Np.take 8) 7 0 = Np.getD 7 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by norm_num),
      ← List.getD_eq_getElem?_getD]
  rw [hN7'] at hN7
  rw [hN6'] at hN6
  refine Spec.emit_step (w := ow (Npv / 2 ^ (32 * 7) % 2 ^ 32 * 2 ^ 21))
    (fun vs hv => by rw [sem_shl (hN7.mono hv), ow_shl]) fun n7 vs17 e17 hn7 => ?_
  refine Spec.emit_step (w := ow (Npv / 2 ^ (32 * 6) % 2 ^ 32 / 2 ^ 11))
    (fun vs hv => by
      rw [sem_shr (hN6.mono (by ext_tac)),
        ow_shr (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))])
    fun n6 vs18 e18 hn6 => ?_
  refine Spec.emit_step (w := ow (Npv / 2 ^ 203))
    (fun vs hv => by rw [sem_add (hn7.mono (by ext_tac)) (hn6.mono hv), ow_add, b_lead hNpb])
    fun K vs19 e19 hKw => ?_
  refine Spec.emit_step (w := ow 1023) (fun _ _ => rfl) fun c1023 vs22 e22 hc1023 => ?_
  refine Spec.emit_step (w := ow (1023 - a2K Nv))
    (fun vs hv => by
      rw [sem_sub (hc1023.mono hv) (hk.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun ke vs23 e23 hke => ?_
  refine Spec.emit_step (w := ow (1023 - a2K Nv - e))
    (fun vs hv => by
      rw [sem_sub (hke.mono hv) (hew.mono (by ext_tac)), ow_sub (by omega) (by omega)])
    fun e2 vs24 e24 he2 => ?_
  refine Spec.emit_step (w := ow ((1023 - a2K Nv - e) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (he2.mono hv), ow_shl]) fun ex vs25 e25 hex => ?_
  exact Spec.last (Spec.emit (ρ₀ := ρ₀) (w := ow (a2OutZ Nv e)) (F := fun _ => True)
      (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hex.mono hv) (hKw.mono (by ext_tac)), ow_add]; rfl, trivial⟩)
    fun _ _ _ h => h.1

theorem gA2OutZ_out : A2OutSpec gA2OutZ a2OutZ := fun ρ₀ _ _ _ _ _ he => gA2OutZ_spec ρ₀ he

/-- The accurate path of `atan2_in` on the input words. -/
abbrev gA2XZ (D : A2AccData) : Gen ℕ := gA2XG gA2OutZ D

/-- **The chain of the accurate path of `atan2_in`**: its last word is
`a2AccIn D wa wb xpos inv`. -/
theorem gA2XZ_run (ρ : Env Γ₀) {D : A2AccData} (hD : A2LinOK D = true) {wa wb : BitVec 64}
    {xpos inv : Bool} (h0 : ρ.word 0 = wa) (h1 : ρ.word 1 = wb)
    (h2 : ρ.word 2 = ow (a2Code xpos inv)) (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    (Lin.run ρ (gA2XZ D 0).1 []).getD (gA2XZ D 0).2 0 =
      ow (a2AccIn D wa.toNat wb.toNat xpos inv) :=
  gA2XG_run ρ gA2OutZ_out hD h0 h1 h2 hP

end Mathri.Atan2
