/-
The output of the binary64 `atan2` accurate path as a word program (`gA2Out`): the word
`a2Out N e` from the 8 limbs of `N` and the word of `e ≤ 700`.

The shift `k = 255 - log₂ N` counts the top limb's comparisons with `2^31`, `2^30` and `2^29`;
`N' = N·2^k` takes a product by the word `2^k`; the failure test subtracts `2^28 + 1` from the 7
limbs of `(N' + 2^202 + 2^27) mod 2^203` and reads the borrow; the word adds the exponent field
`1023 - k - e` shifted by 52, the 53 leading bits of `N'` and its bit 202.
-/
module

public import Mathri.Atan2.F64.CR.LinTheta

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Arithmetic -/

private theorem b_top32 {N : ℕ} (hN : N < 2 ^ 256) (j : ℕ) :
    (N / 2 ^ (32 * 7) % 2 ^ 32 < 2 ^ j) ↔ N < 2 ^ (224 + j) := by
  rw [Nat.mod_eq_of_lt (a := N / 2 ^ (32 * 7)) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega),
    Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show j + 32 * 7 = 224 + j by omega]

theorem a2K_top {N : ℕ} (hN : N < 2 ^ 256) :
    a2K N = (if N / 2 ^ (32 * 7) % 2 ^ 32 < 2 ^ 31 then 1 else 0) +
      (if N / 2 ^ (32 * 7) % 2 ^ 32 < 2 ^ 30 then 1 else 0) +
      (if N / 2 ^ (32 * 7) % 2 ^ 32 < 2 ^ 29 then 1 else 0) := by
  unfold a2K
  simp only [b_top32 hN]

theorem a2K_le (N : ℕ) : a2K N ≤ 3 := by unfold a2K; split_ifs <;> omega

theorem a2K_shift {N : ℕ} (hN : N < 2 ^ 256) : N * 2 ^ a2K N < 2 ^ 256 := by
  unfold a2K
  split_ifs <;> norm_num <;> omega

private theorem b_low203 (V : ℕ) :
    V % 2 ^ (32 * 6) + 2 ^ (32 * 6) * (V / 2 ^ (32 * 6) % 2 ^ 32 % 2 ^ 11) = V % 2 ^ 203 := by
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 11 ∣ 2 ^ 32),
    show (2 : ℕ) ^ 203 = 2 ^ (32 * 6) * 2 ^ 11 by norm_num, Nat.mod_mul]

theorem b_lead {Np : ℕ} (h : Np < 2 ^ 256) :
    Np / 2 ^ (32 * 7) % 2 ^ 32 * 2 ^ 21 + Np / 2 ^ (32 * 6) % 2 ^ 32 / 2 ^ 11 = Np / 2 ^ 203 := by
  have h7 : Np / 2 ^ (32 * 7) = Np / 2 ^ (32 * 6) / 2 ^ 32 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have h3 : Np / 2 ^ 203 = Np / 2 ^ (32 * 6) / 2 ^ 11 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  have hA : Np / 2 ^ (32 * 6) < 2 ^ 64 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  rw [h7, h3]
  generalize Np / 2 ^ (32 * 6) = A at hA
  omega

private theorem b_bit (Np : ℕ) : Np / 2 ^ (32 * 6) % 2 ^ 32 / 2 ^ 10 % 2 = Np / 2 ^ 202 % 2 := by
  have h2 : Np / 2 ^ 202 = Np / 2 ^ (32 * 6) / 2 ^ 10 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
  rw [h2]
  generalize Np / 2 ^ (32 * 6) = A
  omega

/-- The borrow of `L - (2^28 + 1)` in 7 limbs. -/
private theorem b_borrow {L t : ℕ} (hL : L < 2 ^ 203) (ht : t + (2 ^ 28 + 1) = L + 2 ^ (32 * 7)) :
    t / 2 ^ (32 * 7) % 2 ^ 32 = if L ≤ 2 ^ 28 then 0 else 1 := by
  split_ifs <;> omega

private theorem a2Out_eq (Nv e : ℕ) :
    a2Out Nv e = if (Nv * 2 ^ a2K Nv + (2 ^ 202 + 2 ^ 27)) % 2 ^ 203 ≤ 2 ^ 28 then 0
      else (1023 - a2K Nv - e) * 2 ^ 52 + Nv * 2 ^ a2K Nv / 2 ^ 203 +
        Nv * 2 ^ a2K Nv / 2 ^ 202 % 2 := by
  simp only [a2Out, Nat.add_assoc]

/-! ## The program -/

/-- The word `a2Out N e` from the 8 limbs of `N` and the word `ew` of `e`. -/
def gA2Out (c : ℕ × ℕ × ℕ) (N : List ℕ) (ew : ℕ) : Gen ℕ := do
  let c31 ⇐ Gen.noted "The binary64 of N/2^(254 + e), or 0 if too near a midpoint. k: the" <|
            Gen.noted "shift (0 to 3) that brings the top bit of N to bit 255."
    (Gen.emit (.const (ow (2 ^ 31))))
  let c30 ⇐ Gen.emit (.const (ow (2 ^ 30)))
  let c29 ⇐ Gen.emit (.const (ow (2 ^ 29)))
  let b1 ⇐ Gen.emit (.ltu (N.getD 7 0) c31)
  let b2 ⇐ Gen.emit (.ltu (N.getD 7 0) c30)
  let b3 ⇐ Gen.emit (.ltu (N.getD 7 0) c29)
  let k1 ⇐ Gen.emit (.add b1 b2)
  let k ⇐ Gen.emit (.add k1 b3)
  let p ⇐ Gen.noted "Np = N * 2^k, in [2^255, 2^256)." (Gen.emit (.shlv c.2.1 k))
  let Np ⇐ mulLimbs c.1 [p] N
  let CK ⇐ Gen.noted "\nFailure test: the bits of Np below the 53 leading ones are within 2^27" <|
           Gen.noted "of one half when (Np + 2^202 + 2^27) mod 2^203 <= 2^28 (the" <|
           Gen.noted "subtraction of 2^28 + 1 borrows)."
    (constLimbs (2 ^ 202 + 2 ^ 27) 8)
  let v ⇐ gAdd c (Np.take 8) CK
  let m11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let v6 ⇐ Gen.emit (.and (v.getD 6 0) m11)
  let y ⇐ constLimbs (2 ^ 28 + 1) 7
  let t ⇐ subLimbs c.1 c.2.1 (v.take 6 ++ [v6]) y
  let n7 ⇐ Gen.noted "\nAssemble: K = the 53 leading bits of Np, b = bit 202 (rounding), and" <|
           Gen.noted "the exponent field 1023 - k - e (the leading bit of K adds one)."
    (Gen.emit (.shl (Np.getD 7 0) 21))
  let n6 ⇐ Gen.emit (.shr (Np.getD 6 0) 11)
  let K ⇐ Gen.emit (.add n7 n6)
  let n6b ⇐ Gen.emit (.shr (Np.getD 6 0) 10)
  let b ⇐ Gen.emit (.and n6b c.2.1)
  let c1023 ⇐ Gen.emit (.const (ow 1023))
  let e1 ⇐ Gen.emit (.sub c1023 k)
  let e2 ⇐ Gen.emit (.sub e1 ew)
  let ex ⇐ Gen.emit (.shl e2 52)
  let w1 ⇐ Gen.emit (.add ex K)
  let w ⇐ Gen.emit (.add w1 b)
  Gen.emit (.sel (t.getD 7 0) w c.2.2)

/-- **The output as a word program.** -/
theorem gA2Out_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {N : List ℕ} {ew Nv e : ℕ} (he : e ≤ 700) :
    Spec ρ₀ (gA2Out c N ew) (fun vs => Cst vs c ∧ LV vs N 8 Nv ∧ Has vs ew (ow e))
      (fun o vs => Has vs o (ow (a2Out Nv e))) := by
  unfold gA2Out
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
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 202 + 2 ^ 27) (n := 8) (by norm_num))
    (fun _ _ => trivial) fun CK vs11 e11 hCK => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hNp8.mono (by ext_tac), hCK.mono hv⟩) fun v vs12 e12 hv12 => ?_
  set V := Npv + (2 ^ 202 + 2 ^ 27) with hV
  have hv6 := hv12.limb (k := 6) (by norm_num)
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun m11 vs13 e13 hm11 => ?_
  refine Spec.emit_step (w := ow (V / 2 ^ (32 * 6) % 2 ^ 32 % 2 ^ 11))
    (fun vs hv => by
      rw [sem_and (hv6.mono (by ext_tac)) (hm11.mono hv),
        ow_and (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num)) (by norm_num)])
    fun v6 vs14 e14 hv6' => ?_
  have hx : LV vs14 (v.take 6 ++ [v6]) 7 (V % 2 ^ 203) := by
    have h1 := (hv12.mono (by ext_tac : Ext vs12 vs14))
    have h6 : LV vs14 (v.take 6) 6 (V % 2 ^ (32 * 6)) :=
      ⟨Limbs.take h1.1 6, by simp [h1.2.1], by rw [lval_take h1.1, h1.2.2]⟩
    have hs := LV.single hv6' (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
    exact (h6.append hs).eq (b_low203 V)
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 28 + 1) (n := 7) (by norm_num))
    (fun _ _ => trivial) fun y vs15 e15 hy => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) (v.take 6 ++ [v6]) y
      (by rw [hx.2.1, hy.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), (hx.mono (by ext_tac)).1,
      (hy.mono hv).1⟩) fun t vs16 e16 ⟨ht1, ht2, ht3⟩ => ?_
  rw [hx.2.1, lval_mono hy.1 e16, hy.2.2, lval_mono hx.1 (by ext_tac), hx.2.2] at ht3
  rw [hx.2.1] at ht2
  have htv : LV vs16 t 8 (lval vs16 t) := ⟨ht1, ht2, rfl⟩
  have hbor := b_borrow (Nat.mod_lt V (by norm_num)) ht3
  have ht7 := htv.limb (k := 7) (by norm_num)
  rw [hbor] at ht7
  have hN7 := (hNp8.mono (by ext_tac : Ext vs10 vs16)).limb (k := 7) (by norm_num)
  have hN6 := (hNp8.mono (by ext_tac : Ext vs10 vs16)).limb (k := 6) (by norm_num)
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
  refine Spec.emit_step (w := ow (Npv / 2 ^ (32 * 6) % 2 ^ 32 / 2 ^ 10))
    (fun vs hv => by
      rw [sem_shr (hN6.mono (by ext_tac)),
        ow_shr (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))])
    fun n6b vs20 e20 hn6b => ?_
  have hlt64 : Npv / 2 ^ (32 * 6) % 2 ^ 32 / 2 ^ 10 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  refine Spec.emit_step (w := ow (Npv / 2 ^ 202 % 2))
    (fun vs hv => by
      rw [sem_and (hn6b.mono hv) (hc.2.1.mono (by ext_tac)),
        show (1 : BitVec 64) = ow (2 ^ 1 - 1) from rfl, ow_and hlt64 (by norm_num), pow_one, b_bit])
    fun b vs21 e21 hb => ?_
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
  refine Spec.emit_step (w := ow ((1023 - a2K Nv - e) * 2 ^ 52 + Npv / 2 ^ 203))
    (fun vs hv => by rw [sem_add (hex.mono hv) (hKw.mono (by ext_tac)), ow_add])
    fun w1 vs26 e26 hw1 => ?_
  refine Spec.emit_step
    (w := ow ((1023 - a2K Nv - e) * 2 ^ 52 + Npv / 2 ^ 203 + Npv / 2 ^ 202 % 2))
    (fun vs hv => by rw [sem_add (hw1.mono hv) (hb.mono (by ext_tac)), ow_add])
    fun w vs27 e27 hw => ?_
  refine Spec.last (Spec.emit (ρ₀ := ρ₀) (w := ow (a2Out Nv e)) (F := fun _ => True)
      (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_sel (ht7.mono (by ext_tac)) (hw.mono hv) (hc.2.2.mono (by ext_tac))]
      rw [a2Out_eq, ← hNpv, ← hV]
      by_cases h : V % 2 ^ 203 ≤ 2 ^ 28
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
          ow_toNat (by norm_num), ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl 0))]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
          ow_toNat (by norm_num), ite_eq_left_of_eq_true _ _ (eq_true Nat.one_pos)], trivial⟩)
    fun _ _ _ h => h.1

end Mathri.Atan2
