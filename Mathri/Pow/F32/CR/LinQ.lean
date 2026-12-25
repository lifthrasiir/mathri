/-
`Q` and `Y` of the accurate path of the correctly rounded `powf` as straight-line word programs
(`Mathri.IR.Lin`), over 32-bit limbs: from the 9 limbs of `T` and the word `w` of `y`,

    M = 2^52 + (w mod 2^52) (2 limbs),  E = ⌊w/2^52⌋ mod 2^11,  2^(E - 851) (10 limbs, `gPow2`)
    Q = ⌊T·(M·2^(E - 851))/2^352⌋ mod 2^160        limbs 11 … 15 of the product (`gQ`)
    Y = 2^139 + Q or 2^139 - Q (5 limbs)          by the signs of `S1 - S2` and `y` (`gY`)
-/
module

public import Mathri.Pow.F32.CR.Acc
public import Mathri.Atan.F64.CR.LinTheta

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `Q` -/

/-- `Q` in 5 limbs, from the 9 limbs of `T` and the word `yb` of `y`. -/
def gQ (c : ℕ × ℕ × ℕ) (T : List ℕ) (yb : ℕ) : Gen (List ℕ) := do
  let cm ⇐ Gen.noted "M = 53-bit significand of y: |y| = M * 2^(E - 1075), E its exponent field."
    (Gen.emit (.const (ow (2 ^ 52 - 1))))
  let fr ⇐ Gen.emit (.and yb cm)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let M ⇐ Gen.emit (.add fr c52)
  let lo ⇐ Gen.emit (.and M c.1)
  let hi ⇐ Gen.emit (.shr M 32)
  let e1 ⇐ Gen.emit (.shr yb 52)
  let c11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let E ⇐ Gen.emit (.and e1 c11)
  let c851 ⇐ Gen.emit (.const (ow 851))
  let s ⇐ Gen.noted "Q = floor(T * M * 2^(E - 851) / 2^352) mod 2^160; 2^(E - 851) in 10 limbs."
    (gSubW c E c851)
  let pw ⇐ gPow2 c s 10
  let B ⇐ mulLimbs c.1 [lo, hi] pw
  let P ⇐ Gen.noted "Full product with T; Q is limbs 11 to 15." (mulLimbs c.1 T B)
  return (P.drop 11).take 5

/-- The exponent field of `y`'s word. -/
private theorem pf_E (w : ℕ) : w / 2 ^ 52 % 2 ^ 11 = w % 2 ^ 63 / 2 ^ 52 := by omega

theorem gQ_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {T : List ℕ} {yb Tv w : ℕ} (hw : w < 2 ^ 64)
    (hE1 : 851 ≤ w % 2 ^ 63 / 2 ^ 52) (hE2 : w % 2 ^ 63 / 2 ^ 52 < 1171) :
    Spec ρ₀ (gQ c T yb) (fun vs => Cst vs c ∧ LV vs T 9 Tv ∧ Has vs yb (ow w))
      (fun o vs => LV vs o 5 (pfQ Tv w % 2 ^ 160)) := by
  unfold gQ
  refine Spec.start fun vs0 ⟨hc, hT, hy⟩ => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun cm vs1 e1 hcm => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hy.mono (by ext_tac)) (hcm.mono hv), ow_and hw (by norm_num)])
    fun fr vs2 e2 hfr => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs3 e3 hc52 => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 52 + 2 ^ 52))
    (fun vs hv => by rw [sem_add (hfr.mono (by ext_tac)) (hc52.mono hv), ow_add])
    fun M vs4 e4 hM => ?_
  have hMlt : w % 2 ^ 52 + 2 ^ 52 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow ((w % 2 ^ 52 + 2 ^ 52) % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hM.mono hv) (hc.1.mono (by ext_tac)), ow_and32 hMlt])
    fun lo vs5 e5 hlo => ?_
  refine Spec.emit_step (w := ow ((w % 2 ^ 52 + 2 ^ 52) / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hM.mono (by ext_tac)), ow_shr hMlt])
    fun hi vs6 e6 hhi => ?_
  refine Spec.emit_step (w := ow (w / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hy.mono (by ext_tac)), ow_shr hw])
    fun e1 vs7 e7 he1 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c11 vs8 e8 hc11 => ?_
  refine Spec.emit_step (w := ow (w % 2 ^ 63 / 2 ^ 52))
    (fun vs hv => by
      rw [sem_and (he1.mono (by ext_tac)) (hc11.mono hv), ow_and (by omega) (by norm_num), pf_E w])
    fun E vs9 e9 hEw => ?_
  refine Spec.emit_step (w := ow 851) (fun _ _ => rfl) fun c851 vs10 e10 hc851 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := w % 2 ^ 63 / 2 ^ 52) (B := 851) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hEw.mono (by ext_tac), hc851.mono hv⟩) fun s vs11 e11 hs => ?_
  set S := w % 2 ^ 63 / 2 ^ 52 - 851 with hS
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := S) (by omega) 10 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun pw vs12 e12 hpw => ?_
  have hS320 : 2 ^ S % 2 ^ (32 * 10) = 2 ^ S :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hS320] at hpw
  -- `M` in two limbs
  have hM2 : LV vs12 [lo, hi] 2 (w % 2 ^ 52 + 2 ^ 52) := by
    have h0 := LV.single (hlo.mono (by ext_tac : Ext vs5 vs12)) (Nat.mod_lt _ (by norm_num))
    have h1 := LV.single (hhi.mono (by ext_tac : Ext vs6 vs12))
      (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
    exact (h0.append h1).eq (by have := Nat.mod_add_div (w % 2 ^ 52 + 2 ^ 52) (2 ^ 32); omega)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (na := 2) (nb := 10) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hM2.mono hv, hpw.mono hv⟩) fun B vs13 e13 hB => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (na := 9) (nb := 12) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT.mono (by ext_tac), hB.mono hv⟩) fun P vs14 e14 hP => ?_
  refine Spec.ret fun vs hv => ?_
  have hP' := hP.mono hv
  refine ⟨Limbs.take (Limbs.drop hP'.1 11) 5, by simp [hP'.2.1], ?_⟩
  rw [lval_take (Limbs.drop hP'.1 11), lval_drop hP'.1, hP'.2.2]
  unfold pfQ
  rw [show 2 ^ 52 + w % 2 ^ 52 = w % 2 ^ 52 + 2 ^ 52 by ring]

/-! ## `Y` -/

/-- `Y = 2^139 ± Q` in 5 limbs: `+` when the sign word `sl` of `S1 < S2` agrees with the sign of
`y` (the top bit of `yb`). -/
def gY (c : ℕ × ℕ × ℕ) (sl yb : ℕ) (Q : List ℕ) : Gen (List ℕ) := do
  let sy ⇐ Gen.noted "Y = 2^139 + Q if t = y*log2|x| is positive, else 2^139 - Q."
    (Gen.emit (.shr yb 63))
  let ng ⇐ Gen.emit (.xor sl sy)
  let C ⇐ constLimbs (2 ^ 139) 5
  let A ⇐ Gen.noted "Both values, then select by the sign (without a branch)." (gAdd c C Q)
  let B ⇐ gSubSat c C Q
  selLimbs ng B (A.take 5)

/-- The sign selection: the words of two bits differ exactly when their `xor` is nonzero. -/
private theorem pf_xor (b : Bool) {w : ℕ} (hw : w < 2 ^ 64) :
    (if 0 < ((if b then (1 : BitVec 64) else 0) ^^^ ow (w / 2 ^ 63)).toNat then (1 : ℕ) else 0) =
      if decide b = decide (2 ^ 63 ≤ w) then 0 else 1 := by
  rcases (show w / 2 ^ 63 = 0 ∨ w / 2 ^ 63 = 1 by omega) with h | h
  · have hw' : ¬ 2 ^ 63 ≤ w := by omega
    rw [h]; cases b <;> simp only [hw', decide_false, decide_true] <;> decide
  · have hw' : 2 ^ 63 ≤ w := by omega
    rw [h]; cases b <;> simp only [hw', decide_true] <;> decide

theorem gY_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {sl yb : ℕ} {Q : List ℕ} {b : Bool} {w Qv : ℕ}
    (hw : w < 2 ^ 64) (hQ : Qv < 2 ^ 159) :
    Spec ρ₀ (gY c sl yb Q)
      (fun vs => Cst vs c ∧ Has vs sl (if b then 1 else 0) ∧ Has vs yb (ow w) ∧ LV vs Q 5 Qv)
      (fun o vs => LV vs o 5 (if decide b = decide (2 ^ 63 ≤ w) then 2 ^ 139 + Qv else 2 ^ 139 - Qv)) := by
  unfold gY
  refine Spec.start fun vs0 ⟨hc, hsl, hy, hQv⟩ => ?_
  refine Spec.emit_step (w := ow (w / 2 ^ 63))
    (fun vs hv => by rw [sem_shr (hy.mono hv), ow_shr hw]) fun sy vs1 e1 hsy => ?_
  refine Spec.emit_step (w := (if b then 1 else 0) ^^^ ow (w / 2 ^ 63))
    (fun vs hv => sem_xor (hsl.mono (by ext_tac)) (hsy.mono hv)) fun ng vs2 e2 hng => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 139) (n := 5) (by norm_num))
    (fun _ _ => trivial) fun C vs3 e3 hC => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 5))
    (fun vs hv => ⟨hc.mono (by ext_tac), hC.mono hv, hQv.mono (by ext_tac)⟩) fun A vs4 e4 hA => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (n := 5))
    (fun vs hv => ⟨hc.mono (by ext_tac), hC.mono (by ext_tac), hQv.mono (by ext_tac)⟩)
    fun B vs5 e5 hB => ?_
  have hA5 := (hA.mono (by ext_tac : Ext vs4 vs5)).take 5 (by omega) (by norm_num; omega)
  refine Spec.last (gSel_spec ρ₀ (s := ng) (n := 5))
    (fun vs hv => ⟨hng.mono (by ext_tac), hB.mono hv, hA5.mono hv⟩) fun o vs hv h => h.eq ?_
  have e := pf_xor b hw
  by_cases hb : decide b = decide (2 ^ 63 ≤ w)
  · rw [ite_eq_left hb] at e ⊢
    rw [ite_eq_right (by intro h0; rw [ite_eq_left h0] at e; exact absurd e (by norm_num))]
  · rw [ite_eq_right hb] at e ⊢
    rw [ite_eq_left (by by_contra h0; rw [ite_eq_right h0] at e; exact absurd e (by norm_num))]

end Mathri.Pow
