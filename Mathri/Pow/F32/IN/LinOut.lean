/-
The output of the accurate path of `powf_in` as a straight-line word program: from the 6 limbs of
`R` (`N = 2^128 + R`) and the word of `ie'`, the word `pfOutIn N ie'` (`Mathri.Pow.pfOutIn`). The
truncations `T₁`, `T₀` are `⌊(N ± 2^24)/2^96⌋` (limbs 3 and 4, `Mathri.Pow.gHi`) shifted right by
`9 + a`; the word adds `max(0, ie + 126)·2^23` and `2^31` when `T₀ < T₁`.
-/
module

public import Mathri.Pow.F32.CR.LinOut
public import Mathri.Pow.F32.IN.AccOut

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The output word** of `powf_in`, from the 6 limbs of `R` and the word `ie` of `ie'`. -/
def gOut32In (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let x1 ⇐ Gen.noted "Output: N = 2^128 + R is the significand, ie the exponent (biased, 2048)."
    (Gen.noted "Truncate N + 2^24 and N - 2^24 (kept as their bits above 2^96)."
    (gHi c R (2 ^ 128 + 2 ^ 24)))
  let x0 ⇐ gHi c R (2 ^ 128 - 2 ^ 24)
  let c1922 ⇐ Gen.noted "a = how far the result is below the normal range, 1922 - ie in [0, 26]."
    (Gen.emit (.const (ow 1922)))
  let t ⇐ gSubW c c1922 ie
  let c26 ⇐ Gen.emit (.const (ow 26))
  let lt ⇐ Gen.emit (.ltu t c26)
  let a ⇐ Gen.emit (.sel lt t c26)
  let c9 ⇐ Gen.noted "T1, T0 = both truncated at bit 105 + a, the unit of the result's last place."
    (Gen.emit (.const (ow 9)))
  let sB ⇐ Gen.emit (.add a c9)
  let T1 ⇐ Gen.emit (.shrv x1 sB)
  let T0 ⇐ Gen.emit (.shrv x0 sB)
  let d ⇐ Gen.noted "T0 < T1: N is within 2^24 of a float, so |x|^y is exact: set bit 31."
    (Gen.emit (.ltu T0 T1))
  let f ⇐ Gen.emit (.shl d 31)
  let E ⇐ Gen.noted "Add the exponent field (ie - 1922, or 0 if subnormal) above the significand."
    (gSubW c ie c1922)
  let Es ⇐ Gen.emit (.shl E 23)
  let w ⇐ Gen.emit (.add T1 Es)
  Gen.emit (.add w f)

/-- The truncation through `⌊X/2^96⌋`. -/
private theorem div96 (X a : ℕ) : X / 2 ^ 96 / 2 ^ (a + 9) = X / 2 ^ (105 + a) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega

theorem gOut32In_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {R : List ℕ} {ie Rv IE : ℕ} (hR : Rv < 2 ^ 130)
    (hIE : IE < 2 ^ 12) :
    Spec ρ₀ (gOut32In c R ie) (fun vs => Cst vs c ∧ LV vs R 6 Rv ∧ Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (pfOutIn (2 ^ 128 + Rv) IE))) := by
  unfold gOut32In
  refine Spec.start fun vs0 ⟨hc, hRv, hie⟩ => ?_
  refine Spec.gen_step (gHi_spec ρ₀ (c := c) (C := 2 ^ 128 + 2 ^ 24) hR (by norm_num))
    (fun vs hv => ⟨hc.mono hv, hRv.mono hv⟩) fun x1 vs1 e1 hx1 => ?_
  refine Spec.gen_step (gHi_spec ρ₀ (c := c) (C := 2 ^ 128 - 2 ^ 24) hR (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hRv.mono (by ext_tac)⟩) fun x0 vs2 e2 hx0 => ?_
  refine Spec.emit_step (w := ow 1922) (fun _ _ => rfl) fun c1922 vs3 e3 hc1922 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 1922) (B := IE) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc1922.mono hv, hie.mono (by ext_tac)⟩) fun t vs4 e4 ht => ?_
  refine Spec.emit_step (w := ow 26) (fun _ _ => rfl) fun c26 vs5 e5 hc26 => ?_
  refine Spec.emit_step (w := ow (if 1922 - IE < 26 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (ht.mono (by ext_tac)) (hc26.mono hv), Mathri.IR.Lin.ow_ltu (by omega) (by norm_num)])
    fun lt vs6 e6 hlt => ?_
  set a := pfA IE with ha
  have hae : a = if 1922 - IE < 26 then 1922 - IE else 26 := by
    rw [ha]; unfold pfA; split_ifs <;> omega
  refine Spec.emit_step (w := ow a)
    (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (ht.mono (by ext_tac)) (hc26.mono (by ext_tac)),
        Mathri.IR.Lin.ow_sel (by split_ifs <;> norm_num), hae]
      split_ifs <;> simp_all)
    fun aw vs7 e7 haw => ?_
  have ha26 : a ≤ 26 := by rw [hae]; split_ifs <;> omega
  refine Spec.emit_step (w := ow 9) (fun _ _ => rfl) fun c9 vs8 e8 hc9 => ?_
  refine Spec.emit_step (w := ow (a + 9))
    (fun vs hv => by rw [sem_add (haw.mono (by ext_tac)) (hc9.mono hv), ow_add]) fun sB vs9 e9 hsB => ?_
  set X1 := (Rv + (2 ^ 128 + 2 ^ 24)) / 2 ^ 96
  set X0 := (Rv + (2 ^ 128 - 2 ^ 24)) / 2 ^ 96
  have hX1 : X1 < 2 ^ 35 := by omega
  have hX0 : X0 < 2 ^ 35 := by omega
  refine Spec.emit_step (w := ow (X1 / 2 ^ (a + 9)))
    (fun vs hv => by
      rw [sem_shrv (hx1.mono (by ext_tac)) (hsB.mono hv), ow_toNat (by omega), Nat.mod_eq_of_lt (by omega),
        ow_shr (by omega)])
    fun T1 vs10 e10 hT1 => ?_
  refine Spec.emit_step (w := ow (X0 / 2 ^ (a + 9)))
    (fun vs hv => by
      rw [sem_shrv (hx0.mono (by ext_tac)) (hsB.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr (by omega)])
    fun T0 vs11 e11 hT0 => ?_
  set Q1 := X1 / 2 ^ (a + 9)
  set Q0 := X0 / 2 ^ (a + 9)
  have hQ1 : Q1 < 2 ^ 35 := lt_of_le_of_lt (Nat.div_le_self _ _) hX1
  have hQ0 : Q0 < 2 ^ 35 := lt_of_le_of_lt (Nat.div_le_self _ _) hX0
  refine Spec.emit_step (w := ow (if Q0 < Q1 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hT0.mono hv) (hT1.mono (by ext_tac)), Mathri.IR.Lin.ow_ltu (by omega) (by omega)])
    fun d vs12 e12 hd => ?_
  refine Spec.emit_step (w := ow ((if Q0 < Q1 then 1 else 0) * 2 ^ 31))
    (fun vs hv => by rw [sem_shl (hd.mono hv), ow_shl]) fun f vs13 e13 hf => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := IE) (B := 1922) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hie.mono (by ext_tac), hc1922.mono (by ext_tac)⟩)
    fun E vs14 e14 hE => ?_
  refine Spec.emit_step (w := ow ((IE - 1922) * 2 ^ 23))
    (fun vs hv => by rw [sem_shl (hE.mono hv), ow_shl]) fun Es vs15 e15 hEs => ?_
  refine Spec.emit_step (w := ow (Q1 + (IE - 1922) * 2 ^ 23))
    (fun vs hv => by rw [sem_add (hT1.mono (by ext_tac)) (hEs.mono hv), ow_add]) fun w vs16 e16 hw => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hw.mono hv) (hf.mono (by ext_tac)), ow_add], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  -- the word `pfOutIn`
  have hEe : pfE IE = IE - 1922 := by unfold pfE; split_ifs <;> omega
  have e1 : Q1 = (2 ^ 128 + Rv + 2 ^ 24) / 2 ^ (105 + a) := by
    rw [← div96, show (2 : ℕ) ^ 128 + Rv + 2 ^ 24 = Rv + (2 ^ 128 + 2 ^ 24) by ring]
  have e0 : Q0 = (2 ^ 128 + Rv - 2 ^ 24) / 2 ^ (105 + a) := by
    rw [← div96, show (2 : ℕ) ^ 128 + Rv - 2 ^ 24 = Rv + (2 ^ 128 - 2 ^ 24) by omega]
  have hle : Q0 ≤ Q1 :=
    Nat.div_le_div_right (Nat.div_le_div_right (Nat.add_le_add_left (by norm_num) Rv))
  unfold pfOutIn
  rw [← ha, ← e1, ← e0, hEe]
  congr 1
  by_cases h : Q1 = Q0
  · rw [ite_eq_left h, ite_eq_right (by omega)]; ring
  · rw [ite_eq_right h, ite_eq_left (by omega)]; ring

end Mathri.Pow
