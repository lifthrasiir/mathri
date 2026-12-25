/-
The output of the accurate path of the correctly rounded `powf` as a straight-line word program:
from the 6 limbs of `R` (`N = 2^128 + R`) and the word of `ie'`, the word `pfOut N ie'`
(`Mathri.Pow.pfOut`). `⌊(N ± 2^24)/2^96⌋` are limbs 3 and 4 of `R + (2^128 ± 2^24)`; the rest is on
single words, with the shifts `8 + a` and `9 + a` by variable amounts.
-/
module

public import Mathri.Pow.F32.CR.LinQ

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `⌊(R + C)/2^96⌋` as one word, from the 6 limbs of `R`. -/
def gHi (c : ℕ × ℕ × ℕ) (R : List ℕ) (C : ℕ) : Gen ℕ := do
  let K ⇐ Gen.noted "floor((R + C) / 2^96) for a constant C, as one word." (constLimbs C 6)
  let A ⇐ gAdd c R K
  let h ⇐ Gen.emit (.shl (A.getD 4 0) 32)
  Gen.emit (.add (A.getD 3 0) h)

theorem gHi_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {R : List ℕ} {Rv C : ℕ} (hR : Rv < 2 ^ 130)
    (hC : C < 2 ^ 130) :
    Spec ρ₀ (gHi c R C) (fun vs => Cst vs c ∧ LV vs R 6 Rv)
      (fun o vs => Has vs o (ow ((Rv + C) / 2 ^ 96))) := by
  unfold gHi
  refine Spec.start fun vs0 ⟨hc, hRv⟩ => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := C) (n := 6) (by omega)) (fun _ _ => trivial)
    fun K vs1 e1 hK => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 6))
    (fun vs hv => ⟨hc.mono (by ext_tac), hRv.mono (by ext_tac), hK.mono hv⟩) fun A vs2 e2 hA => ?_
  have h4 := hA.limb (k := 4) (by norm_num)
  have h3 := hA.limb (k := 3) (by norm_num)
  refine Spec.emit_step (w := ow ((Rv + C) / 2 ^ (32 * 4) % 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (h4.mono hv), ow_shl]) fun h vs3 e3 hh => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (h3.mono (by ext_tac)) (hh.mono hv), ow_add], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  congr 1
  omega

/-- **The output word**, from the 6 limbs of `R` and the word `ie` of `ie'`. -/
def gOut32 (c : ℕ × ℕ × ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let x1 ⇐ Gen.noted "Output: N = 2^128 + R is the significand, ie the exponent (biased, 2048)."
    (Gen.noted "Round N both as N + 2^24 and N - 2^24 (kept as their bits above 2^96)."
    (gHi c R (2 ^ 128 + 2 ^ 24)))
  let x0 ⇐ gHi c R (2 ^ 128 - 2 ^ 24)
  let c1922 ⇐ Gen.noted "a = how far the result is below the normal range, 1922 - ie in [0, 26]."
    (Gen.emit (.const (ow 1922)))
  let t ⇐ gSubW c c1922 ie
  let c26 ⇐ Gen.emit (.const (ow 26))
  let lt ⇐ Gen.emit (.ltu t c26)
  let a ⇐ Gen.emit (.sel lt t c26)
  let c8 ⇐ Gen.noted "Round N at bit 105 + a, adding half a unit and shifting."
    (Gen.emit (.const (ow 8)))
  let sA ⇐ Gen.emit (.add a c8)
  let c9 ⇐ Gen.emit (.const (ow 9))
  let sB ⇐ Gen.emit (.add a c9)
  let h ⇐ Gen.emit (.shlv c.2.1 sA)
  let y1 ⇐ Gen.emit (.add x1 h)
  let P1 ⇐ Gen.emit (.shrv y1 sB)
  let y0 ⇐ Gen.emit (.add x0 h)
  let P0 ⇐ Gen.emit (.shrv y0 sB)
  let d ⇐ Gen.noted "If the two differ, N is taken as an exact midpoint: round to even."
    (Gen.emit (.xor P1 P0))
  let b ⇐ Gen.emit (.and P1 c.2.1)
  let Pe ⇐ Gen.emit (.sub P1 b)
  let P ⇐ Gen.emit (.sel d Pe P1)
  let E ⇐ Gen.noted "Add the exponent field (ie - 1922, or 0 if subnormal) above the significand."
    (gSubW c ie c1922)
  let Es ⇐ Gen.emit (.shl E 23)
  let wd ⇐ Gen.emit (.add P Es)
  let cinf ⇐ Gen.noted "Clamp to the word of infinity on overflow."
    (Gen.emit (.const (ow 0x7f800000)))
  let lt2 ⇐ Gen.emit (.ltu wd cinf)
  Gen.emit (.sel lt2 wd cinf)

/-- Two words are equal exactly when their `xor` is zero. -/
private theorem xor_pos_iff {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    0 < (ow a ^^^ ow b).toNat ↔ a ≠ b := by
  constructor
  · intro h hab; subst hab; simp at h
  · intro hab
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply hab
    have : ow a ^^^ ow b = 0 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
    have := BitVec.xor_eq_zero_iff.1 this
    rw [← ow_toNat ha, ← ow_toNat hb, this]

theorem gOut32_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {R : List ℕ} {ie Rv IE : ℕ} (hR : Rv < 2 ^ 130)
    (hIE : IE < 2 ^ 12) :
    Spec ρ₀ (gOut32 c R ie) (fun vs => Cst vs c ∧ LV vs R 6 Rv ∧ Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (pfOut (2 ^ 128 + Rv) IE))) := by
  unfold gOut32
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
  refine Spec.emit_step (w := ow 8) (fun _ _ => rfl) fun c8 vs8 e8 hc8 => ?_
  refine Spec.emit_step (w := ow (a + 8))
    (fun vs hv => by rw [sem_add (haw.mono (by ext_tac)) (hc8.mono hv), ow_add]) fun sA vs9 e9 hsA => ?_
  refine Spec.emit_step (w := ow 9) (fun _ _ => rfl) fun c9 vs10 e10 hc9 => ?_
  refine Spec.emit_step (w := ow (a + 9))
    (fun vs hv => by rw [sem_add (haw.mono (by ext_tac)) (hc9.mono hv), ow_add]) fun sB vs11 e11 hsB => ?_
  refine Spec.emit_step (w := ow (2 ^ (a + 8)))
    (fun vs hv => by
      rw [sem_shlv (hc.2.1.mono (by ext_tac)) (hsA.mono (by ext_tac)), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64) = ow 1 from rfl, ow_shl, one_mul])
    fun h vs12 e12 hh => ?_
  set X1 := (Rv + (2 ^ 128 + 2 ^ 24)) / 2 ^ 96
  set X0 := (Rv + (2 ^ 128 - 2 ^ 24)) / 2 ^ 96
  have hX1 : X1 < 2 ^ 35 := by omega
  have hX0 : X0 < 2 ^ 35 := by omega
  have hpa : 2 ^ (a + 8) ≤ 2 ^ 34 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Spec.emit_step (w := ow (X1 + 2 ^ (a + 8)))
    (fun vs hv => by rw [sem_add (hx1.mono (by ext_tac)) (hh.mono hv), ow_add]) fun y1 vs13 e13 hy1 => ?_
  refine Spec.emit_step (w := ow ((X1 + 2 ^ (a + 8)) / 2 ^ (a + 9)))
    (fun vs hv => by
      rw [sem_shrv (hy1.mono hv) (hsB.mono (by ext_tac)), ow_toNat (by omega), Nat.mod_eq_of_lt (by omega),
        ow_shr (by omega)])
    fun P1 vs14 e14 hP1 => ?_
  refine Spec.emit_step (w := ow (X0 + 2 ^ (a + 8)))
    (fun vs hv => by rw [sem_add (hx0.mono (by ext_tac)) (hh.mono (by ext_tac)), ow_add])
    fun y0 vs15 e15 hy0 => ?_
  refine Spec.emit_step (w := ow ((X0 + 2 ^ (a + 8)) / 2 ^ (a + 9)))
    (fun vs hv => by
      rw [sem_shrv (hy0.mono hv) (hsB.mono (by ext_tac)), ow_toNat (by omega), Nat.mod_eq_of_lt (by omega),
        ow_shr (by omega)])
    fun P0 vs16 e16 hP0 => ?_
  set Q1 := (X1 + 2 ^ (a + 8)) / 2 ^ (a + 9)
  set Q0 := (X0 + 2 ^ (a + 8)) / 2 ^ (a + 9)
  have hQ1 : Q1 < 2 ^ 36 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hQ0 : Q0 < 2 ^ 36 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  refine Spec.emit_step (w := ow Q1 ^^^ ow Q0)
    (fun vs hv => sem_xor (hP1.mono (by ext_tac)) (hP0.mono hv)) fun d vs17 e17 hd => ?_
  refine Spec.emit_step (w := ow (Q1 % 2))
    (fun vs hv => by
      rw [sem_and (hP1.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)),
        show (1 : BitVec 64) = ow (2 ^ 1 - 1) from rfl, ow_and (by omega) (by norm_num), pow_one])
    fun b vs18 e18 hb => ?_
  refine Spec.emit_step (w := ow (Q1 - Q1 % 2))
    (fun vs hv => by rw [sem_sub (hP1.mono (by ext_tac)) (hb.mono hv), ow_sub (Nat.mod_le _ _) (by omega)])
    fun Pe vs19 e19 hPe => ?_
  -- the significand `pfP`
  have hPm : pfP (2 ^ 128 + Rv) (105 + a) = if Q1 = Q0 then Q1 else Q1 - Q1 % 2 := by
    unfold pfP pfR
    have e1 : 105 + a - 97 = a + 8 := by omega
    have e2 : 105 + a - 96 = a + 9 := by omega
    rw [e1, e2, show 2 ^ 128 + Rv + 2 ^ 24 = Rv + (2 ^ 128 + 2 ^ 24) by ring,
      show 2 ^ 128 + Rv - 2 ^ 24 = Rv + (2 ^ 128 - 2 ^ 24) by omega]
  set P := pfP (2 ^ 128 + Rv) (105 + a)
  have hP35 : P < 2 ^ 36 := by rw [hPm]; split_ifs <;> omega
  refine Spec.emit_step (w := ow P)
    (fun vs hv => by
      rw [sem_sel (hd.mono (by ext_tac)) (hPe.mono hv) (hP1.mono (by ext_tac)), hPm]
      by_cases h : Q1 = Q0
      · rw [ite_eq_right ((not_congr (xor_pos_iff (by omega) (by omega))).2 (not_not.2 h)), ite_eq_left h]
      · rw [ite_eq_left ((xor_pos_iff (by omega) (by omega)).2 h), ite_eq_right h])
    fun Pw vs20 e20 hPw => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := IE) (B := 1922) (by omega) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hie.mono (by ext_tac), hc1922.mono (by ext_tac)⟩)
    fun E vs21 e21 hE => ?_
  refine Spec.emit_step (w := ow ((IE - 1922) * 2 ^ 23))
    (fun vs hv => by rw [sem_shl (hE.mono hv), ow_shl]) fun Es vs22 e22 hEs => ?_
  have hEe : pfE IE = IE - 1922 := by unfold pfE; split_ifs <;> omega
  have hWd : P + pfE IE * 2 ^ 23 < 2 ^ 64 := by rw [hEe]; omega
  set Wd := P + pfE IE * 2 ^ 23 with hWdd
  refine Spec.emit_step (w := ow Wd)
    (fun vs hv => by rw [sem_add (hPw.mono (by ext_tac)) (hEs.mono hv), ow_add, hWdd, hEe])
    fun wd vs23 e23 hwd => ?_
  refine Spec.emit_step (w := ow 0x7f800000) (fun _ _ => rfl) fun cinf vs24 e24 hcinf => ?_
  refine Spec.emit_step (w := ow (if Wd < 0x7f800000 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hwd.mono (by ext_tac)) (hcinf.mono hv), Mathri.IR.Lin.ow_ltu hWd (by norm_num)])
    fun lt2 vs25 e25 hlt2 => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_sel (hlt2.mono hv) (hwd.mono (by ext_tac)) (hcinf.mono (by ext_tac)),
        Mathri.IR.Lin.ow_sel (by split_ifs <;> norm_num)], trivial⟩)
    fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  unfold pfOut
  rw [← ha, ← hWdd]
  by_cases h : Wd < 0x7f800000
  · rw [ite_eq_left h, ite_eq_left Nat.one_pos, min_eq_left h.le]
  · rw [ite_eq_right h, ite_eq_right (Nat.lt_irrefl 0), min_eq_right (not_lt.1 h)]

end Mathri.Pow
