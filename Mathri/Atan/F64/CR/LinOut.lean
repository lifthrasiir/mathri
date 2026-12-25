/-
The output of the binary64 `atan`/`asin`/`acos` accurate path as a word program (`gArcOut`): from
the 6 limbs of `V ∈ [2^134, 2^192)` and the word of the sign, the word `arcOut V s`. The bit 191
of `V` picks the shift: `N = V·2^33` (then the exponent goes up by one) or `V·2^34`, shifted in
one pass by the word `31` or `30` (`shrWin`); `Mathri.F64.gFixOut` rounds `N ∈ [2^162, 2^225)`.
-/
module

public import Mathri.Atan.F64.CR.LinBase

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The output word, from the 6 limbs of `V` and the word `sg` of the sign. -/
def gArcOut (c : ℕ × ℕ × ℕ) (V : List ℕ) (sg : ℕ) : Gen ℕ := do
  let big ⇐ Gen.noted
      "Round V/F to binary64, sign sg. Bit 191 of V picks the shift and exponent +1." <|
      Gen.emit (.shr (V.getD 5 0) 31)
  let c31 ⇐ Gen.emit (.const (ow 31))
  let c30 ⇐ Gen.emit (.const (ow 30))
  let r ⇐ Gen.emit (.sel big c31 c30)
  let N ⇐ shrWin c.1 r ([c.2.2, c.2.2] ++ V ++ [c.2.2])
  let bits ⇐ Mathri.F64.gFixOut N sg
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let inc ⇐ Gen.emit (.sel big c52 c.2.2)
  Gen.emit (.add bits inc)

theorem arcOut_lt {V : ℕ} (hlo : 2 ^ 134 ≤ V) (hhi : V < 2 ^ 192) (s : Bool) : arcOut V s < 2 ^ 64 := by
  unfold arcOut
  split_ifs with h
  · have := Mathri.F64.c64Bits_le (N := V * 2 ^ 33) (s := s) (by norm_num [aF] at h ⊢; omega)
      (by norm_num at hhi ⊢; omega)
    omega
  · exact Mathri.F64.c64Bits_lt (by norm_num at hlo ⊢; omega) (by norm_num [aF] at h ⊢; omega) s

theorem out_big {V : ℕ} (hV : V < 2 ^ 192) :
    V / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 31 = if 2 * aF ≤ V then 1 else 0 := by
  rw [Nat.mod_eq_of_lt (a := V / 2 ^ (32 * 5)) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  norm_num [aF]
  split_ifs with h
  · exact le_antisymm (by rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega)
      (Nat.div_pos h (by norm_num))
  · exact Nat.div_eq_of_lt (by omega)

/-- **The output as a word program.** -/
theorem gArcOut_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {V : List ℕ} {sg Vv : ℕ} (s : Bool)
    (hlo : 2 ^ 134 ≤ Vv) (hhi : Vv < 2 ^ 192) :
    Spec ρ₀ (gArcOut c V sg) (fun vs => Cst vs c ∧ LV vs V 6 Vv ∧ Has vs sg (if s then 1 else 0))
      (fun o vs => Has vs o (ow (arcOut Vv s))) := by
  unfold gArcOut
  refine Spec.start fun vs0 ⟨hc, hV, hsg⟩ => ?_
  set b := decide (2 * aF ≤ Vv) with hb
  refine Spec.emit_step (w := ow (if b then 1 else 0))
    (fun vs hv => by
      rw [sem_shr ((hV.limb (by norm_num)).mono hv), ow_shr (by omega), out_big hhi, hb]
      by_cases h : 2 * aF ≤ Vv <;> simp [h]) fun big vs1 e1 hbig => ?_
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs2 e2 hc31 => ?_
  refine Spec.emit_step (w := ow 30) (fun _ _ => rfl) fun c30 vs3 e3 hc30 => ?_
  refine Spec.emit_step (w := ow (if b then 31 else 30))
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc31.mono (by ext_tac)) (hc30.mono hv), sel01]
      cases b <;> rfl) fun r vs4 e4 hr => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs4 by ext_tac)
  have hsrc : LV vs4 ([c.2.2, c.2.2] ++ V ++ [c.2.2]) (2 + 6 + 1) (Vv * 2 ^ 64) := by
    have h1 : LV vs4 [c.2.2, c.2.2] 2 0 := LV.zeros hz 2
    refine ((h1.append (hV.mono (by ext_tac))).pad hz 1).eq ?_
    ring
  have hK : (ow (if b then 31 else 30)).toNat = if b then 31 else 30 := by cases b <;> rfl
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := c.1) (k := r) hK (by split <;> omega) _)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hr.mono hv, Limbs.mono hsrc.1 hv⟩) fun N vs5 e5 hN => ?_
  obtain ⟨hN1, hN2, hN3⟩ := hN
  rw [hsrc.2.1, lval_mono hsrc.1 e5, hsrc.2.2] at hN3
  rw [hsrc.2.1] at hN2
  set Nv := if b then Vv * 2 ^ 33 else Vv * 2 ^ 34 with hNv
  have hNe : Vv * 2 ^ 64 / 2 ^ (if b then 31 else 30) % 2 ^ (32 * (2 + 6 + 1 - 1)) = Nv := by
    rw [hNv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Vv * 2 ^ 64 = Vv * 2 ^ 34 * 2 ^ 30 by ring, Nat.mul_div_cancel _ (by positivity),
        Nat.mod_eq_of_lt (by norm_num; omega)]
    · simp only [↓reduceIte]
      rw [show Vv * 2 ^ 64 = Vv * 2 ^ 33 * 2 ^ 31 by ring, Nat.mul_div_cancel _ (by positivity),
        Nat.mod_eq_of_lt (by norm_num; omega)]
  rw [hNe] at hN3
  have hNlo : 2 ^ 162 ≤ Nv := by rw [hNv]; split_ifs <;> norm_num at hlo ⊢ <;> omega
  have hNhi : Nv < 2 ^ 225 := by
    rw [hNv, hb]
    by_cases h : 2 * aF ≤ Vv
    · simp only [h, decide_true, ↓reduceIte]; norm_num at hhi ⊢; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; norm_num [aF] at h ⊢; omega
  refine Spec.gen_step (Mathri.F64.gFixOut_spec ρ₀ (by simpa using hN2) hNlo hNhi (sb := s))
    (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN3], hsg.mono (by ext_tac)⟩)
    fun bits vs6 e6 hbits => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun c52 vs7 e7 hc52 => ?_
  refine Spec.emit_step (w := if b then ow (2 ^ 52) else 0)
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc52.mono hv) (hc.2.2.mono (by ext_tac)), sel01])
    fun inc vs8 e8 hinc => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (hbits.mono (by ext_tac)) (hinc.mono hv), trivial⟩) fun o vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  unfold arcOut
  rw [hNv, hb]
  by_cases h : 2 * aF ≤ Vv
  · simp only [h, decide_true, ↓reduceIte]; exact ow_add _ _
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact BitVec.add_zero _

end Mathri.Atan
