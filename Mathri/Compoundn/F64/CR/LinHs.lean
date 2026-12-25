/-
The short Horner `cnHs` (`Mathri.Compoundn.cnHs`) as a straight-line word program (`gCnHs`) on
8 limbs of `U` and the word of the sign. It is defined for every `U` (the limbs of an arm that
is not taken are garbage), and computes `cnHs` for `U ≤ 2^236`.
-/
module

public import Mathri.IR.LinShrV
public import Mathri.Compoundn.F64.CR.Hs
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- One step of the short Horner: `c ± ⌊U·q/2^288⌋` in 8 limbs, `+` when `neg ≠ 0`. -/
def gCnHorStep (mask one neg : ℕ) (U q : List ℕ) (c : ℕ) : Gen (List ℕ) := do
  let P ⇐ Gen.noted "One Horner step: c + floor(U*q/2^288) when neg, else c - floor(U*q/2^288)."
      (mulLimbs mask U q)
  let C ⇐ constLimbs c 8
  let zr ⇐ Gen.emit (.const 0)
  let t8 := P.drop 9 ++ [zr]
  let A ⇐ addRow mask none C t8
  let B ⇐ subLimbs mask one C t8
  selLimbs neg (A.take 8) (B.take 8)

/-- **The short Horner** `cnHs` on the 8 limbs `U` and the sign word `neg`: `M` in 11 limbs. -/
def gCnHs (D : PAccData) (mask one neg : ℕ) (U : List ℕ) : Gen (List ℕ) := do
  let cs := cnCs D
  let q4 ⇐ Gen.noted "Short Horner for |log2(1 +- u)|*2^320 with u = U/2^288 <= 2^-52, from five"
      (Gen.noted "coefficients, top one first."
      (constLimbs (cs.getD 4 0) 8))
  let q3 ⇐ gCnHorStep mask one neg U q4 (cs.getD 3 0)
  let q2 ⇐ gCnHorStep mask one neg U q3 (cs.getD 2 0)
  let q1 ⇐ gCnHorStep mask one neg U q2 (cs.getD 1 0)
  let q0 ⇐ gCnHorStep mask one neg U q1 (cs.getD 0 0)
  let P ⇐ Gen.noted "\nM = floor(U*q/2^223)." (mulLimbs mask U q0)
  let c31 ⇐ Gen.emit (.const (ow 31))
  let M ⇐ shrWin mask c31 ((P.drop 6).take 10)
  let zr ⇐ Gen.emit (.const 0)
  return M ++ [zr, zr]

/-- The exact value of one step. -/
def cnStepV (nb : Bool) (U q c : ℕ) : ℕ :=
  if nb then c + U * q / 2 ^ 288 else c - U * q / 2 ^ 288

/-- What a coefficient of the short Horner satisfies. -/
def CnCoefB (c : ℕ) : Prop := 2 ^ 250 ≤ c ∧ c + 2 ^ 210 ≤ 2 ^ 256

/-- **A step**: 8 limbs whatever the input, `cnStepV` under the bounds. -/
theorem gCnHorStep_spec (ρ₀ : Env Γ₀) {mask one neg : ℕ} {nb : Bool} (U q : List ℕ) (c : ℕ)
    (hU : U.length = 8) (hq : q.length = 8) :
    Spec ρ₀ (gCnHorStep mask one neg U q c)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
        Limbs vs U ∧ Limbs vs q)
      (fun o vs => Limbs vs o ∧ o.length = 8 ∧ (CnCoefB c → lval vs U ≤ 2 ^ 236 →
        lval vs q < 2 ^ 256 →
        lval vs o = cnStepV nb (lval vs U) (lval vs q) c ∧
          cnStepV nb (lval vs U) (lval vs q) c < 2 ^ 256 ∧
          c - 2 ^ 204 ≤ cnStepV nb (lval vs U) (lval vs q) c)) := by
  unfold gCnHorStep
  refine Spec.start fun vs0 ⟨hm, hone, hneg, hUl, hql⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) U q (by rw [hU, hq]; norm_num))
    (fun vs hv => ⟨hm.mono hv, Limbs.mono hUl hv, Limbs.mono hql hv⟩)
    fun P vs1 e1 ⟨hP1, hP2, hP3⟩ => ?_
  rw [lval_mono hUl e1, lval_mono hql e1] at hP3
  rw [hU, hq] at hP2
  refine Spec.gen_step (constLimbs_spec ρ₀ c 8) (fun _ _ => trivial)
    fun C vs2 e2 ⟨hC1, hC2, hC3⟩ => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs3 e3 hzr => ?_
  have hzrl : Limbs vs3 [zr] := Limbs.of_has hzr (by decide)
  have ht8 : Limbs vs3 (P.drop 9 ++ [zr]) :=
    Limbs.append (Limbs.mono (Limbs.drop hP1 9) (by ext_tac)) hzrl
  have ht8n : (P.drop 9 ++ [zr]).length = 8 := by simp [hP2]
  have ht8v : lval vs3 (P.drop 9 ++ [zr]) = lval vs0 U * lval vs0 q / 2 ^ 288 := by
    rw [lval_append, lval_mono (Limbs.drop hP1 9) (show Ext vs1 vs3 by ext_tac), lval_drop hP1,
      hP3, show lval vs3 [zr] = 0 by rw [lval_single, hzr.2]; rfl, Nat.mul_zero, Nat.add_zero]
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) C
      (P.drop 9 ++ [zr]) (by rw [hC2, ht8n]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hC1 (by ext_tac), Limbs.mono ht8 hv⟩)
    fun A vs4 e4 ⟨hA1, hA2, hA3⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) C (P.drop 9 ++ [zr])
      (by rw [hC2, ht8n]))
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hC1 (by ext_tac),
      Limbs.mono ht8 (by ext_tac)⟩)
    fun B vs5 e5 ⟨hB1, hB2, hB3⟩ => ?_
  rw [hC2] at hA2 hB2 hB3
  refine Spec.last (selLimbs_spec ρ₀ (c := neg) (w := ow (if nb then 1 else 0)) (A.take 8)
      (B.take 8) (by simp [hA2, hB2]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), Limbs.mono (Limbs.take hA1 8) (by ext_tac),
      Limbs.mono (Limbs.take hB1 8) (by ext_tac)⟩)
    fun o vs hv ⟨ho1, ho2, ho3⟩ => ?_
  have hUv : lval vs U = lval vs0 U := lval_mono hUl (by ext_tac)
  have hqv : lval vs q = lval vs0 q := lval_mono hql (by ext_tac)
  refine ⟨ho1, by rw [ho2]; simp [hA2], fun hc hUb hqb => ?_⟩
  rw [hUv] at hUb
  rw [hqv] at hqb
  rw [hUv, hqv]
  set Uv := lval vs0 U with hUvd
  set qv := lval vs0 q with hqvd
  have ht : Uv * qv / 2 ^ 288 ≤ 2 ^ 204 := by
    refine Nat.div_le_of_le_mul ?_
    calc Uv * qv ≤ 2 ^ 236 * 2 ^ 256 := Nat.mul_le_mul hUb hqb.le
      _ = 2 ^ 288 * 2 ^ 204 := by rw [← pow_add, ← pow_add]
  obtain ⟨hc1, hc2⟩ := hc
  have h210 : (2 : ℕ) ^ 204 ≤ 2 ^ 210 ∧ 2 ^ 204 ≤ 2 ^ 250 ∧ 2 ^ 204 < 2 ^ 210 :=
    ⟨Nat.pow_le_pow_right (by norm_num) (by norm_num),
      Nat.pow_le_pow_right (by norm_num) (by norm_num),
      Nat.pow_lt_pow_right (by norm_num) (by norm_num)⟩
  have h256 : (2 : ℕ) ^ (32 * 8) = 2 ^ 256 := by norm_num
  set t := Uv * qv / 2 ^ 288 with htd
  have hct : t ≤ c := ht.trans (h210.2.1.trans hc1)
  have hsum : c + t < 2 ^ 256 := by
    have := Nat.add_lt_add_left (lt_of_le_of_lt ht h210.2.2) c
    omega
  have hcm : c % 2 ^ (32 * 8) = c := Nat.mod_eq_of_lt (by rw [h256]; omega)
  have hAv : lval vs5 (A.take 8) = c + t := by
    rw [lval_mono (Limbs.take hA1 8) e5, lval_take hA1, hA3,
      lval_mono hC1 (show Ext vs2 vs4 by ext_tac), hC3, hcm,
      lval_mono ht8 (show Ext vs3 vs4 by ext_tac), ht8v,
      show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
      Nat.mod_eq_of_lt (by rw [h256]; exact hsum)]
  have hBv : lval vs5 (B.take 8) = c - t := by
    rw [lval_take hB1]
    have h3 := hB3
    rw [lval_mono ht8 (show Ext vs3 vs5 by ext_tac), ht8v,
      lval_mono hC1 (show Ext vs2 vs5 by ext_tac), hC3, hcm] at h3
    rw [show lval vs5 B = (c - t) + 2 ^ (32 * 8) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by rw [h256]; omega)]
  have hres : lval vs o = cnStepV nb Uv qv c := by
    rw [ho3, lval_mono (Limbs.take hA1 8) (show Ext vs4 vs by ext_tac),
      lval_mono (Limbs.take hB1 8) (show Ext vs5 vs by ext_tac),
      ← lval_mono (Limbs.take hA1 8) e5, hAv, hBv]
    unfold cnStepV
    rw [← htd]
    cases nb <;> simp
  refine ⟨hres, ?_, ?_⟩
  · unfold cnStepV; rw [← htd]; split_ifs
    · exact hsum
    · omega
  · unfold cnStepV; rw [← htd]; split_ifs <;> omega

/-- The coefficients of the short Horner are in range. -/
theorem cnCs_bounds {D : PAccData} (hD : PAccOK D) :
    ∃ d0 d1 d2 d3 d4 : ℕ, cnCs D = [d0, d1, d2, d3, d4] ∧ CnCoefB d0 ∧ CnCoefB d1 ∧
      CnCoefB d2 ∧ CnCoefB d3 ∧ CnCoefB d4 := by
  obtain ⟨hCl, hC, -, -⟩ := paCoefOK_spec hD.coef
  obtain ⟨c0, c1, c2, c3, c4, r, hl⟩ : ∃ a b c d e r, D.C = a :: b :: c :: d :: e :: r := by
    rcases hm : D.C with - | ⟨a, - | ⟨b, - | ⟨c, - | ⟨d, - | ⟨e, r⟩⟩⟩⟩⟩
    all_goals first
      | exact ⟨a, b, c, d, e, r, rfl⟩
      | (rw [hm] at hCl; simp at hCl)
  have key : ∀ c : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      |(c : ℝ) - 2 ^ 288 / ((j : ℕ) * Real.log 2)| ≤ 1 → CnCoefB (c / 2 ^ 33) := by
    intro c j hj1 hj h
    have hl1 := Mathri.Real.log2_gt
    have hl2 : Real.log 2 < 7 / 10 := by
      have := Real.log_two_lt_d9; linarith only [this]
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hj5 : (j : ℝ) ≤ 5 := by exact_mod_cast hj
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjL : (0 : ℝ) < j * Real.log 2 := mul_pos hj0 (by linarith only [hl1])
    have a := abs_le.1 h
    have lo : (2 : ℝ) ^ 285 ≤ 2 ^ 288 / (j * Real.log 2) := by
      rw [le_div_iff₀ hjL]
      have h1 : (j : ℝ) * Real.log 2 ≤ 5 * (7 / 10) :=
        mul_le_mul hj5 hl2.le (by linarith only [hl1]) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ 285 by positivity)
      exact h2.trans (by norm_num)
    have hi : (2 : ℝ) ^ 288 / (j * Real.log 2) ≤ 2 ^ 288 * (3 / 2) := by
      rw [div_le_iff₀ hjL]
      have h1 : 1 * (69 / 100) ≤ (j : ℝ) * Real.log 2 :=
        mul_le_mul hj1' (by linarith only [hl1]) (by norm_num) hj0.le
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 ^ 288 * (3 / 2) by positivity)
      exact le_trans (by norm_num) h2
    have c1 : 2 ^ 283 ≤ c := by
      have e : (2 : ℝ) ^ 283 + 1 ≤ 2 ^ 285 := by norm_num
      have : (2 : ℝ) ^ 283 ≤ c := by linarith only [a.1, lo, e]
      exact_mod_cast this
    have c2 : c ≤ 2 ^ 289 - 2 ^ 250 := by
      have e : (2 : ℝ) ^ 288 * (3 / 2) + 1 ≤ 2 ^ 289 - 2 ^ 250 := by norm_num
      have : (c : ℝ) ≤ ((2 ^ 289 - 2 ^ 250 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num))]
        push_cast
        linarith only [a.2, hi, e]
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]; exact c1
    · have h1 : c / 2 ^ 33 ≤ (2 ^ 289 - 2 ^ 250) / 2 ^ 33 := Nat.div_le_div_right c2
      have e : (2 ^ 289 - 2 ^ 250) / 2 ^ 33 + 2 ^ 210 ≤ 2 ^ 256 := by norm_num
      omega
  have g : ∀ j < 5, |(D.C.getD j 0 : ℝ) - 2 ^ 288 / ((j + 1 : ℕ) * Real.log 2)| ≤ 1 :=
    fun j hj => hC j (by omega)
  have g0 := g 0 (by norm_num)
  have g1 := g 1 (by norm_num)
  have g2 := g 2 (by norm_num)
  have g3 := g 3 (by norm_num)
  have g4 := g 4 (by norm_num)
  rw [hl] at g0 g1 g2 g3 g4
  refine ⟨c0 / 2 ^ 33, c1 / 2 ^ 33, c2 / 2 ^ 33, c3 / 2 ^ 33, c4 / 2 ^ 33,
    by unfold cnCs; rw [hl]; rfl, key c0 1 (by norm_num) (by norm_num) g0,
    key c1 2 (by norm_num) (by norm_num) g1, key c2 3 (by norm_num) (by norm_num) g2,
    key c3 4 (by norm_num) (by norm_num) g3, key c4 5 (by norm_num) (by norm_num) g4⟩

/-- **The short Horner as a word program**: 11 limbs below `2^288` whatever the input, `cnHs` for
`U ≤ 2^236`. -/
theorem gCnHs_spec (ρ₀ : Env Γ₀) {D : PAccData} (hD : PAccOK D) {mask one neg : ℕ} {nb : Bool}
    (U : List ℕ) (hU : U.length = 8) :
    Spec ρ₀ (gCnHs D mask one neg U)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
        Limbs vs U)
      (fun o vs => Limbs vs o ∧ o.length = 11 ∧ lval vs o < 2 ^ 288 ∧
        (lval vs U ≤ 2 ^ 236 → lval vs o = cnHs D nb (lval vs U))) := by
  obtain ⟨d0, d1, d2, d3, d4, hcs, b0, b1, b2, b3, b4⟩ := cnCs_bounds hD
  unfold gCnHs
  simp only [hcs]
  refine Spec.start fun vs0 ⟨hm, hone, hneg, hUl⟩ => ?_
  set Uv := lval vs0 U with hUv
  have c4 : d4 < 2 ^ 256 := by have := b4.2; omega
  refine Spec.gen_step (constLimbs_spec ρ₀ d4 8) (fun _ _ => trivial)
    fun q4 vs1 e1 ⟨h41, h42, h43⟩ => ?_
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le c4 (by norm_num))] at h43
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q4 d3 hU h42)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h41 hv⟩)
    fun q3 vs2 e2 ⟨h31, h32, h33⟩ => ?_
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q3 d2 hU h32)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h31 hv⟩)
    fun q2 vs3 e3 ⟨h21, h22, h23⟩ => ?_
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q2 d1 hU h22)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h21 hv⟩)
    fun q1 vs4 e4 ⟨h11, h12, h13⟩ => ?_
  refine Spec.gen_step (gCnHorStep_spec ρ₀ (nb := nb) U q1 d0 hU h12)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hneg.mono (by ext_tac),
      Limbs.mono hUl (by ext_tac), Limbs.mono h11 hv⟩)
    fun q0 vs5 e5 ⟨h01, h02, h03⟩ => ?_
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) U q0 (by rw [hU, h02]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hUl (by ext_tac), Limbs.mono h01 hv⟩)
    fun P vs6 e6 ⟨hP1, hP2, hP3⟩ => ?_
  rw [hU, h02] at hP2
  refine Spec.emit_step (w := ow 31) (fun _ _ => rfl) fun c31 vs7 e7 hc => ?_
  have hW : Limbs vs7 ((P.drop 6).take 10) :=
    Limbs.mono (Limbs.take (Limbs.drop hP1 6) 10) (by ext_tac)
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := c31) (K := ow 31) (r := 31) rfl
      (by norm_num) ((P.drop 6).take 10))
    (fun vs hv => ⟨hm.mono (by ext_tac), hc.mono hv, Limbs.mono hW hv⟩)
    fun M vs8 e8 ⟨hM1, hM2, hM3⟩ => ?_
  have hWn : ((P.drop 6).take 10).length = 10 := by simp [hP2]
  rw [hWn] at hM2 hM3
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs9 e9 hzr => ?_
  refine Spec.ret fun vs hv => ?_
  have hz : Has vs zr 0 := hzr.mono hv
  have hzl : Limbs vs [zr, zr] :=
    Limbs.append (Limbs.of_has hz (by decide)) (Limbs.of_has hz (by decide))
  have hMl : Limbs vs M := Limbs.mono hM1 (by ext_tac)
  have hUv' : lval vs U = Uv := lval_mono hUl (by ext_tac)
  have hz2 : lval vs [zr, zr] = 0 := by simp only [lval, hz.2]; rfl
  have hMz : lval vs (M ++ [zr, zr]) = lval vs M := by
    rw [lval_append, hz2, Nat.mul_zero, Nat.add_zero]
  have hMb : lval vs M < 2 ^ 288 := by
    have := lval_lt hMl; rwa [hM2] at this
  refine ⟨hMl.append hzl, by simp [hM2], by rw [hMz]; exact hMb, fun hb => ?_⟩
  rw [hUv'] at hb
  rw [hUv', hMz]
  -- the values of the steps
  have v4 : lval vs1 q4 = d4 := h43
  have hU1 : lval vs1 U = Uv := lval_mono hUl e1
  have s3 := h33
  rw [lval_mono hUl (show Ext vs0 vs2 by ext_tac), lval_mono h41 e2, v4, ← hUv] at s3
  obtain ⟨v3, m3, -⟩ := s3 b3 hb c4
  have s2 := h23
  rw [lval_mono hUl (show Ext vs0 vs3 by ext_tac), lval_mono h31 e3, v3, ← hUv] at s2
  obtain ⟨v2, m2, -⟩ := s2 b2 hb m3
  have s1 := h13
  rw [lval_mono hUl (show Ext vs0 vs4 by ext_tac), lval_mono h21 e4, v2, ← hUv] at s1
  obtain ⟨v1, m1, -⟩ := s1 b1 hb m2
  have s0 := h03
  rw [lval_mono hUl (show Ext vs0 vs5 by ext_tac), lval_mono h11 e5, v1, ← hUv] at s0
  obtain ⟨v0, m0, -⟩ := s0 b0 hb m1
  rw [lval_mono hUl (show Ext vs0 vs6 by ext_tac), lval_mono h01 e6, v0, ← hUv] at hP3
  have hq0 : cnHs D nb Uv = Uv * cnStepV nb Uv (cnStepV nb Uv (cnStepV nb Uv
      (cnStepV nb Uv d4 d3) d2) d1) d0 / 2 ^ 223 := by
    unfold cnHs
    rw [hcs]
    simp only [cnHor, cnStepV]
  rw [hq0]
  set Q := cnStepV nb Uv (cnStepV nb Uv (cnStepV nb Uv (cnStepV nb Uv d4 d3) d2) d1) d0 with hQ
  have hPlt : Uv * Q < 2 ^ 492 := by
    calc Uv * Q ≤ 2 ^ 236 * Q := Nat.mul_le_mul_right _ hb
      _ < 2 ^ 236 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left m0 (by positivity)
      _ = 2 ^ 492 := by rw [← pow_add]
  have hMv : lval vs M = Uv * Q / 2 ^ 223 := by
    rw [lval_mono hM1 (show Ext vs8 vs by ext_tac), hM3,
      lval_mono (Limbs.take (Limbs.drop hP1 6) 10) (show Ext vs6 vs8 by ext_tac),
      lval_take (Limbs.drop hP1 6), lval_drop hP1, hP3,
      show 32 * 10 = 320 by norm_num, show 32 * 6 = 192 by norm_num,
      show 32 * (10 - 1) = 288 by norm_num]
    have h1 : Uv * Q / 2 ^ 192 < 2 ^ 320 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact hPlt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    rw [Nat.mod_eq_of_lt h1, Nat.div_div_eq_div_mul, ← pow_add]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact hPlt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  exact hMv

end Mathri.Compoundn
