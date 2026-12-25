/-
The accurate path of the correctly rounded binary64 `tan` as a straight-line word program,
proved to compute `Mathri.Tan.tanAccBits`.

The reduction (`gRed`) runs once; the kernels of `sin` and `cos` (`gKer`) at the table entries `j`
and `j + 64`; each magnitude is normalized to six limbs (`gNorm`); the quotient takes 136 steps of
restoring division (`gStep`), eight per call of the C function `c64_tan_div8`; `gFixOut` rounds it.
-/
module

import Mathri.IR.LinInline
public import Mathri.Cos.F64.CR.Acc
public import Mathri.Tan.F64.CR.Acc
import Mathri.IR.LinLong
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.PHR

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.Sin.F64.CR.AccTableData Mathri.Cos Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats Formats.BinaryInterchange
  Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

/-! ## One step of the division -/

/-- One step of restoring division on six-limb `R`, `D` and the five-limb quotient `Q`: the top
limb of `R - D + 2^192` is the bit (`D ≤ R`). -/
def gStep (mask one : ℕ) (R Q D : List ℕ) : Gen (List ℕ × List ℕ) := do
  let T ⇐ subLimbs mask one R D
  let R1 ⇐ selLimbs (T.getD 6 0) (T.take 6) R
  let R2 ⇐ addRow mask none R1 R1
  let Q2 ⇐ addRow mask (some (T.getD 6 0)) Q Q
  return (R2.take 6, Q2.take 5)

private theorem gStep_spec (ρ₀ : Env Γ₀) {mask one : ℕ} (R Q D : List ℕ) (hR : R.length = 6)
    (hQ : Q.length = 5) (hD : D.length = 6) :
    Spec ρ₀ (gStep mask one R Q D)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ Limbs vs Q ∧ Limbs vs D ∧
        lval vs R < 2 * lval vs D ∧ lval vs D < 2 ^ 161 ∧ lval vs Q < 2 ^ 159)
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 6 ∧ Limbs vs o.2 ∧ o.2.length = 5 ∧
        (lval vs o.1, lval vs o.2) = tStep (lval vs D) (lval vs R, lval vs Q)) := by
  unfold gStep
  refine Spec.start fun vs0 ⟨hm, h1, hRl, hQl, hDl, hlt, hD161, hQb⟩ => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) R D (hR.trans hD.symm))
    (fun vs hv => ⟨hm.mono hv, h1.mono hv, hRl.mono hv, hDl.mono hv⟩)
    fun T vs1 e1 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hRl e1, lval_mono hDl e1, hR] at hT3
  set Rv := lval vs0 R
  set Dv := lval vs0 D
  set Qv := lval vs0 Q
  have hRv : Rv < 2 ^ 192 := by have := lval_lt hRl; rwa [hR] at this
  -- the bit, and the difference
  set W := vs1.getD (T.getD 6 0) 0 with hWdef
  have hW : W.toNat = if Dv ≤ Rv then 1 else 0 := by
    rw [hWdef, lval_limb hT1 (by omega)]
    have : lval vs1 T = Rv + 2 ^ 192 - Dv := by omega
    rw [this]
    split_ifs with h
    · rw [show Rv + 2 ^ 192 - Dv = (Rv - Dv) + 2 ^ 192 * 1 by omega,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega)]; rfl
    · rw [Nat.div_eq_of_lt (by omega)]; rfl
  have hWb : W.toNat < 2 := by rw [hW]; split_ifs <;> norm_num
  have hTlo : lval vs1 (T.take 6) = Rv + 2 ^ 192 - Dv - (if Dv ≤ Rv then 2 ^ 192 else 0) := by
    rw [lval_take hT1]
    have e : lval vs1 T = Rv + 2 ^ 192 - Dv := by omega
    rw [e]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; simp
  have hHW : Has vs1 (T.getD 6 0) W := limbs_has hT1 (by omega)
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := T.getD 6 0) (w := W) (T.take 6) R
      (by rw [List.length_take, hT2, hR]; rfl))
    (fun vs hv => ⟨hHW.mono hv, (Limbs.take hT1 6).mono hv, hRl.mono (e1.trans hv)⟩)
    fun R1 vs2 e2 ⟨hR1, hR1l, hR1v⟩ => ?_
  rw [lval_mono (Limbs.take hT1 6) e2, hTlo, lval_mono hRl (e1.trans e2)] at hR1v
  have hR1v' : lval vs2 R1 = if Dv ≤ Rv then Rv - Dv else Rv := by
    rw [hR1v, hW]; split_ifs <;> omega
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) R1 R1 rfl)
    (fun vs hv => ⟨hm.mono (e1.trans (e2.trans hv)), rfl, hR1.mono hv, hR1.mono hv⟩)
    fun R2 vs3 e3 ⟨hR2, hR2l, hR2v⟩ => ?_
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) (some (T.getD 6 0)) (C := W) (by omega) Q Q rfl)
    (fun vs hv => ⟨hm.mono (e1.trans (e2.trans (e3.trans hv))), hHW.mono (e2.trans (e3.trans hv)),
      hQl.mono (e1.trans (e2.trans (e3.trans hv))), hQl.mono (e1.trans (e2.trans (e3.trans hv)))⟩)
    fun Q2 vs4 e4 ⟨hQ2, hQ2l, hQ2v⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  have e04 : Ext vs0 vs := e1.trans (e2.trans (e3.trans (e4.trans hv)))
  rw [lval_mono hR1 e3, hR1v', show (0 : BitVec 64).toNat = 0 from rfl] at hR2v
  rw [lval_mono hQl (e1.trans (e2.trans (e3.trans e4)))] at hQ2v
  have l1 : (R2.take 6).length = 6 := by
    rw [List.length_take, hR2l, hR1l, List.length_take, hT2, hR]; rfl
  have l2 : (Q2.take 5).length = 5 := by rw [List.length_take, hQ2l, hQ]; rfl
  refine ⟨(Limbs.take hR2 6).mono (e4.trans hv), l1, (Limbs.take hQ2 5).mono hv, l2, ?_⟩
  rw [lval_mono (Limbs.take hR2 6) (e4.trans hv), lval_take hR2, lval_mono (Limbs.take hQ2 5) hv,
    lval_take hQ2, hR2v, hQ2v, hW, lval_mono hRl e04, lval_mono hQl e04, lval_mono hDl e04, tStep]
  simp only
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp only [Prod.mk.injEq]; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp only [Prod.mk.injEq]; omega

/-! ## Eight steps, as a C function -/

private theorem tStep_lt {D : ℕ} {p : ℕ × ℕ} (h : p.1 < 2 * D) :
    (tStep D p).1 < 2 * D ∧ (tStep D p).2 + 1 ≤ 2 * (p.2 + 1) := by
  unfold tStep; split_ifs <;> simp only <;> omega

private theorem tDiv_lt {D : ℕ} : ∀ (n : ℕ) (p : ℕ × ℕ), p.1 < 2 * D →
    (tDiv D n p).1 < 2 * D ∧ (tDiv D n p).2 + 1 ≤ 2 ^ n * (p.2 + 1)
  | 0, p, h => by simp [tDiv, h]
  | n + 1, p, h => by
      obtain ⟨h1, h2⟩ := tStep_lt h
      obtain ⟨h3, h4⟩ := tDiv_lt n (tStep D p) h1
      refine ⟨h3, ?_⟩
      rw [tDiv, pow_succ]
      calc (tDiv D n (tStep D p)).2 + 1 ≤ 2 ^ n * ((tStep D p).2 + 1) := h4
        _ ≤ 2 ^ n * (2 * (p.2 + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ n * 2 * (p.2 + 1) := by ring

/-- `n` steps. -/
def gSteps (mask one : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → Gen (List ℕ × List ℕ)
  | 0, R, Q, _ => return (R, Q)
  | n + 1, R, Q, D => do
      let o ← gStep mask one R Q D
      gSteps mask one n o.1 o.2 D

private theorem gSteps_spec (ρ₀ : Env Γ₀) {mask one : ℕ} (D : List ℕ) (hD : D.length = 6) :
    ∀ (n : ℕ) (R Q : List ℕ), R.length = 6 → Q.length = 5 → n ≤ 159 →
    Spec ρ₀ (gSteps mask one n R Q D)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ Limbs vs Q ∧ Limbs vs D ∧
        lval vs R < 2 * lval vs D ∧ lval vs D < 2 ^ 161 ∧ lval vs Q < 2 ^ (159 - n))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 6 ∧ Limbs vs o.2 ∧ o.2.length = 5 ∧
        (lval vs o.1, lval vs o.2) = tDiv (lval vs D) n (lval vs R, lval vs Q))
  | 0, R, Q, hR, hQ, _ => by
      unfold gSteps
      exact Spec.pure fun vs ⟨_, _, hRl, hQl, _⟩ => ⟨hRl, hR, hQl, hQ, rfl⟩
  | n + 1, R, Q, hR, hQ, hn => by
      unfold gSteps
      refine Spec.start fun vs0 ⟨hm, h1, hRl, hQl, hDl, hlt, hD161, hQb⟩ => ?_
      refine Spec.gen_step (gStep_spec ρ₀ (mask := mask) (one := one) R Q D hR hQ hD)
        (fun vs hv => ⟨hm.mono hv, h1.mono hv, hRl.mono hv, hQl.mono hv, hDl.mono hv,
          by rw [lval_mono hRl hv, lval_mono hDl hv]; exact hlt,
          by rw [lval_mono hDl hv]; exact hD161,
          by rw [lval_mono hQl hv]; exact lt_of_lt_of_le hQb (Nat.pow_le_pow_right (by norm_num) (by omega))⟩)
        fun o vs1 e1 ⟨ho1, ho1l, ho2, ho2l, hov⟩ => ?_
      rw [lval_mono hRl e1, lval_mono hQl e1, lval_mono hDl e1] at hov
      obtain ⟨hs1, hs2⟩ := tStep_lt (D := lval vs0 D) (p := (lval vs0 R, lval vs0 Q)) hlt
      rw [← hov] at hs1 hs2
      simp only at hs1 hs2
      refine Spec.last (gSteps_spec ρ₀ D hD n o.1 o.2 ho1l ho2l (by omega))
        (fun vs hv => ⟨hm.mono (e1.trans hv), h1.mono (e1.trans hv), ho1.mono hv, ho2.mono hv,
          hDl.mono (e1.trans hv), by rw [lval_mono ho1 hv, lval_mono hDl (e1.trans hv)]; exact hs1,
          by rw [lval_mono hDl (e1.trans hv)]; exact hD161, by
            rw [lval_mono ho2 hv]
            have : 2 * (lval vs0 Q + 1) ≤ 2 ^ (159 - n) := by
              rw [show 159 - n = (159 - (n + 1)) + 1 by omega, pow_succ]; omega
            omega⟩)
        fun o' vs hv ⟨h1', h2', h3', h4', h5'⟩ => ⟨h1', h2', h3', h4', ?_⟩
      rw [h5', lval_mono ho1 hv, lval_mono ho2 hv, lval_mono hDl (e1.trans hv), hov, tDiv,
        lval_mono hRl (e1.trans hv), lval_mono hQl (e1.trans hv)]

/-- The body of `gDiv8`: eight steps on its arguments `R` (`0..5`), `Q` (`6..10`) and `D`
(`11..16`), returning `R'` and `Q'` in eleven limbs. -/
def gDiv8Body : Gen (List ℕ) := do
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let one ⇐ Gen.emit (.const 1)
  let o ⇐ Gen.noted
      "Eight restoring division steps: bit = (D <= R), R = 2*(R - bit*D), Q = 2*Q + bit."
    <| gSteps mask one 8 (List.range' 0 6) (List.range' 6 5) (List.range' 11 6)
  return o.1 ++ o.2

private theorem gDiv8Body_spec :
    Spec (Γ₀ := []) .nil gDiv8Body
      (fun vs => Limbs vs (List.range' 0 6) ∧ Limbs vs (List.range' 6 5) ∧
        Limbs vs (List.range' 11 6) ∧ lval vs (List.range' 0 6) < 2 * lval vs (List.range' 11 6) ∧
        lval vs (List.range' 11 6) < 2 ^ 161 ∧ lval vs (List.range' 6 5) < 2 ^ 151)
      (fun r vs => Limbs vs r ∧ r.length = 11 ∧
        lval vs r = (tDiv (lval vs (List.range' 11 6)) 8
            (lval vs (List.range' 0 6), lval vs (List.range' 6 5))).1 +
          2 ^ 192 * (tDiv (lval vs (List.range' 11 6)) 8
            (lval vs (List.range' 0 6), lval vs (List.range' 6 5))).2) := by
  unfold gDiv8Body
  refine Spec.start fun vs0 ⟨hR, hQ, hD, hlt, hD161, hQb⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hm => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs2 e2 h1 => ?_
  refine Spec.gen_step (gSteps_spec .nil (mask := mask) (one := one) (List.range' 11 6) (by simp) 8
      (List.range' 0 6) (List.range' 6 5) (by simp) (by simp) (by norm_num))
    (fun vs hv => ⟨hm.mono (e2.trans hv), h1.mono hv, hR.mono (e1.trans (e2.trans hv)),
      hQ.mono (e1.trans (e2.trans hv)), hD.mono (e1.trans (e2.trans hv)),
      by rw [lval_mono hR (e1.trans (e2.trans hv)), lval_mono hD (e1.trans (e2.trans hv))]; exact hlt,
      by rw [lval_mono hD (e1.trans (e2.trans hv))]; exact hD161,
      by rw [lval_mono hQ (e1.trans (e2.trans hv))]; exact hQb⟩)
    fun o vs3 e3 ⟨ho1, ho1l, ho2, ho2l, hov⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  have e03 : Ext vs0 vs3 := e1.trans (e2.trans e3)
  refine ⟨(ho1.append ho2).mono hv, by simp [ho1l, ho2l], ?_⟩
  rw [lval_mono (ho1.append ho2) hv, lval_append, ho1l, lval_mono hR (e03.trans hv),
    lval_mono hQ (e03.trans hv), lval_mono hD (e03.trans hv), ← lval_mono hR e03, ← lval_mono hQ e03,
    ← lval_mono hD e03, ← hov]

/-- Eight steps, as a call of the C function `c64_tan_div8` (`gDiv8Body`). -/
def gDiv8 (R Q D : List ℕ) : Gen (List ℕ) :=
  Gen.call "c64_tan_div8" .dontCare 17 gDiv8Body (R ++ Q ++ D)
    (params := ["r0", "r1", "r2", "r3", "r4", "r5", "q0", "q1", "q2", "q3", "q4",
      "d0", "d1", "d2", "d3", "d4", "d5"])

private theorem gDiv8_spec (ρ₀ : Env Γ₀) (R Q D : List ℕ) (hR : R.length = 6) (hQ : Q.length = 5)
    (hD : D.length = 6) :
    Spec ρ₀ (gDiv8 R Q D)
      (fun vs => Limbs vs R ∧ Limbs vs Q ∧ Limbs vs D ∧ lval vs R < 2 * lval vs D ∧
        lval vs D < 2 ^ 161 ∧ lval vs Q < 2 ^ 151)
      (fun r vs => Limbs vs r ∧ r.length = 11 ∧
        lval vs r = (tDiv (lval vs D) 8 (lval vs R, lval vs Q)).1 +
          2 ^ 192 * (tDiv (lval vs D) 8 (lval vs R, lval vs Q)).2) := by
  unfold gDiv8
  have hl : (R ++ Q ++ D).length = 17 := by simp [hR, hQ, hD]
  have tR : ((R ++ Q ++ D).drop 0).take 6 = R := by simp [hR]
  have tQ : ((R ++ Q ++ D).drop 6).take 5 = Q := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
    simp [hQ]
  have tD : ((R ++ Q ++ D).drop 11).take 6 = D := by
    rw [show 11 = (R ++ Q).length by simp [hR, hQ], List.drop_left]
    exact List.take_of_length_le (by omega)
  refine Spec.intro fun vs0 ⟨hRl, hQl, hDl, hlt, hD161, hQb⟩ => ?_
  refine Spec.conseq ((Spec.call (name := "c64_tan_div8") (hint := .dontCare) gDiv8Body_spec hl).frame
      (ext_stable vs0)) (fun vs h => ?_) (fun r vs h => ?_)
  · subst h
    have aR := lval_args (vs := vs) (a := R ++ Q ++ D) (s := 0) (k := 6) (by omega)
    have aQ := lval_args (vs := vs) (a := R ++ Q ++ D) (s := 6) (k := 5) (by omega)
    have aD := lval_args (vs := vs) (a := R ++ Q ++ D) (s := 11) (k := 6) (by omega)
    rw [tR] at aR; rw [tQ] at aQ; rw [tD] at aD
    refine ⟨⟨fun ix hix => ?_, limbs_args (by omega) (by rw [tR]; exact hRl),
      limbs_args (by omega) (by rw [tQ]; exact hQl), limbs_args (by omega) (by rw [tD]; exact hDl), by rw [aR, aD]; exact hlt, by rw [aD]; exact hD161,
      by rw [aQ]; exact hQb⟩, [], by simp⟩
    simp only [List.mem_append] at hix
    rcases hix with (h | h) | h
    · exact (hRl ix h).1
    · exact (hQl ix h).1
    · exact (hDl ix h).1
  · obtain ⟨⟨cw, ⟨us, rfl⟩, ⟨hq1, hq2, hq3⟩, hrl, hrk⟩, ⟨ws, rfl⟩⟩ := h
    have hw : ∀ ix ∈ List.range' 0 17, ix < ((R ++ Q ++ D).map ((vs0 ++ ws).getD · 0)).length := by
      intro ix hix; simp at hix ⊢; omega
    have ext : ∀ s k, s + k ≤ 17 → lval ((R ++ Q ++ D).map ((vs0 ++ ws).getD · 0) ++ us)
        (List.range' s k) = lval (vs0 ++ ws) (((R ++ Q ++ D).drop s).take k) := fun s k h => by
      rw [lval_ext (fun ix hix => hw ix (by simp at hix ⊢; omega)), lval_args (by omega)]
    refine ⟨Limbs.reidx (by rw [hrl]) hq1 hrk, by rw [hrl, hq2], ?_⟩
    rw [lval_reidx (by rw [hrl]) (fun k hk => (hrk k hk).2), hq3, ext 0 6 (by norm_num),
      ext 6 5 (by norm_num), ext 11 6 (by norm_num), tR, tQ, tD]

/-- `8k` steps, `k` calls. -/
def gDivLoop (D : List ℕ) : ℕ → List ℕ → List ℕ → Gen (List ℕ × List ℕ)
  | 0, R, Q => return (R, Q)
  | k + 1, R, Q => do
      let r ⇐ gDiv8 R Q D
      gDivLoop D k (r.take 6) (r.drop 6)

private theorem gDivLoop_spec (ρ₀ : Env Γ₀) (D : List ℕ) (hD : D.length = 6) :
    ∀ (k : ℕ) (R Q : List ℕ), R.length = 6 → Q.length = 5 → k ≤ 19 →
    Spec ρ₀ (gDivLoop D k R Q)
      (fun vs => Limbs vs R ∧ Limbs vs Q ∧ Limbs vs D ∧ lval vs R < 2 * lval vs D ∧
        lval vs D < 2 ^ 161 ∧ lval vs Q + 1 ≤ 2 ^ (159 - 8 * k))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 6 ∧ Limbs vs o.2 ∧ o.2.length = 5 ∧
        (lval vs o.1, lval vs o.2) = tDiv (lval vs D) (8 * k) (lval vs R, lval vs Q))
  | 0, R, Q, hR, hQ, _ => by
      unfold gDivLoop
      exact Spec.pure fun vs ⟨hRl, hQl, _⟩ => ⟨hRl, hR, hQl, hQ, rfl⟩
  | k + 1, R, Q, hR, hQ, hk => by
      unfold gDivLoop
      refine Spec.start fun vs0 ⟨hRl, hQl, hDl, hlt, hD161, hQb⟩ => ?_
      have hQ151 : lval vs0 Q < 2 ^ 151 := by
        have : 2 ^ (159 - 8 * (k + 1)) ≤ 2 ^ 151 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine Spec.gen_step (gDiv8_spec ρ₀ R Q D hR hQ hD)
        (fun vs hv => ⟨hRl.mono hv, hQl.mono hv, hDl.mono hv,
          by rw [lval_mono hRl hv, lval_mono hDl hv]; exact hlt, by rw [lval_mono hDl hv]; exact hD161,
          by rw [lval_mono hQl hv]; exact hQ151⟩)
        fun r vs1 e1 ⟨hr, hrl, hrv⟩ => ?_
      rw [lval_mono hRl e1, lval_mono hQl e1, lval_mono hDl e1] at hrv
      obtain ⟨hs1, hs2⟩ := tDiv_lt (D := lval vs0 D) 8 (lval vs0 R, lval vs0 Q) hlt
      set p := tDiv (lval vs0 D) 8 (lval vs0 R, lval vs0 Q) with hp
      have hp1 : p.1 < 2 ^ 192 := by omega
      have vR : lval vs1 (r.take 6) = p.1 := by
        rw [lval_take hr, hrv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1]
      have vQ : lval vs1 (r.drop 6) = p.2 := by
        rw [lval_drop hr, hrv, show 32 * 6 = 192 from rfl, Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt hp1, zero_add]
      refine Spec.last (gDivLoop_spec ρ₀ D hD k (r.take 6) (r.drop 6) (by simp [hrl])
          (by simp [hrl]) (by omega))
        (fun vs hv => ⟨(Limbs.take hr 6).mono hv, (Limbs.drop hr 6).mono hv, hDl.mono (e1.trans hv),
          by rw [lval_mono (Limbs.take hr 6) hv, vR, lval_mono hDl (e1.trans hv)]; exact hs1,
          by rw [lval_mono hDl (e1.trans hv)]; exact hD161, by
            rw [lval_mono (Limbs.drop hr 6) hv, vQ]
            calc p.2 + 1 ≤ 2 ^ 8 * (lval vs0 Q + 1) := hs2
              _ ≤ 2 ^ 8 * 2 ^ (159 - 8 * (k + 1)) := Nat.mul_le_mul_left _ hQb
              _ = 2 ^ (159 - 8 * k) := by rw [← pow_add]; congr 1; omega⟩)
        fun o vs hv ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, ?_⟩
      rw [h5, lval_mono (Limbs.take hr 6) hv, lval_mono (Limbs.drop hr 6) hv, vR, vQ,
        lval_mono hDl (e1.trans hv), lval_mono hRl (e1.trans hv), lval_mono hQl (e1.trans hv),
        show 8 * (k + 1) = 8 + 8 * k by ring, tDiv_add]

/-! ## Normalization -/

/-- The limbs `k, …, k + n - 1` of the six-limb window of `N` that ends at its top limb `t`, from
its eight limbs `Nl`: limb `k + t - 5` of `N`. -/
def gWin (Nl : List ℕ) : ℕ → ℕ → Gen (List ℕ)
  | _, 0 => return []
  | k, n + 1 => do
      let x ⇐ Gen.emit (.sel (Nl.getD 6 0) (Nl.getD (k + 1) 0) (Nl.getD k 0))
      let y ⇐ Gen.emit (.sel (Nl.getD 7 0) (Nl.getD (k + 2) 0) x)
      let r ⇐ gWin Nl (k + 1) n
      return y :: r

private theorem gWin_spec (ρ₀ : Env Γ₀) (Nl : List ℕ) (N : ℕ) : ∀ (n k : ℕ), k + n ≤ 6 →
    Spec ρ₀ (gWin Nl k n) (fun vs => ∀ i < 8, Has vs (Nl.getD i 0) (BitVec.ofNat 64 (dg N i)))
      (fun r vs => r.length = n ∧
        ∀ j < n, Has vs (r.getD j 0) (BitVec.ofNat 64 (dg N (k + j + dgPick N 2 1 0))))
  | 0, k, _ => by
      unfold gWin
      exact Spec.pure fun vs _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, k, hk => by
      unfold gWin
      refine Spec.start fun vs0 hD => ?_
      have hDl : ∀ i, dg N i < 2 ^ 64 := fun i => lt_of_lt_of_le (dg_lt N i) (by norm_num)
      refine Spec.emit_step (w := BitVec.ofNat 64 (if dg N 6 ≠ 0 then dg N (k + 1) else dg N k))
        (fun vs hv => by
          rw [sem_sel ((hD 6 (by norm_num)).mono hv) ((hD (k + 1) (by omega)).mono hv)
            ((hD k (by omega)).mono hv), sel_ofNat (hDl 6)]
          split_ifs <;> rfl) fun x vs1 e1 hx => ?_
      refine Spec.emit_step (w := BitVec.ofNat 64 (dg N (k + 0 + dgPick N 2 1 0)))
        (fun vs hv => by
          rw [sem_sel ((hD 7 (by norm_num)).mono (e1.trans hv)) ((hD (k + 2) (by omega)).mono (e1.trans hv))
            (hx.mono hv), sel_ofNat (hDl 7), dgPick]
          split_ifs <;> rfl) fun y vs2 e2 hy => ?_
      refine Spec.gen_step (gWin_spec ρ₀ Nl N n (k + 1) (by omega))
        (fun vs hv i hi => (hD i hi).mono (e1.trans (e2.trans hv)))
        fun r vs3 e3 ⟨hrl, hr⟩ => ?_
      refine Spec.ret fun vs hv => ⟨by simp [hrl], fun j hj => ?_⟩
      rcases j with _ | j
      · exact hy.mono (e3.trans hv)
      · have := (hr j (by omega)).mono hv
        simp only [List.getD_cons_succ]
        rwa [show k + 1 + j = k + (j + 1) by ring] at this

/-- Limbs holding the digits `s, s + 1, …` of `N` are worth `N / 2^(32s)`, cut. -/
private theorem lval_digits {vs : List (BitVec 64)} {N : ℕ} : ∀ (r : List ℕ) (s : ℕ),
    (∀ j < r.length, Has vs (r.getD j 0) (BitVec.ofNat 64 (dg N (s + j)))) →
    Limbs vs r ∧ lval vs r = N / 2 ^ (32 * s) % 2 ^ (32 * r.length)
  | [], s, _ => ⟨fun _ h => absurd h (List.not_mem_nil), by simp [lval, Nat.mod_one]⟩
  | ix :: r, s, h => by
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero, add_zero] at h0
      have hv0 : (vs.getD ix 0).toNat = dg N s := by
        rw [h0.2, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (dg_lt N s) (by norm_num))
      obtain ⟨hl, hv⟩ := lval_digits r (s + 1) fun j hj => by
        have := h (j + 1) (by simp; omega)
        simpa [show s + (j + 1) = s + 1 + j by ring] using this
      refine ⟨Limbs.cons.2 ⟨⟨h0.1, by rw [hv0]; exact dg_lt N s⟩, hl⟩, ?_⟩
      rw [lval, hv0, hv, List.length_cons, div_digit N s, dg]
      rw [show 32 * (s + 1) = 32 * s + 32 by ring, pow_add, ← Nat.div_div_eq_div_mul,
        show 32 * (r.length + 1) = 32 + 32 * r.length by ring, pow_add, Nat.mod_mul]
      congr 1
      · rw [Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (dvd_refl _)]
      · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),
          zero_add]

/-- **Normalization**: from the eight limbs of `N ∈ [2^162, 2^225)`, its top 161 bits `tNm N` in
six limbs and the shift `tSh N`. `zr` holds `0`. -/
def gNorm (mask zr : ℕ) (Nl : List ℕ) : Gen (List ℕ × ℕ) := do
  let w ⇐ Gen.noted
      "Normalize the 8 limbs of N: w is the six-limb window that ends at the top nonzero limb."
    (gWin Nl 0 6)
  let lg ⇐ Gen.noted
      "Shift it right until its top bit is bit 160 of M."
    (gLog zr (w.getD 5 0))
  let M ⇐ shrWin mask lg (w ++ [zr])
  let c32 ⇐ Gen.noted
      "sh = the total right shift: 32 bits per limb skipped, plus lg."
    (Gen.emit (.const 32))
  let c64 ⇐ Gen.emit (.const 64)
  let y ⇐ Gen.emit (.sel (Nl.getD 6 0) c32 zr)
  let b ⇐ Gen.emit (.sel (Nl.getD 7 0) c64 y)
  let sh ⇐ Gen.emit (.add b lg)
  return (M, sh)

private theorem pick_t (N : ℕ) : dgPick N 7 6 5 = dgPick N 2 1 0 + 5 := by
  unfold dgPick; split_ifs <;> rfl

private theorem gNorm_spec (ρ₀ : Env Γ₀) {mask zr : ℕ} {Nl : List ℕ} {N : ℕ} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    Spec ρ₀ (gNorm mask zr Nl)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs zr 0 ∧ Limbs vs Nl ∧ lval vs Nl = N)
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 6 ∧ lval vs o.1 = tNm N ∧
        Has vs o.2 (BitVec.ofNat 64 (tSh N))) := by
  unfold gNorm
  refine Spec.start fun vs0 ⟨hmask, hzr, hN1, hN2⟩ => ?_
  have hD : ∀ i < 8, Has vs0 (Nl.getD i 0) (BitVec.ofNat 64 (dg N i)) := fun i hi => by
    refine ⟨(limbs_has hN1 (by omega)).1, BitVec.eq_of_toNat_eq ?_⟩
    rw [lval_limb hN1 (by omega), hN2, BitVec.toNat_ofNat, dg]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))).symm
  have hDl : ∀ i, dg N i < 2 ^ 64 := fun i => lt_of_lt_of_le (dg_lt N i) (by norm_num)
  obtain ⟨hG1, hL, ht5, ht7, -⟩ := c64_out_nat hlo hhi
  set t := dgPick N 7 6 5 with ht
  set G := dg N t with hGdef
  set sb := dgPick N 2 1 0 with hsb
  have hts : t = sb + 5 := pick_t N
  have hGb : G < 2 ^ 32 := dg_lt N t
  set g := G.log2 with hg
  have hg32 : g < 32 := by have := (Nat.log2_lt (by omega : G ≠ 0)).2 hGb; omega
  -- the window
  refine Spec.gen_step (gWin_spec ρ₀ Nl N 6 0 (by norm_num)) (fun vs hv i hi => (hD i hi).mono hv)
    fun w vs1 e1 ⟨hwl, hw⟩ => ?_
  have hw' : ∀ j < w.length, Has vs1 (w.getD j 0) (BitVec.ofNat 64 (dg N (sb + j))) := fun j hj => by
    have := hw j (by omega); rwa [zero_add, add_comm j] at this
  obtain ⟨hwL, hwV⟩ := lval_digits w sb hw'
  have htop : Has vs1 (w.getD 5 0) (BitVec.ofNat 64 G) := by
    have := hw' 5 (by omega); rwa [show sb + 5 = t from hts.symm] at this
  have hG64 : (BitVec.ofNat 64 G).toNat = G := by rw [BitVec.toNat_ofNat]; omega
  refine Spec.gen_step (gLog_spec ρ₀ (zr := zr) (cur := w.getD 5 0) (C := BitVec.ofNat 64 G)
      (by rw [hG64]; exact hG1) (by rw [hG64]; exact hGb))
    (fun vs hv => ⟨hzr.mono (e1.trans hv), htop.mono hv⟩) fun lg vs2 e2 hlg => ?_
  rw [hG64] at hlg
  have vlg : (BitVec.ofNat 64 g).toNat = g := by rw [BitVec.toNat_ofNat]; omega
  have hsrc : Limbs vs2 (w ++ [zr]) :=
    (hwL.mono e2).append (Limbs.of_has (hzr.mono (e1.trans e2)) (by decide))
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := lg) (r := g) vlg (by omega) (w ++ [zr]))
    (fun vs hv => ⟨hmask.mono (e1.trans (e2.trans hv)), hlg.mono hv, hsrc.mono hv⟩)
    fun M vs4 e4 ⟨hM1, hM2, hM3⟩ => ?_
  have hzv : lval vs2 [zr] = 0 := by
    simp only [lval, (hzr.mono (e1.trans e2)).2]; rfl
  rw [lval_mono hsrc e4, lval_append, hzv, mul_zero, add_zero, lval_mono hwL e2, hwV,
    List.length_append, hwl] at hM3
  simp only [List.length_singleton] at hM3
  have hM2' : M.length = 6 := by rw [hM2, List.length_append, hwl]; rfl
  refine Spec.emit_step (w := 32) (fun _ _ => rfl) fun c32 vs5 e5 hc32 => ?_
  refine Spec.emit_step (w := 64) (fun _ _ => rfl) fun c64 vs6 e6 hc64 => ?_
  have e06 : Ext vs0 vs6 := e1.trans (e2.trans (e4.trans (e5.trans e6)))
  refine Spec.emit_step (w := if dg N 6 ≠ 0 then 32 else 0) (fun vs hv => by
      rw [sem_sel ((hD 6 (by norm_num)).mono (e06.trans hv)) (hc32.mono (e6.trans hv))
        (hzr.mono (e06.trans hv)), sel_ofNat (hDl 6)]) fun y vs7 e7 hy => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (32 * sb)) (fun vs hv => by
      rw [sem_sel ((hD 7 (by norm_num)).mono (e06.trans (e7.trans hv))) (hc64.mono (e7.trans hv))
        (hy.mono hv), sel_ofNat (hDl 7), hsb, dgPick]
      split_ifs <;> rfl) fun b vs8 e8 hb => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (32 * sb + g)) (fun vs hv => by
      rw [sem_add (hb.mono hv) (hlg.mono (e4.trans (e5.trans (e6.trans (e7.trans
        (e8.trans hv)))))), BitVec.ofNat_add]) fun sh vs9 e9 hsh => ?_
  refine Spec.ret fun vs hv => ?_
  have e4v : Ext vs4 vs := e5.trans (e6.trans (e7.trans (e8.trans (e9.trans hv))))
  -- the arithmetic
  have hlog : N.log2 = 32 * t + g := by rw [hL]; omega
  have hNt : N < 2 ^ (32 * sb + 192) := by
    have h1 : N < 2 ^ (N.log2 + 1) := Nat.lt_log2_self
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hW : N / 2 ^ (32 * sb) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le hNt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hshv : tSh N = 32 * sb + g := by unfold tSh; omega
  refine ⟨hM1.mono e4v, hM2', ?_, ?_⟩
  · rw [lval_mono hM1 e4v, hM3, Nat.mod_eq_of_lt hW, tNm, hshv, pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hW)
  · rw [hshv]; exact hsh.mono hv

/-! ## The accurate path -/

/-- The kernels of `sin` and `cos` after the reduction by `Bn`: at the table entries `j` and
`j + 64 mod 256`. -/
def tanKers (Bn e m : ℕ) : (ℕ × Bool) × (ℕ × Bool) :=
  let R := c64RedB Bn e m
  (c64Ker R.1 R.2.1 R.2.2, c64Ker ((R.1 + 64) % 256) R.2.1 R.2.2)

/-- The core of the accurate path, from the word `ax` of `|x|` and the sign `sx` of `x`: the
reduction by `Bn`, both kernels, the quotient, and its output word by `out` (`tanCoreG`). -/
def gTanQG (out : List ℕ → ℕ → Gen ℕ) (Bn ax sx : ℕ) : Gen ℕ := do
  let o ⇐ Gen.noted
      "\nReduction of |x|: table index, sign and fraction of the reduced argument."
    (gRedB Bn ax)
  let ks ⇐ Gen.noted
      "\nsin in fixed point (magnitude N/2^224 and sign)."
    (gKer o.1 o.2.1 o.2.2)
  let c64 ⇐ Gen.noted "\ncos is the sine 64 table entries further (a quarter turn)."
    (Gen.emit (.const 64))
  let j1 ⇐ Gen.emit (.add o.1 c64)
  let c255 ⇐ Gen.emit (.const 255)
  let j ⇐ Gen.emit (.and j1 c255)
  let kc ⇐ gKer j o.2.1 o.2.2
  let mask ⇐ Gen.noted "\nNormalize both to 161 bits: S = ns*2^e_s, C = nc*2^e_c."
    (Gen.emit (.const 0xffffffff))
  let zr ⇐ Gen.emit (.const 0)
  let ns ⇐ gNorm mask zr ks.1
  let nc ⇐ gNorm mask zr kc.1
  let q ⇐ Gen.noted
      "\nQ = floor(2^135 * ns / nc) by restoring division: 136 steps, 8 per call."
    (gDivLoop nc.1 17 ns.1 [zr, zr, zr, zr, zr])
  let s1 ⇐ Gen.noted
      "\nThe sign: that of sin, xor that of cos, xor that of x."
    (Gen.emit (.xor ks.2 kc.2))
  let sg ⇐ Gen.emit (.xor s1 sx)
  let bits ⇐ Gen.noted
      "\nRound Q * 2^-160, then add 25 + e_s - e_c to the exponent field."
    (out ([zr, zr] ++ q.2 ++ [zr]) sg)
  let c25 ⇐ Gen.emit (.const 25)
  let e1 ⇐ Gen.emit (.add ns.2 c25)
  let e2 ⇐ Gen.emit (.shl e1 52)
  let b1 ⇐ Gen.emit (.add bits e2)
  let e3 ⇐ Gen.emit (.shl nc.2 52)
  Gen.emit (.sub b1 e3)

/-- The core of the accurate path of `mathri_tan_cr`: the quotient rounded to nearest (`tanCore`). -/
def gTanQ (Bn ax sx : ℕ) : Gen ℕ := gTanQG gFixOut Bn ax sx

/-- The output word of the quotient of the kernel results `S`, `C`, with the sign of `x`, for an
output word `f N s` of `±N/2^224` (`c64Bits` rounds, `Mathri.Sin.c64BitsZ` truncates): its exponent
field moved by `25 + σs - σc`. -/
def tanCoreG (f : ℕ → Bool → ℕ) (S C : ℕ × Bool) (sx : Bool) : ℕ :=
  f (tQuo (tNm S.1) (tNm C.1) * 2 ^ 64) (S.2 ^^ C.2 ^^ sx) + (tSh S.1 + 25) * 2 ^ 52 - tSh C.1 * 2 ^ 52

theorem tanCoreG_bits (S C : ℕ × Bool) (sx : Bool) : tanCoreG c64Bits S C sx = tanCore S C sx := rfl

/-- The accurate path, from the word `xb` of `x`. -/
def gAccT (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
      "Accurate path of tan: the quotient of sin and cos of |x| in fixed point, with the sign of x."
    (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xb c)
  let sx ⇐ Gen.emit (.shr xb 63)
  let b2 ⇐ gTanQ c64Bn ax sx
  let hx ⇐ Gen.noted
      "\nOne input is too close to a midpoint: return its stored result, signed."
    (Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.tanHardX)))
  let d ⇐ Gen.emit (.xor ax hx)
  let s63 ⇐ Gen.emit (.shl sx 63)
  let hy ⇐ Gen.emit (.const (BitVec.ofNat 64 Mathri.TMD.tanHardY))
  let hw ⇐ Gen.emit (.or s63 hy)
  Gen.emit (.sel d b2 hw)

/-- The exponent field of `c64Bits N s` is at least `log2 N`. -/
private theorem c64Bits_ge (N : ℕ) (s : Bool) : N.log2 * 2 ^ 52 ≤ c64Bits N s := by
  unfold c64Bits
  calc N.log2 * 2 ^ 52 ≤ (N.log2 + 798) * 2 ^ 52 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ ≤ (if s then 2 ^ 63 else 0) + (N.log2 + 798) * 2 ^ 52 := Nat.le_add_left _ _
    _ ≤ _ := Nat.le_add_right _ _

private theorem sgn_word_xor (a b : Bool) :
    (if a then (1 : BitVec 64) else 0) ^^^ (if b then 1 else 0) = if (a ^^ b) then 1 else 0 := by
  cases a <;> cases b <;> decide

private theorem shl52 {n : ℕ} (h : n < 2 ^ 11) : BitVec.ofNat 64 n <<< 52 = BitVec.ofNat 64 (n * 2 ^ 52) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.shiftLeft_eq]

private theorem ofNat_sub64 {x c : ℕ} (h : c ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 c = BitVec.ofNat 64 (x - c) := by
  conv_lhs => rw [show x = (x - c) + c by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem xor_eq_zero64 {x y : BitVec 64} : x ^^^ y = 0 ↔ x = y :=
  ⟨fun h => by
    have : x = (x ^^^ y) ^^^ y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [this, h]; simp, fun h => by rw [h, BitVec.xor_self]; rfl⟩

/-- The word of `±tanHardY`, from the sign bit. -/
private theorem hard_word (X : BitVec 64) :
    (X >>> 63) <<< 63 ||| BitVec.ofNat 64 Mathri.TMD.tanHardY =
      BitVec.ofNat 64 (tanHardBits (decide (X.toNat / 2 ^ 63 = 1))) := by
  have hlt : X.toNat / 2 ^ 63 < 2 := by have := X.isLt; omega
  have hs : X >>> 63 = BitVec.ofNat 64 (X.toNat / 2 ^ 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  rw [hs]
  unfold tanHardBits Mathri.TMD.tanHardY
  rcases (by omega : X.toNat / 2 ^ 63 = 0 ∨ X.toNat / 2 ^ 63 = 1) with h | h <;> rw [h] <;> decide

private theorem zeros_limbs {vs : List (BitVec 64)} {zr : ℕ} (h : Has vs zr 0) :
    Limbs vs [zr, zr, zr, zr, zr] ∧ lval vs [zr, zr, zr, zr, zr] = 0 := by
  refine ⟨fun ix hix => ?_, by simp only [lval, h.2]; rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hix
  subst hix; exact ⟨h.1, by rw [h.2]; decide⟩

set_option maxHeartbeats 2000000 in
/-- **The core of the accurate path as a word program**: from the word `A` of `|x|`, with exponent
field `E` in `[844, 2046]` and fraction `F`, the sign word `X >>> 63` and both kernel magnitudes in
`[2^162, 2^225)`, `gTanQG out Bn` computes `tanCoreG f` of the kernels with the sign of `X`, for an
output program `out` that computes the word `f N s`. -/
theorem gTanQG_spec (ρ₀ : Env Γ₀) {out : List ℕ → ℕ → Gen ℕ} {f : ℕ → Bool → ℕ}
    (hout : ∀ {Nl : List ℕ} {sg N : ℕ} {sb : Bool}, Nl.length = 8 → 2 ^ 162 ≤ N → N < 2 ^ 225 →
      Spec ρ₀ (out Nl sg) (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs sg (if sb then 1 else 0))
        (fun o vs => Has vs o (BitVec.ofNat 64 (f N sb))))
    (hfge : ∀ N s, N.log2 * 2 ^ 52 ≤ f N s)
    (Bn : ℕ) {ax sx E F : ℕ} {A X : BitVec 64}
    (hAw : A.toNat = E * 2 ^ 52 + F) (hF : F < 2 ^ 52) (he : 844 ≤ E) (he' : E ≤ 2046)
    (hS1 : 2 ^ 162 ≤ (tanKers Bn E (F + 2 ^ 52)).1.1) (hS2 : (tanKers Bn E (F + 2 ^ 52)).1.1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (tanKers Bn E (F + 2 ^ 52)).2.1) (hC2 : (tanKers Bn E (F + 2 ^ 52)).2.1 < 2 ^ 225) :
    Spec ρ₀ (gTanQG out Bn ax sx) (fun vs => Has vs ax A ∧ Has vs sx (X >>> 63))
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanCoreG f (tanKers Bn E (F + 2 ^ 52)).1
        (tanKers Bn E (F + 2 ^ 52)).2 (decide (X.toNat / 2 ^ 63 = 1))))) := by
  unfold tanKers at hS1 hS2 hC1 hC2 ⊢
  obtain ⟨hR1, hR2⟩ : (c64RedB Bn E (F + 2 ^ 52)).1 < 256 ∧ (c64RedB Bn E (F + 2 ^ 52)).2.2 < 2 ^ 224 :=
    red_bounds_aux _ (Nat.mod_lt _ (by positivity))
  obtain ⟨R, hR⟩ : ∃ R, c64RedB Bn E (F + 2 ^ 52) = R := ⟨_, rfl⟩
  simp only [hR] at hS1 hS2 hC1 hC2 hR1 hR2 ⊢
  generalize hSd : c64Ker R.1 R.2.1 R.2.2 = S at hS1 hS2 ⊢
  generalize hCd : c64Ker ((R.1 + 64) % 256) R.2.1 R.2.2 = C at hC1 hC2 ⊢
  unfold gTanQG
  refine Spec.start fun vs0 ⟨hax, hsx⟩ => ?_
  refine Spec.gen_step (gRedB_spec ρ₀ Bn (xb := ax) (e := E) (mant := F) hAw hF he he')
    (fun vs hv => hax.mono hv) fun o vs4 e4 ⟨hj, hbit, hf, hf7, hfv⟩ => ?_
  simp only [hR] at hj hbit hfv
  have hJ : (BitVec.ofNat 64 R.1).toNat = R.1 :=
    by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- the kernel of `sin`
  refine Spec.gen_step (gKer_spec ρ₀ (J := BitVec.ofNat 64 R.1) (neg := R.2.1) (by omega) hf7)
    (fun vs hv => ⟨hj.mono hv, hbit.mono hv, hf.mono hv, by rw [lval_mono hf hv, hfv]; exact hR2⟩)
    fun ks vs5 e5 ⟨hk, hk8, hkv, hks⟩ => ?_
  rw [hJ, lval_mono hf (by ext_tac), hfv, hSd] at hkv hks
  -- the kernel of `cos`
  refine Spec.emit_step (w := 64) (fun _ _ => rfl) fun c64 vs6 e6 hc64 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 R.1 + 64)
    (fun vs hv => sem_add (hj.mono (by ext_tac)) (hc64.mono hv)) fun j1 vs7 e7 hj1 => ?_
  refine Spec.emit_step (w := 255) (fun _ _ => rfl) fun c255 vs8 e8 hc255 => ?_
  refine Spec.emit_step (w := (BitVec.ofNat 64 R.1 + 64) &&& 255)
    (fun vs hv => sem_and (hj1.mono (by ext_tac)) (hc255.mono hv)) fun jw vs9 e9 hjw => ?_
  have hJC : ((BitVec.ofNat 64 R.1 + 64) &&& 255 : BitVec 64).toNat = (R.1 + 64) % 256 := by
    rw [show (255 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      BitVec.toNat_add, BitVec.toNat_ofNat, show (64 : BitVec 64).toNat = 64 from rfl]
    omega
  refine Spec.gen_step (gKer_spec ρ₀ (J := (BitVec.ofNat 64 R.1 + 64) &&& 255) (neg := R.2.1)
      (by rw [hJC]; omega) hf7)
    (fun vs hv => ⟨hjw.mono hv, hbit.mono (by ext_tac), hf.mono (by ext_tac),
      by rw [lval_mono hf (by ext_tac), hfv]; exact hR2⟩)
    fun kc vs10 e10 ⟨hkc, hkc8, hkcv, hkcs⟩ => ?_
  rw [hJC, lval_mono hf (by ext_tac), hfv, hCd] at hkcv hkcs
  -- normalization
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs11 e11 hmask => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs12 e12 hzr => ?_
  refine Spec.gen_step (gNorm_spec ρ₀ (mask := mask) (zr := zr) (Nl := ks.1) hk8 hS1 hS2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hzr.mono hv, hk.mono (by ext_tac),
      by rw [lval_mono hk (by ext_tac), hkv]⟩)
    fun ns vs13 e13 ⟨hns1, hns2, hns3, hns4⟩ => ?_
  refine Spec.gen_step (gNorm_spec ρ₀ (mask := mask) (zr := zr) (Nl := kc.1) hkc8 hC1 hC2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hzr.mono (by ext_tac), hkc.mono (by ext_tac),
      by rw [lval_mono hkc (by ext_tac), hkcv]⟩)
    fun nc vs14 e14 ⟨hnc1, hnc2, hnc3, hnc4⟩ => ?_
  obtain ⟨hA1, hA2, hsS, -, -⟩ := tNm_spec hS1 hS2
  obtain ⟨hD1, hD2, hsC, -, -⟩ := tNm_spec hC1 hC2
  -- the division
  obtain ⟨hz1, hz2⟩ := zeros_limbs (hzr.mono (by ext_tac : Ext vs12 vs14))
  refine Spec.gen_step (gDivLoop_spec ρ₀ nc.1 hnc2 17 ns.1 [zr, zr, zr, zr, zr] hns2 rfl (by norm_num))
    (fun vs hv => ⟨hns1.mono (by ext_tac), hz1.mono hv, hnc1.mono hv,
      by rw [lval_mono hns1 (by ext_tac), lval_mono hnc1 hv, hns3, hnc3]; omega,
      by rw [lval_mono hnc1 hv, hnc3]; exact hD2, by rw [lval_mono hz1 hv, hz2]; norm_num⟩)
    fun q vs15 e15 ⟨hq1, hq1l, hq2, hq2l, hqv⟩ => ?_
  rw [lval_mono hnc1 e15, lval_mono hns1 (by ext_tac), lval_mono hz1 e15, hz2, hns3, hnc3] at hqv
  have hQv : lval vs15 q.2 = tQuo (tNm S.1) (tNm C.1) := by
    have := congrArg Prod.snd hqv; simpa [tQuo, tN] using this
  obtain ⟨-, -, hQ1, hQ2⟩ := tQuo_spec hA1 hA2 hD1 hD2
  set Q := tQuo (tNm S.1) (tNm C.1)
  -- the sign
  refine Spec.emit_step (w := if (S.2 ^^ C.2) then 1 else 0)
    (fun vs hv => by rw [sem_xor (hks.mono (by ext_tac)) (hkcs.mono (by ext_tac)), sgn_word_xor])
    fun s1 vs16 e16 hs1 => ?_
  refine Spec.emit_step (w := if ((S.2 ^^ C.2) ^^ decide (X.toNat / 2 ^ 63 = 1)) then 1 else 0)
    (fun vs hv => by rw [sem_xor (hs1.mono hv) (hsx.mono (by ext_tac)), sign_xor])
    fun sg vs17 e17 hsg => ?_
  -- the output
  have hzl : Limbs vs17 [zr] := Limbs.of_has (hzr.mono (by ext_tac)) (by decide)
  have hzl2 : Limbs vs17 [zr, zr] := fun ix hix => hzl ix (by simp at hix ⊢; exact hix)
  have hNl : Limbs vs17 ([zr, zr] ++ q.2 ++ [zr]) := (hzl2.append (hq2.mono (by ext_tac))).append hzl
  have hzv : ∀ vs, Ext vs12 vs → lval vs [zr] = 0 ∧ lval vs [zr, zr] = 0 := fun vs hv => by
    simp only [lval, (hzr.mono hv).2]; exact ⟨rfl, rfl⟩
  have hNv : lval vs17 ([zr, zr] ++ q.2 ++ [zr]) = Q * 2 ^ 64 := by
    rw [lval_append, lval_append, (hzv vs17 (by ext_tac)).1, (hzv vs17 (by ext_tac)).2,
      lval_mono hq2 (by ext_tac), hQv]
    simp only [List.length_cons, List.length_nil, mul_zero, add_zero, zero_add]; ring
  have hN1 : 2 ^ 162 ≤ Q * 2 ^ 64 := by
    calc 2 ^ 162 ≤ 2 ^ 134 * 2 ^ 64 := by norm_num
      _ ≤ Q * 2 ^ 64 := Nat.mul_le_mul_right _ hQ1
  have hN2 : Q * 2 ^ 64 < 2 ^ 225 := by
    calc Q * 2 ^ 64 < 2 ^ 136 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hQ2 (by positivity)
      _ ≤ 2 ^ 225 := by norm_num
  set sb := (S.2 ^^ C.2) ^^ decide (X.toNat / 2 ^ 63 = 1)
  refine Spec.gen_step (hout (Nl := [zr, zr] ++ q.2 ++ [zr]) (sg := sg) (sb := sb)
      (by simp [hq2l]) hN1 hN2)
    (fun vs hv => ⟨hNl.mono hv, by rw [lval_mono hNl hv, hNv], hsg.mono hv⟩)
    fun bits vs18 e18 hbits => ?_
  -- the exponent
  refine Spec.emit_step (w := 25) (fun _ _ => rfl) fun c25 vs19 e19 hc25 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tSh S.1 + 25))
    (fun vs hv => by rw [sem_add (hns4.mono (by ext_tac)) (hc25.mono hv), BitVec.ofNat_add]; rfl)
    fun e1w vs20 e20 he1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((tSh S.1 + 25) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (he1.mono hv), shl52 (by omega)]) fun e2w vs21 e21 he2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (f (Q * 2 ^ 64) sb + (tSh S.1 + 25) * 2 ^ 52))
    (fun vs hv => by rw [sem_add (hbits.mono (by ext_tac)) (he2.mono hv), BitVec.ofNat_add])
    fun b1 vs22 e22 hb1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tSh C.1 * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hnc4.mono (by ext_tac)), shl52 (by omega)]) fun e3w vs23 e23 he3 => ?_
  have hc64b : tSh C.1 * 2 ^ 52 ≤ f (Q * 2 ^ 64) sb + (tSh S.1 + 25) * 2 ^ 52 := by
    have : tSh C.1 * 2 ^ 52 ≤ (Q * 2 ^ 64).log2 * 2 ^ 52 := by
      apply Nat.mul_le_mul_right
      have := (Nat.le_log2 (by positivity)).2 hN1; omega
    exact le_trans this (le_trans (hfge _ _) (Nat.le_add_right _ _))
  refine Spec.last (Spec.emit (F := fun _ => True)
    (w := BitVec.ofNat 64 (f (Q * 2 ^ 64) sb + (tSh S.1 + 25) * 2 ^ 52 - tSh C.1 * 2 ^ 52))
    (fun _ _ _ => trivial)) (fun vs hv => ⟨?_, trivial⟩) fun o vs hv h => h.1
  rw [sem_sub (hb1.mono (by ext_tac)) (he3.mono hv), ofNat_sub64 hc64b]

/-- **The core of the accurate path of `mathri_tan_cr` as a word program** (`gTanQG_spec`,
rounding to nearest). -/
theorem gTanQ_spec (ρ₀ : Env Γ₀) (Bn : ℕ) {ax sx E F : ℕ} {A X : BitVec 64}
    (hAw : A.toNat = E * 2 ^ 52 + F) (hF : F < 2 ^ 52) (he : 844 ≤ E) (he' : E ≤ 2046)
    (hS1 : 2 ^ 162 ≤ (tanKers Bn E (F + 2 ^ 52)).1.1) (hS2 : (tanKers Bn E (F + 2 ^ 52)).1.1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (tanKers Bn E (F + 2 ^ 52)).2.1) (hC2 : (tanKers Bn E (F + 2 ^ 52)).2.1 < 2 ^ 225) :
    Spec ρ₀ (gTanQ Bn ax sx) (fun vs => Has vs ax A ∧ Has vs sx (X >>> 63))
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanCore (tanKers Bn E (F + 2 ^ 52)).1
        (tanKers Bn E (F + 2 ^ 52)).2 (decide (X.toNat / 2 ^ 63 = 1))))) :=
  gTanQG_spec ρ₀ (fun hl hlo hhi => gFixOut_spec ρ₀ hl hlo hhi) c64Bits_ge Bn hAw hF he he' hS1 hS2 hC1 hC2

/-- **The accurate path as a word program**: from the word `X` with exponent field `E` in
`[996, 2046]` and both kernel magnitudes in `[2^162, 2^225)`, `gAccT` computes `tanAccBits X`. -/
private theorem gAccT_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {xb : ℕ} {X : BitVec 64}
    (he : 996 ≤ X.toNat / 2 ^ 52 % 2048) (he' : X.toNat / 2 ^ 52 % 2048 ≤ 2046)
    (hS1 : 2 ^ 162 ≤ (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hS2 : (c64Acc (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225)
    (hC1 : 2 ^ 162 ≤ (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1)
    (hC2 : (c64AccC (X.toNat / 2 ^ 52 % 2048) (X.toNat % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225) :
    Spec ρ₀ (gAccT xb) (fun vs => Has vs xb X)
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanAccBits X.toNat))) := by
  unfold tanAccBits
  set E := X.toNat / 2 ^ 52 % 2048
  set F := X.toNat % 2 ^ 52
  generalize hSd : c64Acc E (F + 2 ^ 52) = S at hS1 hS2 ⊢
  generalize hCd : c64AccC E (F + 2 ^ 52) = C at hC1 hC2 ⊢
  have hK : tanKers c64Bn E (F + 2 ^ 52) = (S, C) := by rw [← hSd, ← hCd]; rfl
  unfold gAccT
  refine Spec.start fun vs0 hx => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := X &&& 0x7fffffffffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hc.mono hv)) fun ax vs2 e2 hax => ?_
  refine Spec.emit_step (w := X >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sx vs3 e3 hsx => ?_
  refine Spec.gen_step (gTanQ_spec ρ₀ c64Bn (ax := ax) (sx := sx) (E := E) (F := F) (X := X)
      (abs_word X) (Nat.mod_lt _ (by positivity)) (by omega) he'
      (by rw [hK]; exact hS1) (by rw [hK]; exact hS2) (by rw [hK]; exact hC1) (by rw [hK]; exact hC2))
    (fun vs hv => ⟨hax.mono (by ext_tac), hsx.mono hv⟩) fun b2 vs24 e24 hb2 => ?_
  rw [hK] at hb2
  -- the exception
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.tanHardX) (fun _ _ => rfl)
    fun hxw vs25 e25 hhx => ?_
  refine Spec.emit_step (w := (X &&& 0x7fffffffffffffff) ^^^ BitVec.ofNat 64 Mathri.TMD.tanHardX)
    (fun vs hv => sem_xor (hax.mono (by ext_tac)) (hhx.mono hv)) fun d vs26 e26 hd => ?_
  refine Spec.emit_step (w := (X >>> 63) <<< 63) (fun vs hv => sem_shl (hsx.mono (by ext_tac)) 63)
    fun s63 vs27 e27 hs63 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mathri.TMD.tanHardY) (fun _ _ => rfl)
    fun hyw vs28 e28 hhy => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (tanHardBits (decide (X.toNat / 2 ^ 63 = 1))))
    (fun vs hv => by rw [sem_or (hs63.mono (by ext_tac)) (hhy.mono hv), hard_word])
    fun hwd vs29 e29 hhw => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (w := BitVec.ofNat 64 (if X.toNat % 2 ^ 63 =
      Mathri.TMD.tanHardX then tanHardBits (decide (X.toNat / 2 ^ 63 = 1)) else
      tanCore S C (decide (X.toNat / 2 ^ 63 = 1)))) (fun _ _ _ => trivial))
    (fun vs hv => ⟨?_, trivial⟩) fun o vs hv h => h.1
  rw [sem_sel (hd.mono (by ext_tac)) (hb2.mono (by ext_tac)) (hhw.mono hv)]
  have hax' : (X &&& 0x7fffffffffffffff).toNat = X.toNat % 2 ^ 63 := by
    rw [show (0x7fffffffffffffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 63 - 1) from rfl,
      bv_and_mask _ _ (by norm_num)]
  by_cases hh : X.toNat % 2 ^ 63 = Mathri.TMD.tanHardX
  · have : (X &&& 0x7fffffffffffffff) ^^^ BitVec.ofNat 64 Mathri.TMD.tanHardX = 0 := by
      rw [xor_eq_zero64]; apply BitVec.eq_of_toNat_eq
      rw [hax', hh, BitVec.toNat_ofNat]; unfold Mathri.TMD.tanHardX; norm_num
    rw [this, ite_eq_left hh]; rfl
  · have : 0 < ((X &&& 0x7fffffffffffffff) ^^^ BitVec.ofNat 64 Mathri.TMD.tanHardX).toNat := by
      rw [Nat.pos_iff_ne_zero]; intro h0
      have h0' : (X &&& 0x7fffffffffffffff) ^^^ BitVec.ofNat 64 Mathri.TMD.tanHardX = 0 :=
        BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [xor_eq_zero64] at h0'
      apply hh; rw [← hax', h0', BitVec.toNat_ofNat]; unfold Mathri.TMD.tanHardX; norm_num
    rw [ite_eq_left this, ite_eq_right hh]

/-- The kernels' magnitudes on a finite `x` with `|x| ≥ 2^-27`. -/
theorem tanAcc_bounds {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    996 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 2046 ∧
      2 ^ 162 ≤ (c64Acc (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52)).1 ∧
      (c64Acc (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225 ∧
      2 ^ 162 ≤ (c64AccC (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52)).1 ∧
      (c64AccC (ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048)
        (ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52)).1 < 2 ^ 225 := by
  obtain ⟨hE1, hE2, hX, -⟩ := acc_word_input hx hlo
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by
    have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 52 by positivity); omega
  have hsl : 1 / 2 ^ 61 ≤ |Real.sin (|val x|)| := by
    have := sin_lower27 hx hlo
    rcases abs_choice (val x) with h | h <;> rw [h]
    · exact this
    · rw [Real.sin_neg, abs_neg]; exact this
  have hcl : 1 / 2 ^ 61 ≤ |Real.cos (|val x|)| := by
    rw [Real.cos_abs]; exact d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
  obtain ⟨hS1, hS2⟩ := acc_N_bounds hsl (Real.abs_sin_le_one _) (c64Acc_spec hm hX hsl)
  obtain ⟨hC1, hC2⟩ := acc_N_bounds hcl (Real.abs_cos_le_one _) (c64AccC_spec hm hX hcl)
  exact ⟨hE1, hE2, hS1, hS2, hC1, hC2⟩

/-- The accurate path on the input word `inp 0`. -/
def gAccTX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAccT x

/-- The accurate path as MathriIR, on the word on top of the context. -/
def accIRT (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccTX 0).1 (gAccTX 0).2

/-- **The accurate path in MathriIR is `RN(tan x)`** (axiom `Mathri.TMD.tan_tmd`): with the word of
a finite `x`, `|x| ≥ 2^-27`, on top of the context. -/
private theorem accIRT_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 ((accIRT Γ).evalP pool ρ) ∧
      val ((accIRT Γ).evalP pool ρ) = Model.roundAt fmt (Real.tan (val x)) := by
  set X := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hX : X.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  obtain ⟨he, he', hS1, hS2, hC1, hC2⟩ := tanAcc_bounds hx hlo
  obtain ⟨hlt, hfin, hval⟩ := tanAcc_word hx hlo
  rw [← hX] at he he' hS1 hS2 hC1 hC2 hlt hfin hval
  have hS : Spec ρ gAccTX (fun vs => vs = [])
      (fun o vs => Has vs o (BitVec.ofNat 64 (tanAccBits X.toNat))) := by
    unfold gAccTX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := X) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gAccT_spec ρ he he' hS1 hS2 hC1 hC2) (fun vs hv => hxb.mono hv)
      fun _ _ _ h => h
  unfold accIRT
  generalize hG : gAccTX 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (fun r => Fin64 r ∧ val r = Model.roundAt fmt (Real.tan (val x)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨hfin, hval⟩

set_option compiler.extract_closed false in
/-- The accurate path as the C function `c64_tan_accurate`, on the word on top of the context. -/
def accCallT (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "c64_tan_accurate" .cold (accIRT [.u64]) (.tcons (v# 0) .tnil) (params := ["ux"])

/-- **The accurate path is `RN(tan x)`** (axiom `Mathri.TMD.tan_tmd`): with the word of a finite
`x`, `|x| ≥ 2^-27`, on top of the context. -/
theorem accCallT_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    Fin64 ((accCallT Γ).evalP pool ρ) ∧
      val ((accCallT Γ).evalP pool ρ) = Model.roundAt fmt (Real.tan (val x)) := by
  cases ρ with
  | cons w ρ =>
      rw [word_cons_zero] at hw
      rw [accCallT, call_top]
      exact accIRT_eval pool _ ((word_cons_zero .nil w).trans hw) hx hlo

end Mathri.Tan
