/-
The start of the binary64 `asinh_cr`'s accurate path as a straight-line word program: from the word
`w` of `x`, the sign, `2·ea`, `A = asA w` (6 limbs), `P2 = asP2 w` and `W = A² + P2` (12 limbs)
(`gAsW`), then `V = 2·A·(A + S) + P2` with `S = asSqrt D W` (`gAsV`).

`A` is `atan`'s `M·2^(E' - 885)` (`Mathri.Atan.gA`) on `E' = min(E, 1023) - 2`; `P2` is `2^s` in
12 limbs, `s = 376 - 2·ea`, or `s = 384` (which leaves `0`) for `2·ea > 376`.
-/
module

import Mathri.Asinh.F64.CR.LinSqrt
public import Mathri.Asinh.F64.CR.AccWord
public import Mathri.Atan.F64.CR.LinDec
import Mathri.Atan.F64.CR.LinTheta

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.IR.Lin Mathri.Atan

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The sign, `2·ea`, `A`, `P2` and `W` from the word `xb` of `x`. -/
def gAsW (c : ℕ × ℕ × ℕ) (xb : ℕ) : Gen (ℕ × ℕ × List ℕ × List ℕ × List ℕ) := do
  let d ⇐ Gen.noted "Decode x, then A = M*2^(E' - 885) for E' = min(E, 1023) - 2, M the mantissa"
      (gDec c xb)
  let c1023 ⇐ Gen.emit (.const (ow 1023))
  let lt ⇐ Gen.emit (.ltu d.2.1 c1023)
  let Em ⇐ Gen.emit (.sel lt d.2.1 c1023)
  let ea ⇐ Gen.emit (.sub d.2.1 Em)
  let c2 ⇐ Gen.emit (.const (ow 2))
  let Ep ⇐ Gen.emit (.sub Em c2)
  let A ⇐ gA c Ep d.2.2.2.1
  let ea2 ⇐ Gen.noted "\nea = max(E - 1023, 0) scales large x down; P2 = 2^(376 - 2*ea), and 0 \
      when\nea > 188 (a shift by 384 leaves nothing in 12 limbs)"
      (Gen.emit (.add ea ea))
  let c376 ⇐ Gen.emit (.const (ow 376))
  let c384 ⇐ Gen.emit (.const (ow 384))
  let big ⇐ Gen.emit (.ltu c376 ea2)
  let s0 ⇐ Gen.emit (.sub c376 ea2)
  let s ⇐ Gen.emit (.sel big c384 s0)
  let P2 ⇐ gPow2 c s 12
  let AA ⇐ Gen.noted "\nW = A^2 + P2" (mulLimbs c.1 A A)
  let Wp ⇐ gAdd c AA P2
  return (d.2.2.2.2, ea2, A, P2, Wp.take 12)

/-- `P2` from `2^s`. -/
theorem asP2_eq (w : ℕ) :
    2 ^ (if 376 < 2 * asEa w then 384 else 376 - 2 * asEa w) % 2 ^ (32 * 12) = asP2 w := by
  unfold asP2
  split_ifs with h1 h2 h2
  · omega
  · norm_num
  · exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · omega

theorem gAsW_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {xb w : ℕ} (hw : w < 2 ^ 64) (hE : 997 ≤ arcE w) :
    Spec ρ₀ (gAsW c xb) (fun vs => Cst vs c ∧ Has vs xb (ow w))
      (fun o vs => Has vs o.1 (if arcS w then 1 else 0) ∧ Has vs o.2.1 (ow (2 * asEa w)) ∧
        LV vs o.2.2.1 6 (asA w) ∧ LV vs o.2.2.2.1 12 (asP2 w) ∧
        LV vs o.2.2.2.2 12 (asA w * asA w + asP2 w)) := by
  unfold gAsW
  refine Spec.start fun vs0 ⟨hc, hx⟩ => ?_
  have hE11 := arcE_lt w
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono hv⟩)
    fun d vs1 e1 ⟨_, hEw, _, hm, hsg⟩ => ?_
  refine Spec.emit_step (w := ow 1023) (fun _ _ => rfl) fun c1023 vs2 e2 hc1023 => ?_
  refine Spec.emit_step (w := ow (if arcE w < 1023 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hEw.mono (by ext_tac)) (hc1023.mono hv), ow_toNat (by omega), ow_toNat (by norm_num)]
      split_ifs <;> rfl) fun lt vs3 e3 hlt => ?_
  refine Spec.emit_step (w := ow (min (arcE w) 1023))
    (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (hEw.mono (by ext_tac)) (hc1023.mono (by ext_tac))]
      by_cases h : arcE w < 1023
      · rw [Mathri.IR.Lin.ite_t h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_t (by norm_num : (0 : ℕ) < 1), min_eq_left h.le]
      · rw [Mathri.IR.Lin.ite_f h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_f (by norm_num : ¬ (0 : ℕ) < 0), min_eq_right (by omega)])
    fun Em vs4 e4 hEm => ?_
  refine Spec.emit_step (w := ow (asEa w))
    (fun vs hv => by
      rw [sem_sub (hEw.mono (by ext_tac)) (hEm.mono hv), ow_sub (min_le_left _ _) (by omega)]; rfl)
    fun ea vs5 e5 hea => ?_
  refine Spec.emit_step (w := ow 2) (fun _ _ => rfl) fun c2 vs6 e6 hc2 => ?_
  refine Spec.emit_step (w := ow (min (arcE w) 1023 - 2))
    (fun vs hv => by
      rw [sem_sub (hEm.mono (by ext_tac)) (hc2.mono hv), ow_sub (by omega) (by omega)])
    fun Ep vs7 e7 hEp => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (Ev := min (arcE w) 1023 - 2) (Mv := arcM w) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hEp.mono hv, hm.mono (by ext_tac)⟩) fun A vs8 e8 hA => ?_
  obtain ⟨hA0, hA1, -, -⟩ := asA_facts w hE
  have hAv : arcM w * (2 ^ (min (arcE w) 1023 - 2 - 885) % 2 ^ (32 * 6)) % 2 ^ (32 * 6) = asA w := by
    have e : min (arcE w) 1023 - 2 - 885 = min (arcE w) 1023 - 887 := by omega
    rw [e]
    exact gA_val (by have : asA w = arcM w * 2 ^ (min (arcE w) 1023 - 887) := rfl; omega)
      (by unfold arcM; omega)
  rw [hAv] at hA
  have hea2 : 2 * asEa w < 2 ^ 63 := by unfold asEa; omega
  refine Spec.emit_step (w := ow (2 * asEa w))
    (fun vs hv => by rw [sem_add (hea.mono (by ext_tac)) (hea.mono (by ext_tac)), ow_add, two_mul])
    fun ea2 vs9 e9 hea2w => ?_
  refine Spec.emit_step (w := ow 376) (fun _ _ => rfl) fun c376 vs10 e10 hc376 => ?_
  refine Spec.emit_step (w := ow 384) (fun _ _ => rfl) fun c384 vs11 e11 hc384 => ?_
  refine Spec.emit_step (w := ow (if 376 < 2 * asEa w then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc376.mono (by ext_tac)) (hea2w.mono (by ext_tac)), ow_toNat (by norm_num),
        ow_toNat (by omega)]
      split_ifs <;> rfl) fun big vs12 e12 hbig => ?_
  refine Spec.emit_step (w := ow 376 - ow (2 * asEa w))
    (fun vs hv => by rw [sem_sub (hc376.mono (by ext_tac)) (hea2w.mono (by ext_tac))])
    fun s0 vs13 e13 hs0 => ?_
  set S := if 376 < 2 * asEa w then 384 else 376 - 2 * asEa w with hSd
  refine Spec.emit_step (w := ow S)
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (hc384.mono (by ext_tac)) (hs0.mono hv)]
      by_cases h : 376 < 2 * asEa w
      · rw [Mathri.IR.Lin.ite_t h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_t (by norm_num : (0 : ℕ) < 1), hSd, Mathri.IR.Lin.ite_t h]
      · rw [Mathri.IR.Lin.ite_f h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_f (by norm_num : ¬ (0 : ℕ) < 0), hSd, Mathri.IR.Lin.ite_f h,
          ow_sub (by omega) (by norm_num)])
    fun s vs14 e14 hs => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := S) (by rw [hSd]; split_ifs <;> omega) 12
      (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P2 vs15 e15 hP2 => ?_
  rw [hSd, asP2_eq] at hP2
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA.mono (by ext_tac), hA.mono (by ext_tac)⟩)
    fun AA vs16 e16 hAA => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAA.mono hv, hP2.mono (by ext_tac)⟩) fun Wp vs17 e17 hWp => ?_
  have hW : asA w * asA w + asP2 w < 2 ^ (32 * 12) := by
    have h1 := Nat.mul_lt_mul'' hA1 hA1
    have h2 : asP2 w ≤ 2 ^ 376 := by unfold asP2; split_ifs <;> [exact Nat.pow_le_pow_right (by norm_num) (by omega); omega]
    rw [← pow_add] at h1; norm_num at h1 ⊢; omega
  refine Spec.ret fun vs hv => ⟨hsg.mono (by ext_tac), hea2w.mono (by ext_tac), hA.mono (by ext_tac),
    hP2.mono (by ext_tac), (hWp.mono hv).take 12 (by norm_num) hW⟩

end Mathri.Asinh
