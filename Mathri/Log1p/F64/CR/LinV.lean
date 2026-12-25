/-
`V` of the binary64 `log1p_cr`'s accurate path as a straight-line word program (`gLpV`): from the
word of `E` and the 2 limbs of `M`, the word of `K = lpK w` and the 12 limbs of `V = lpV w`:
`min(E, 1024)` and `K` by a select, `P = 2^(376 - K)` by `gPow2` (at `2^384`, `0` in 12 limbs, for
`K > 376`), and `V = P + M·2^(min(E, 1024) - 699)`.
-/
module

public import Mathri.Log1p.F64.CR.Acc
public import Mathri.IR.LinLong
import Mathri.Atan.F64.CR.LinDec

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.IR.Lin Mathri.Atan

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `K` and `V` from the word of `E` and the 2 limbs of `M`. -/
def gLpV (c : ℕ × ℕ × ℕ) (E : ℕ) (m : List ℕ) : Gen (ℕ × List ℕ) := do
  let c1024 ⇐ Gen.noted "K = max(E - 1024, 0), mE = min(E, 1024)."
      (Gen.emit (.const (ow 1024)))
  let lt ⇐ Gen.emit (.ltu E c1024)
  let mE ⇐ Gen.emit (.sel lt E c1024)
  let K ⇐ Gen.emit (.sub E mE)
  let c377 ⇐ Gen.noted "P0 = 2^(376 - K), the 1 of 1 + x at this scale;"
      <| Gen.noted "for K > 376 the shift 384 makes it 0 in 12 limbs."
      (Gen.emit (.const (ow 377)))
  let sm ⇐ Gen.emit (.ltu K c377)
  let c376 ⇐ Gen.emit (.const (ow 376))
  let e1 ⇐ Gen.emit (.sub c376 K)
  let c384 ⇐ Gen.emit (.const (ow 384))
  let eP ⇐ Gen.emit (.sel sm e1 c384)
  let P0 ⇐ gPow2 c eP 12
  let c699 ⇐ Gen.noted "V = P0 + M * 2^(mE - 699) = (1 + x) * 2^(376 - K), rounded down."
      (Gen.emit (.const (ow 699)))
  let em ⇐ Gen.emit (.sub mE c699)
  let Pm ⇐ gPow2 c em 11
  let MP ⇐ mulLimbs c.1 m Pm
  let V ⇐ gAdd c P0 (MP.take 12)
  return (K, V.take 12)

theorem gLpV_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {E : ℕ} {m : List ℕ} {w : ℕ}
    (hE0 : 997 ≤ arcE w) (hE1 : arcE w ≤ 2046) :
    Spec ρ₀ (gLpV c E m) (fun vs => Cst vs c ∧ Has vs E (ow (arcE w)) ∧ LV vs m 2 (arcM w))
      (fun o vs => Has vs o.1 (ow (lpK w)) ∧ LV vs o.2 12 (lpV w)) := by
  have hM2 : arcM w < 2 ^ 53 := arcM_lt w
  have hKd : lpK w = arcE w - min (arcE w) 1024 := rfl
  unfold gLpV
  refine Spec.start fun vs0 ⟨hc, hE, hm⟩ => ?_
  refine Spec.emit_step (w := ow 1024) (fun _ _ => rfl) fun c1024 vs1 e1 hc1024 => ?_
  refine Spec.emit_step (w := ow (if arcE w < 1024 then 1 else 0)) (fun vs hv => by
      rw [sem_ltu (hE.mono (by ext_tac)) (hc1024.mono hv), ow_toNat (by omega),
        ow_toNat (by norm_num)]
      split_ifs <;> rfl) fun lt vs2 e2 hlt => ?_
  refine Spec.emit_step (w := ow (min (arcE w) 1024)) (fun vs hv => by
      rw [sem_sel (hlt.mono hv) (hE.mono (by ext_tac)) (hc1024.mono (by ext_tac))]
      by_cases h : arcE w < 1024
      · rw [Mathri.IR.Lin.ite_t h, ow_toNat (by norm_num),
          Mathri.IR.Lin.ite_t (by norm_num : (0 : ℕ) < 1), min_eq_left h.le]
      · rw [Mathri.IR.Lin.ite_f h, ow_toNat (by norm_num),
          Mathri.IR.Lin.ite_f (by norm_num : ¬ (0 : ℕ) < 0), min_eq_right (by omega)])
    fun mE vs3 e3 hmE => ?_
  refine Spec.emit_step (w := ow (lpK w)) (fun vs hv => by
      rw [sem_sub (hE.mono (by ext_tac)) (hmE.mono hv), ow_sub (by omega) (by omega), hKd])
    fun K vs4 e4 hK => ?_
  refine Spec.emit_step (w := ow 377) (fun _ _ => rfl) fun c377 vs5 e5 hc377 => ?_
  refine Spec.emit_step (w := ow (if lpK w < 377 then 1 else 0)) (fun vs hv => by
      rw [sem_ltu (hK.mono (by ext_tac)) (hc377.mono hv), ow_toNat (by omega),
        ow_toNat (by norm_num)]
      split_ifs <;> rfl) fun sm vs6 e6 hsm => ?_
  refine Spec.emit_step (w := ow 376) (fun _ _ => rfl) fun c376 vs7 e7 hc376 => ?_
  refine Spec.emit_step (w := ow 376 - ow (lpK w))
    (fun vs hv => by rw [sem_sub (hc376.mono hv) (hK.mono (by ext_tac))]) fun e1 vs8 e8 he1 => ?_
  refine Spec.emit_step (w := ow 384) (fun _ _ => rfl) fun c384 vs9 e9 hc384 => ?_
  set SP := if lpK w ≤ 376 then 376 - lpK w else 384 with hSPd
  refine Spec.emit_step (w := ow SP) (fun vs hv => by
      rw [sem_sel (hsm.mono (by ext_tac)) (he1.mono (by ext_tac)) (hc384.mono hv)]
      by_cases h : lpK w < 377
      · rw [Mathri.IR.Lin.ite_t h, ow_toNat (by norm_num),
          Mathri.IR.Lin.ite_t (by norm_num : (0 : ℕ) < 1), ow_sub (by omega) (by norm_num), hSPd,
          ite_eq_left_of_eq_true _ _ (eq_true (show lpK w ≤ 376 by omega))]
      · rw [Mathri.IR.Lin.ite_f h, ow_toNat (by norm_num),
          Mathri.IR.Lin.ite_f (by norm_num : ¬ (0 : ℕ) < 0), hSPd, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ lpK w ≤ 376 by omega))])
    fun eP vs10 e10 heP => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := SP) (by rw [hSPd]; split_ifs <;> omega) 12
      (by norm_num)) (fun vs hv => ⟨hc.mono (by ext_tac), heP.mono hv⟩) fun P0 vs11 e11 hP0 => ?_
  have hP : 2 ^ SP % 2 ^ (32 * 12) = lpP w := by
    unfold lpP; rw [hSPd]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · exact Nat.mod_self _
  rw [hP] at hP0
  refine Spec.emit_step (w := ow 699) (fun _ _ => rfl) fun c699 vs12 e12 hc699 => ?_
  refine Spec.emit_step (w := ow (min (arcE w) 1024 - 699)) (fun vs hv => by
      rw [sem_sub (hmE.mono (by ext_tac)) (hc699.mono hv), ow_sub (by omega) (by omega)])
    fun em vs13 e13 hem => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := min (arcE w) 1024 - 699) (by omega) 11
      (by norm_num)) (fun vs hv => ⟨hc.mono (by ext_tac), hem.mono hv⟩) fun Pm vs14 e14 hPm => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hPm
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono (by ext_tac), hPm.mono hv⟩) fun MP vs15 e15 hMP => ?_
  have hMPb : arcM w * 2 ^ (min (arcE w) 1024 - 699) < 2 ^ 378 :=
    calc arcM w * 2 ^ (min (arcE w) 1024 - 699) < 2 ^ 53 * 2 ^ 325 :=
          Nat.mul_lt_mul_of_lt_of_le hM2 (Nat.pow_le_pow_right (by norm_num) (by omega))
            (by positivity)
      _ = 2 ^ 378 := by norm_num
  have hMP12 := hMP.take 12 (by norm_num) (lt_of_lt_of_le hMPb (by norm_num))
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP0.mono (by ext_tac), hMP12.mono hv⟩) fun V vs16 e16 hV => ?_
  have hVd : lpP w + arcM w * 2 ^ (min (arcE w) 1024 - 699) = lpV w := rfl
  have hPb : lpP w ≤ 2 ^ 376 := by
    unfold lpP; split_ifs
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · exact Nat.zero_le _
  refine Spec.ret fun vs hv => ⟨hK.mono (by ext_tac), (hV.mono hv).take 12 (by norm_num) ?_ |>.eq hVd⟩
  omega

end Mathri.Log1p
