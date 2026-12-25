/-
The reduction of the accurate path of the correctly rounded binary64 `exp` as a straight-line word
program (`Mathri.IR.Lin`), proved to compute the Nat model `Mathri.Exp.ae64Red`.

From the word of `x` it computes `A = m·2^(E-967)` as the product of the two limbs of `m` and the
three limbs of `2^(E-967)` (`Mathri.Exp2.powTab`), then `A·I` in 10 limbs, `P = ⌊A·I/2^128⌋` by
dropping 4 of them, and `Y = 2^139 + P` or `2^139 - 2 - P` in 5 limbs (`gRedEY`).
-/
module

public import Mathri.Exp2.F64.CR.LinRed
public import Mathri.Exp.F64.CR.AccRed
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.IR.Lin Mathri.Exp2

variable {Γ₀ : List Ty}

/-- `P < 3·2^137` when `I < 3·2^147`: then `2^139 - 2 - P` is no truncated subtraction. -/
private theorem redE_P_lt {w I : ℕ} (hE' : w / 2 ^ 52 % 2048 ≤ 1032) (hI : I < 3 * 2 ^ 147) :
    (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 967) * I / 2 ^ 128 < 3 * 2 ^ 137 := by
  have h1 : 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53 := by
    have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  have h2 : 2 ^ (w / 2 ^ 52 % 2048 - 967) ≤ 2 ^ 65 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 967) < 2 ^ 118 :=
    calc _ < 2 ^ 53 * 2 ^ 65 := Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ 118 := by norm_num
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc _ < 2 ^ 118 * (3 * 2 ^ 147) := Nat.mul_lt_mul'' hA hI
    _ = 3 * 2 ^ 137 * 2 ^ 128 := by norm_num

/-- `Y`, from the word `xb` of `x`: 5 limbs. -/
def gRedEY (I xb : ℕ) : Gen (List ℕ) := do
  let mask ⇐ Gen.noted "Reduction of the accurate path: Y = (x/log2 + 2048) * 2^128, from below."
      (Gen.noted "m = hi:lo, the 53-bit significand of x." (Gen.emit (.const 0xffffffff)))
  let one ⇐ Gen.emit (.const 1)
  let lo ⇐ Gen.emit (.and xb mask)
  let h0 ⇐ Gen.emit (.shr xb 32)
  let cm ⇐ Gen.emit (.const 0xfffff)
  let h1 ⇐ Gen.emit (.and h0 cm)
  let cb ⇐ Gen.emit (.const 0x100000)
  let hi ⇐ Gen.emit (.add h1 cb)
  let e0 ⇐ Gen.noted "\ns = exponent field - 967."
      (Gen.emit (.shr xb 52))
  let c7ff ⇐ Gen.emit (.const 0x7ff)
  let e ⇐ Gen.emit (.and e0 c7ff)
  let c967 ⇐ Gen.emit (.const 967)
  let s ⇐ Gen.emit (.sub e c967)
  let b ⇐ Gen.emit (.shl s 2)
  let T ⇐ Gen.noted "A = m * 2^s, with 2^s read from a table of powers of two."
      (tabLimbs "" powTab b 0 3)
  let A ⇐ mulLimbs mask [lo, hi] T
  let Ic ⇐ Gen.noted "Q = A * I, where I is about 2^148/log 2."
      (constLimbs I 5)
  let Q ⇐ mulLimbs mask A Ic
  let P := (Q.drop 4).take 5
  let h139 ⇐ Gen.noted "\nP = floor(Q / 2^128). Y = 2^139 + P for x > 0,"
      (Gen.noted "and 2^139 - 2 - P for x < 0; select by the sign bit." (constLimbs (2 ^ 139) 5))
  let pl ⇐ addRow mask none h139 P
  let h139m ⇐ constLimbs (2 ^ 139 - 2) 5
  let mi ⇐ subLimbs mask one h139m P
  let sg ⇐ Gen.emit (.shr xb 63)
  selLimbs sg (mi.take 5) (pl.take 5)

theorem gRedEY_spec (ρ₀ : Env Γ₀) {I xb : ℕ} {W : BitVec 64} (hI : AE64Inst I)
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1032) :
    Spec ρ₀ (gRedEY I xb) (fun vs => Has vs xb W)
      (fun Y vs => Limbs vs Y ∧ Y.length = 5 ∧ lval vs Y = ae64Red I W.toNat) := by
  have hI := hI.lt
  unfold gRedEY
  refine Spec.start fun vs0 hx => ?_
  set E := W.toNat / 2 ^ 52 % 2048 with hEdef
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs2 e2 hone => ?_
  refine Spec.emit_step (w := W &&& 0xffffffff)
    (fun vs hv => sem_and (hx.mono (by ext_tac)) (hmask.mono (by ext_tac))) fun lo vs3 e3 hlo => ?_
  refine Spec.emit_step (w := W >>> 32) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 32)
    fun h0 vs4 e4 hh0 => ?_
  refine Spec.emit_step (w := 0xfffff) (fun _ _ => rfl) fun cm vs5 e5 hcm => ?_
  refine Spec.emit_step (w := (W >>> 32) &&& 0xfffff)
    (fun vs hv => sem_and (hh0.mono (by ext_tac)) (hcm.mono (by ext_tac))) fun h1 vs6 e6 hh1 => ?_
  refine Spec.emit_step (w := 0x100000) (fun _ _ => rfl) fun cb vs7 e7 hcb => ?_
  refine Spec.emit_step (w := ((W >>> 32) &&& 0xfffff) + 0x100000)
    (fun vs hv => sem_add (hh1.mono (by ext_tac)) (hcb.mono (by ext_tac))) fun hi vs8 e8 hhi => ?_
  refine Spec.emit_step (w := W >>> 52) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 52)
    fun e0 vs9 e9 he0 => ?_
  refine Spec.emit_step (w := 0x7ff) (fun _ _ => rfl) fun c7ff vs10 e10 hc7ff => ?_
  refine Spec.emit_step (w := (W >>> 52) &&& 0x7ff)
    (fun vs hv => sem_and (he0.mono (by ext_tac)) (hc7ff.mono (by ext_tac))) fun e vs11 e11 he => ?_
  refine Spec.emit_step (w := 967) (fun _ _ => rfl) fun c967 vs12 e12 hc967 => ?_
  refine Spec.emit_step (w := ((W >>> 52) &&& 0x7ff) - 967)
    (fun vs hv => sem_sub (he.mono (by ext_tac)) (hc967.mono (by ext_tac))) fun s vs13 e13 hs => ?_
  refine Spec.emit_step (w := (((W >>> 52) &&& 0x7ff) - 967) <<< 2)
    (fun vs hv => sem_shl (hs.mono (by ext_tac)) 2) fun b vs14 e14 hb => ?_
  -- the exponent and the table index
  have vE : ((W >>> 52) &&& 0x7ff).toNat = E := by
    rw [show (0x7ff : BitVec 64) = BitVec.ofNat 64 (2 ^ 11 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      bv_shr, hEdef]; norm_num
  have vS : (((W >>> 52) &&& 0x7ff) - 967).toNat = E - 967 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vE]; exact le_trans (by norm_num) hE), vE]; rfl
  have vB : ((((W >>> 52) &&& 0x7ff) - 967) <<< 2).toNat = 4 * (E - 967) := by
    rw [bv_shl (by rw [vS]; omega), vS]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := powTab) (base := b)
    (b := (((W >>> 52) &&& 0x7ff) - 967) <<< 2) powTab_lt 0 3 (by rw [vB, powTab_length]; omega)
    (by rw [powTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun T vs15 e15 ⟨hT1, hT2, hT3⟩ => ?_
  rw [vB, Nat.add_zero, powTab_val (by omega), Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    at hT3
  -- `m` in two limbs
  have vL : (W &&& 0xffffffff).toNat = W.toNat % 2 ^ 32 := bv_and_mask W 32 (by norm_num)
  have vH : (((W >>> 32) &&& 0xfffff) + 0x100000).toNat = W.toNat / 2 ^ 32 % 2 ^ 20 + 2 ^ 20 := by
    rw [BitVec.toNat_add, show (0xfffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 20 - 1) from rfl,
      bv_and_mask _ _ (by norm_num), bv_shr, show (0x100000 : BitVec 64).toNat = 2 ^ 20 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hlohi : Limbs vs15 [lo, hi] := by
    intro ix hix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl
    · exact ⟨(hlo.mono (by ext_tac)).1, by rw [(hlo.mono (by ext_tac)).2, vL]; omega⟩
    · exact ⟨(hhi.mono (by ext_tac)).1, by rw [(hhi.mono (by ext_tac)).2, vH]; omega⟩
  have vm : lval vs15 [lo, hi] = 2 ^ 52 + W.toNat % 2 ^ 52 := by
    simp only [lval]
    rw [(hlo.mono (by ext_tac)).2, (hhi.mono (by ext_tac)).2, vL, vH, ← mant_limbs]; ring
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [lo, hi] T (by simp [hT2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hlohi.mono hv, Limbs.mono hT1 (by ext_tac)⟩)
    fun A vs16 e16 ⟨hA1, hA2, hA3⟩ => ?_
  rw [lval_mono hlohi e16, vm, lval_mono hT1 (by ext_tac), hT3] at hA3
  simp only [List.length_cons, List.length_nil, hT2] at hA2
  set AV := (2 ^ 52 + W.toNat % 2 ^ 52) * 2 ^ (E - 967) with hAV
  refine Spec.gen_step (constLimbs_spec ρ₀ I 5) (fun _ _ => trivial)
    fun Ic vs17 e17 ⟨hI1, hI2, hI3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by omega)] at hI3
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) A Ic (by rw [hA2, hI2]; norm_num))
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono hA1 (by ext_tac), Limbs.mono hI1 hv⟩)
    fun Q vs18 e18 ⟨hQ1, hQ2, hQ3⟩ => ?_
  rw [lval_mono hA1 (by ext_tac), hA3, lval_mono hI1 e18, hI3] at hQ3
  rw [hA2, hI2] at hQ2
  -- `P = ⌊A·I/2^128⌋`
  set PV := AV * I / 2 ^ 128 with hPV
  have hPlt : PV < 3 * 2 ^ 137 := redE_P_lt (w := W.toNat) hE' hI
  have hP1 : Limbs vs18 ((Q.drop 4).take 5) := Limbs.take (Limbs.drop hQ1 4) 5
  have hP2 : ((Q.drop 4).take 5).length = 5 := by simp [hQ2]
  have hP3 : lval vs18 ((Q.drop 4).take 5) = PV := by
    rw [lval_take (Limbs.drop hQ1 4), lval_drop hQ1, hQ3]
    exact Nat.mod_eq_of_lt (by norm_num at hPlt ⊢; omega)
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 139) 5) (fun _ _ => trivial)
    fun h139 vs19 e19 ⟨hc1, hc2, hc3⟩ => ?_
  norm_num only at hc3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) h139 ((Q.drop 4).take 5)
    (by rw [hc2, hP2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hc1 hv, Limbs.mono hP1 (by ext_tac)⟩)
    fun pl vs20 e20 ⟨hpl1, hpl2, hpl3⟩ => ?_
  rw [lval_mono hc1 e20, hc3, lval_mono hP1 (by ext_tac), hP3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hpl3
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 139 - 2) 5) (fun _ _ => trivial)
    fun h139m vs21 e21 ⟨hd1, hd2, hd3⟩ => ?_
  norm_num only at hd3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) h139m ((Q.drop 4).take 5)
    (by rw [hd2, hP2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hd1 hv,
      Limbs.mono hP1 (by ext_tac)⟩)
    fun mi vs22 e22 ⟨hmi1, hmi2, hmi3⟩ => ?_
  rw [lval_mono hd1 e22, hd3, lval_mono hP1 (by ext_tac), hP3, hd2] at hmi3
  refine Spec.emit_step (w := W >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sg vs23 e23 hsg => ?_
  refine Spec.last (selLimbs_spec ρ₀ (c := sg) (w := W >>> 63) (mi.take 5) (pl.take 5)
    (by simp [hmi2, hpl2, hc2, hd2]))
    (fun vs hv => ⟨hsg.mono hv, Limbs.mono (Limbs.take hmi1 5) (by ext_tac),
      Limbs.mono (Limbs.take hpl1 5) (by ext_tac)⟩)
    fun Y vs hv ⟨hY1, hY2, hY3⟩ => ?_
  simp only [List.length_take, hmi2, hd2] at hY2
  refine ⟨hY1, by rw [hY2]; rfl, ?_⟩
  have hW63 : W.toNat / 2 ^ 63 < 2 := by have := W.isLt; omega
  rw [hY3, bv_shr, lval_mono (Limbs.take hmi1 5) (by ext_tac), lval_take hmi1,
    lval_mono (Limbs.take hpl1 5) (by ext_tac), lval_take hpl1, hpl3]
  unfold ae64Red
  simp only [← hEdef, ← hAV, ← hPV, Nat.mod_eq_of_lt hW63]
  by_cases hsg' : W.toNat / 2 ^ 63 = 1
  · rw [ite_t (by omega), ite_t hsg',
      show lval vs22 mi = (2 ^ 139 - 2 - PV) + 2 ^ 160 by norm_num at hmi3 hPlt ⊢; omega,
      Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  · rw [ite_f (by omega), ite_f hsg']
    exact Nat.mod_eq_of_lt (by norm_num at hPlt ⊢; omega)

end Mathri.Exp
