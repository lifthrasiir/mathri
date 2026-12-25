/-
The accurate path of the correctly rounded binary64 `exp2` as a straight-line word program
(`Mathri.IR.Lin`), proved to compute the Nat model `Mathri.Exp2.a64Acc`.

This file: facts about words, and the reduction. From the word of `x`, `gRedY` computes
`X = m·2^(E-947)` as the product of the two limbs of `m` and the three limbs of `2^(E-947)`, read from
a table of powers of two (`powTab`), then `Y = 2^139 ± X` in 5 limbs. From any such `Y`, `gSplit`
returns the 4 limbs of `U = Y mod 2^122`, the word of `i0 = ⌊Y/2^122⌋ mod 64` and the word of
`ie' = ⌊Y/2^128⌋`; the binary64 `exp` shares it, with its own `Y` (`Mathri.Exp.gRedEY`).
-/
module

public import Mathri.IR.LinMul
public import Mathri.Exp2.F64.CR.Acc
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

/-! ## The table of powers of two -/

/-- `2^s` for `s < 128`, 4 limbs an entry. -/
def powTab : List (BitVec 64) :=
  (List.range 512).map fun k => BitVec.ofNat 64 (2 ^ (k / 4) / 2 ^ (32 * (k % 4)) % 2 ^ 32)

theorem powTab_length : powTab.length = 512 := by simp [powTab]

theorem powTab_lt : ∀ w ∈ powTab, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [powTab, List.mem_map, List.mem_range] at hw
  obtain ⟨k, -, rfl⟩ := hw
  rw [BitVec.toNat_ofNat]; omega

theorem powTab_val {s : ℕ} (hs : s < 128) : wsVal powTab (4 * s) 3 = 2 ^ s % 2 ^ 96 :=
  wsVal_digits fun l hl => by
    rw [powTab, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      show (4 * s + l) / 4 = s by omega, show (4 * s + l) % 4 = l by omega]

/-! ## The arithmetic of the reduction -/

/-- The mantissa from its two limbs. -/
theorem mant_limbs (w : ℕ) :
    w % 2 ^ 32 + 2 ^ 32 * (w / 2 ^ 32 % 2 ^ 20 + 2 ^ 20) = 2 ^ 52 + w % 2 ^ 52 := by
  have : w % 2 ^ 52 = w % 2 ^ 32 + 2 ^ 32 * (w / 2 ^ 32 % 2 ^ 20) := by
    rw [show (2 : ℕ) ^ 52 = 2 ^ 32 * 2 ^ 20 by norm_num, Nat.mod_mul]
  rw [this]; ring

/-- `X < 2^139` in the domain. -/
private theorem red_X_lt {w : ℕ} (hE' : w / 2 ^ 52 % 2048 ≤ 1033) :
    (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 % 2048 - 947) < 2 ^ 139 := by
  have h1 : 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53 := by have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  have h2 : 2 ^ (w / 2 ^ 52 % 2048 - 947) ≤ 2 ^ 86 := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ < 2 ^ 53 * 2 ^ 86 := Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
    _ = 2 ^ 139 := by norm_num

private theorem red_lt {w : ℕ} (hE' : w / 2 ^ 52 % 2048 ≤ 1033) : a64Red w ≤ 2 ^ 140 := by
  have := red_X_lt hE'
  unfold a64Red; dsimp only; split_ifs <;> omega

/-- `U` from the limbs of `Y`: the low three, and the low 26 bits of the fourth. -/
private theorem red_U (Y : ℕ) : Y % 2 ^ 96 + 2 ^ 96 * (Y / 2 ^ 96 % 2 ^ 32 % 2 ^ 26) = Y % 2 ^ 122 := by
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 26 ∣ 2 ^ 32), show (2 : ℕ) ^ 122 = 2 ^ 96 * 2 ^ 26 by norm_num,
    Nat.mod_mul]

private theorem red_i0 (Y : ℕ) : Y / 2 ^ 96 % 2 ^ 32 / 2 ^ 26 % 2 ^ 6 = Y / 2 ^ 122 % 64 := by
  rw [show (2 : ℕ) ^ 32 = 2 ^ 26 * 2 ^ 6 by norm_num, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  norm_num

/-! ## The reduction program -/

/-- `Y = (x + 2048)·2^128`, from the word `xb` of `x`: 5 limbs. -/
def gRedY (xb : ℕ) : Gen (List ℕ) := do
  let mask ⇐ Gen.noted "Y = (x + 2048) * 2^128 in 5 limbs of 32 bits, from the word xb of x." <|
      (Gen.emit (.const 0xffffffff))
  let one ⇐ Gen.emit (.const 1)
  let lo ⇐ Gen.emit (.and xb mask)
  let h0 ⇐ Gen.emit (.shr xb 32)
  let cm ⇐ Gen.emit (.const 0xfffff)
  let h1 ⇐ Gen.emit (.and h0 cm)
  let cb ⇐ Gen.emit (.const 0x100000)
  let hi ⇐ Gen.emit (.add h1 cb)
  let e0 ⇐ Gen.noted "Exponent: X = |x| * 2^128 = mantissa * 2^s," <|
      Gen.noted "s = e - 947, as a product with a power of 2." <|
      (Gen.emit (.shr xb 52))
  let c7ff ⇐ Gen.emit (.const 0x7ff)
  let e ⇐ Gen.emit (.and e0 c7ff)
  let c947 ⇐ Gen.emit (.const 947)
  let s ⇐ Gen.emit (.sub e c947)
  let b ⇐ Gen.emit (.shl s 2)
  let P ⇐ tabLimbs "" powTab b 0 3
  let X ⇐ mulLimbs mask [lo, hi] P
  let h139 ⇐ Gen.noted "Add or subtract X from 2048 * 2^128" <|
      Gen.noted "= 2^139 according to the sign of x." <|
      (constLimbs (2 ^ 139) 5)
  let pl ⇐ addRow mask none h139 X
  let mi ⇐ subLimbs mask one h139 X
  let sg ⇐ Gen.emit (.shr xb 63)
  selLimbs sg (mi.take 5) (pl.take 5)

/-- The fields of `Y` (5 limbs): the 4 limbs of `U = Y mod 2^122`, the words of
`i0 = ⌊Y/2^122⌋ mod 64` and `ie' = ⌊Y/2^128⌋`. -/
def gSplit (Y : List ℕ) : Gen (List ℕ × ℕ × ℕ) := do
  let c26 ⇐ Gen.noted "Split Y: U = Y mod 2^122 (fraction), j = next" <|
      Gen.noted "6 bits (table index), ie = floor(Y / 2^128)." <|
      (Gen.emit (.const 0x3ffffff))
  let u3 ⇐ Gen.emit (.and (Y.getD 3 0) c26)
  let i1 ⇐ Gen.emit (.shr (Y.getD 3 0) 26)
  let c63 ⇐ Gen.emit (.const 63)
  let i0 ⇐ Gen.emit (.and i1 c63)
  return (Y.take 3 ++ [u3], i0, Y.getD 4 0)

theorem gRedY_spec (ρ₀ : Env Γ₀) {xb : ℕ} {W : BitVec 64}
    (hE : 967 ≤ W.toNat / 2 ^ 52 % 2048) (hE' : W.toNat / 2 ^ 52 % 2048 ≤ 1033) :
    Spec ρ₀ (gRedY xb) (fun vs => Has vs xb W)
      (fun Y vs => Limbs vs Y ∧ Y.length = 5 ∧ lval vs Y = a64Red W.toNat) := by
  unfold gRedY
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
  refine Spec.emit_step (w := 947) (fun _ _ => rfl) fun c947 vs12 e12 hc947 => ?_
  refine Spec.emit_step (w := ((W >>> 52) &&& 0x7ff) - 947)
    (fun vs hv => sem_sub (he.mono (by ext_tac)) (hc947.mono (by ext_tac))) fun s vs13 e13 hs => ?_
  refine Spec.emit_step (w := (((W >>> 52) &&& 0x7ff) - 947) <<< 2)
    (fun vs hv => sem_shl (hs.mono (by ext_tac)) 2) fun b vs14 e14 hb => ?_
  -- the exponent and the table index
  have vE : ((W >>> 52) &&& 0x7ff).toNat = E := by
    rw [show (0x7ff : BitVec 64) = BitVec.ofNat 64 (2 ^ 11 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      bv_shr, hEdef]; norm_num
  have vS : (((W >>> 52) &&& 0x7ff) - 947).toNat = E - 947 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, vE]; exact le_trans (by norm_num) hE), vE]; rfl
  have vB : ((((W >>> 52) &&& 0x7ff) - 947) <<< 2).toNat = 4 * (E - 947) := by
    rw [bv_shl (by rw [vS]; omega), vS]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := powTab) (base := b)
    (b := (((W >>> 52) &&& 0x7ff) - 947) <<< 2) powTab_lt 0 3 (by rw [vB, powTab_length]; omega)
    (by rw [powTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun P vs15 e15 ⟨hP1, hP2, hP3⟩ => ?_
  rw [vB, Nat.add_zero, powTab_val (by omega), Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    at hP3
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
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [lo, hi] P (by simp [hP2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hlohi.mono hv, Limbs.mono hP1 (by ext_tac)⟩)
    fun X vs16 e16 ⟨hX1, hX2, hX3⟩ => ?_
  rw [lval_mono hlohi e16, vm, lval_mono hP1 (by ext_tac), hP3] at hX3
  simp only [List.length_cons, List.length_nil, hP2] at hX2
  set XV := (2 ^ 52 + W.toNat % 2 ^ 52) * 2 ^ (E - 947) with hXV
  have hXlt : XV < 2 ^ 139 := red_X_lt hE'
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 139) 5) (fun _ _ => trivial)
    fun h139 vs17 e17 ⟨hc1, hc2, hc3⟩ => ?_
  norm_num only at hc3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) h139 X (by rw [hc2, hX2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hc1 hv, Limbs.mono hX1 (by ext_tac)⟩)
    fun pl vs18 e18 ⟨hpl1, hpl2, hpl3⟩ => ?_
  rw [lval_mono hc1 e18, hc3, lval_mono hX1 (by ext_tac), hX3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hpl3
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) h139 X (by rw [hc2, hX2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hc1 (by ext_tac),
      Limbs.mono hX1 (by ext_tac)⟩)
    fun mi vs19 e19 ⟨hmi1, hmi2, hmi3⟩ => ?_
  rw [lval_mono hc1 (by ext_tac), hc3, lval_mono hX1 (by ext_tac), hX3, hc2] at hmi3
  refine Spec.emit_step (w := W >>> 63) (fun vs hv => sem_shr (hx.mono (by ext_tac)) 63)
    fun sg vs20 e20 hsg => ?_
  refine Spec.last (selLimbs_spec ρ₀ (c := sg) (w := W >>> 63) (mi.take 5) (pl.take 5)
    (by simp [hmi2, hpl2, hc2]))
    (fun vs hv => ⟨hsg.mono hv, Limbs.mono (Limbs.take hmi1 5) (by ext_tac),
      Limbs.mono (Limbs.take hpl1 5) (by ext_tac)⟩)
    fun Y vs21 _ ⟨hY1, hY2, hY3⟩ => ?_
  simp only [List.length_take, hmi2, hc2] at hY2
  norm_num only at hY2
  refine ⟨hY1, hY2, ?_⟩
  -- the value of `Y`
  have hW63 : W.toNat / 2 ^ 63 < 2 := by have := W.isLt; omega
  rw [hY3, bv_shr, lval_mono (Limbs.take hmi1 5) (by ext_tac), lval_take hmi1,
    lval_mono (Limbs.take hpl1 5) (by ext_tac), lval_take hpl1, hpl3]
  unfold a64Red
  simp only [← hEdef, ← hXV, Nat.mod_eq_of_lt hW63]
  by_cases hsg' : W.toNat / 2 ^ 63 = 1
  · rw [ite_t (by omega), ite_t hsg',
      show lval vs19 mi = (2 ^ 139 - XV) + 2 ^ 160 by norm_num at hmi3 ⊢; omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  · rw [ite_f (by omega), ite_f hsg']
    exact Nat.mod_eq_of_lt (by norm_num; omega)

theorem gSplit_spec (ρ₀ : Env Γ₀) (Y : List ℕ) {YV : ℕ} (hYle : YV ≤ 2 ^ 140) :
    Spec ρ₀ (gSplit Y) (fun vs => Limbs vs Y ∧ Y.length = 5 ∧ lval vs Y = YV)
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 4 ∧ lval vs o.1 = YV % 2 ^ 122 ∧
        Has vs o.2.1 (BitVec.ofNat 64 (YV / 2 ^ 122 % 64)) ∧
        Has vs o.2.2 (BitVec.ofNat 64 (YV / 2 ^ 128))) := by
  unfold gSplit
  refine Spec.start fun vs21 ⟨hY1, hY2, vY⟩ => ?_
  have hY3h := limbs_has hY1 (k := 3) (by omega)
  have vY3 : (vs21.getD (Y.getD 3 0) 0).toNat = YV / 2 ^ 96 % 2 ^ 32 := by
    rw [lval_limb hY1 (by omega), vY]
  refine Spec.emit_step (w := 0x3ffffff) (fun _ _ => rfl) fun c26 vs22 e22 hc26 => ?_
  refine Spec.emit_step (w := vs21.getD (Y.getD 3 0) 0 &&& 0x3ffffff)
    (fun vs hv => sem_and (hY3h.mono (by ext_tac)) (hc26.mono (by ext_tac))) fun u3 vs23 e23 hu3 => ?_
  refine Spec.emit_step (w := vs21.getD (Y.getD 3 0) 0 >>> 26)
    (fun vs hv => sem_shr (hY3h.mono (by ext_tac)) 26) fun i1 vs24 e24 hi1 => ?_
  refine Spec.emit_step (w := 63) (fun _ _ => rfl) fun c63 vs25 e25 hc63 => ?_
  refine Spec.emit_step (w := (vs21.getD (Y.getD 3 0) 0 >>> 26) &&& 63)
    (fun vs hv => sem_and (hi1.mono (by ext_tac)) (hc63.mono (by ext_tac))) fun i0 vs26 e26 hi0 => ?_
  refine Spec.ret fun vs hv => ?_
  have vu3 : (vs21.getD (Y.getD 3 0) 0 &&& 0x3ffffff).toNat = YV / 2 ^ 96 % 2 ^ 32 % 2 ^ 26 := by
    rw [show (0x3ffffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 26 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      vY3]
  have hU : Limbs vs (Y.take 3 ++ [u3]) :=
    Limbs.append (Limbs.mono (Limbs.take hY1 3) (by ext_tac))
      (Limbs.of_has (hu3.mono (by ext_tac)) (by rw [vu3]; omega))
  refine ⟨hU, by simp [hY2], ?_, ?_, ?_⟩
  · rw [lval_append, lval_single, (hu3.mono (by ext_tac)).2, vu3, lval_mono (Limbs.take hY1 3) (by ext_tac),
      lval_take hY1, vY, List.length_take, hY2]
    exact red_U YV
  · refine ⟨(hi0.mono (by ext_tac)).1, (hi0.mono (by ext_tac)).2.trans (BitVec.eq_of_toNat_eq ?_)⟩
    rw [show (63 : BitVec 64) = BitVec.ofNat 64 (2 ^ 6 - 1) from rfl, bv_and_mask _ _ (by norm_num),
      bv_shr, vY3, red_i0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := YV / 2 ^ 122 % 64) (by omega)]
  · have h4 := limbs_has hY1 (k := 4) (by omega)
    refine ⟨(h4.mono (by ext_tac)).1, (h4.mono (by ext_tac)).2.trans (BitVec.eq_of_toNat_eq ?_)⟩
    rw [lval_limb hY1 (by omega), vY, BitVec.toNat_ofNat, show 32 * 4 = 128 from rfl]
    have : YV / 2 ^ 128 ≤ 2 ^ 140 / 2 ^ 128 := Nat.div_le_div_right (hYle : YV ≤ 2 ^ 140)
    norm_num at this
    rw [Nat.mod_eq_of_lt (a := YV / 2 ^ 128) (by omega), Nat.mod_eq_of_lt (a := YV / 2 ^ 128) (by omega)]

end Mathri.Exp2
