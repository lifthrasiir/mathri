/-
The arms of the logarithm of the accurate path as word programs: the long Horner on the selected
`a` (`gCnH`), and `U` with the sign of the short Horner (`gCnU`).
-/
module

public import Mathri.IR.LinShrV
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.Log2.F64.CR.LinRed
public import Mathri.Rootn.F64.CR.LinRcp
public import Mathri.Compoundn.F64.CR.Log
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2 Mathri.Rootn FloatLib.Floats

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- A condition as a word. -/
abbrev cnB01 (b : Bool) : BitVec 64 := ow (if b then 1 else 0)

theorem b01_and (a b : Bool) : cnB01 a &&& cnB01 b = cnB01 (a && b) := by
  cases a <;> cases b <;> rfl

theorem b01_or (a b : Bool) : cnB01 a ||| cnB01 b = cnB01 (a || b) := by
  cases a <;> cases b <;> rfl

theorem b01_xor1 (a : Bool) : cnB01 a ^^^ 1 = cnB01 (!a) := by cases a <;> rfl

theorem b01_sel (c : Bool) {α : Type} (x y : α) :
    (if 0 < (cnB01 c).toNat then x else y) = if c = true then x else y := by
  cases c <;> rfl

theorem b01_sel2 (c a b : Bool) :
    (if 0 < (cnB01 c).toNat then cnB01 a else cnB01 b) = cnB01 (if c then a else b) := by
  cases c <;> rfl

theorem b01_ite {p : Prop} [Decidable p] :
    (if p then (1 : BitVec 64) else 0) = cnB01 (decide p) := by
  by_cases h : p
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

theorem ow_and63 {a : ℕ} (ha : a < 2 ^ 64) :
    ow a &&& 0x7fffffffffffffff = ow (a % 2 ^ 63) := by
  rw [show (0x7fffffffffffffff : BitVec 64) = ow (2 ^ 63 - 1) from rfl]
  exact ow_and ha (by norm_num)

theorem ow_and52 {a : ℕ} (ha : a < 2 ^ 64) :
    ow a &&& 0xfffffffffffff = ow (a % 2 ^ 52) := by
  rw [show (0xfffffffffffff : BitVec 64) = ow (2 ^ 52 - 1) from rfl]
  exact ow_and ha (by norm_num)

theorem ow_or52 {a : ℕ} (ha : a < 2 ^ 52) :
    ow a ||| 0x10000000000000 = ow (2 ^ 52 + a) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_or, ow_toNat (by omega), ow_toNat (by omega),
    show (0x10000000000000 : BitVec 64).toNat = 2 ^ 52 from rfl, Nat.or_comm,
    show 2 ^ 52 + a = 2 ^ 52 * 1 + a by ring, Nat.two_pow_add_eq_or_of_lt ha 1, Nat.mul_one]

theorem lvz {vs : List (BitVec 64)} {zr : ℕ} (h : Has vs zr 0) :
    ∀ n, lval vs (List.replicate n zr) = 0
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, lval_cons, h.2, lvz h n]; rfl

theorem lrep {vs : List (BitVec 64)} {zr : ℕ} (h : Has vs zr 0) (n : ℕ) :
    Limbs vs (List.replicate n zr) := fun ix hix => by
  rw [List.eq_of_mem_replicate hix]
  exact ⟨h.1, by rw [h.2]; decide⟩

/-- Arms B and C: the shifted significand is at most `2^120`. -/
theorem cnAB_le {mx be : ℕ} (hm : mx < 2 ^ 53) (h : mx * 2 ^ (be - 947) ≤ 2 ^ 120) :
    mx * 2 ^ 96 / 2 ^ (1043 - be) ≤ 2 ^ 120 := by
  by_cases hb : 947 ≤ be
  · by_cases hb' : be ≤ 1043
    · have e : (2 : ℕ) ^ 96 = 2 ^ (be - 947) * 2 ^ (1043 - be) := by
        rw [← pow_add]; congr 1; omega
      rw [e, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num))]
      exact h
    · have e : 1043 - be = 0 := by omega
      rw [e, pow_zero, Nat.div_one]
      refine le_trans (Nat.mul_le_mul_left _ ?_) h
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have h1 : mx * 2 ^ 96 / 2 ^ (1043 - be) ≤ mx * 2 ^ 96 / 2 ^ 96 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_pos (by norm_num))
    rw [Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num))] at h1
    exact h1.trans (le_trans hm.le (Nat.pow_le_pow_right (by norm_num) (by norm_num)))

/-- Arm B (`a = mx·2^(be - 947)`, as `⌊mx·2^96/2^(1043 - be)⌋`), or arm A's `w`: the long Horner
on the selected `a`; gives its sign and the term. -/
def gCnH (D : PAccData) (mask one zr isA be xneg mlo mhi c511 : ℕ) (wa : List ℕ) (w2 : ℕ) :
    Gen (ℕ × List ℕ) := do
  let c1043 ⇐ Gen.noted "\nFor |x| <= 2^-8: a = |x|*2^128, the significand shifted right by 1043 - be,"
      (Gen.noted "with be the biased exponent."
      (Gen.emit (.const (ow 1043))))
  let sB0 ⇐ Gen.emit (.sub c1043 be)
  let sB ⇐ Gen.emit (.and sB0 c511)
  let aB ⇐ gShrV mask sB [zr, zr, zr, mlo, mhi, zr]
  -- the long Horner on the selected `a`, sign
  let a ⇐ Gen.noted "\nThe long Horner of log2(1 + a) on a = |x|, or on the reduced argument w when"
      (Gen.noted "|x| > 2^-8, with its sign. The term is a*H/2^96."
      (selLimbs isA wa (aB.take 4)))
  let hneg ⇐ Gen.emit (.sel isA w2 xneg)
  let H ⇐ gHorN mask one hneg a D.C
  let aq ⇐ mulLimbs mask a H
  return (hneg, aq.drop 3)

/-- `U` (arm C: `mx·2^(be - 787)`; arm A: `⌊mT·rcp(mX·2^11)/2^min(34 + eX - eT, 511)⌋`), the sign
word of the short Horner, and the word of `T ≠ 0`. -/
def gCnU (mask one zr isA be cF cH cA c511 mlo mhi xneg Xw Tw qw : ℕ) :
    Gen (List ℕ × ℕ × ℕ) := do
  let c979 ⇐ Gen.noted "\nU: the argument of the short Horner, scaled by 2^288. For |x| < 2^-76, U ="
      (Gen.noted "|x|*2^288 exactly."
      (Gen.emit (.const (ow 979))))
  let sC0 ⇐ Gen.emit (.sub c979 be)
  let sC ⇐ Gen.emit (.and sC0 c511)
  let UC ⇐ gShrV mask sC [zr, zr, zr, zr, zr, zr, mlo, mhi]
  -- arm A: `U = ⌊mT·rcp(mX·2^11)/2^min(34 + eX - eT, 511)⌋`
  let fX ⇐ Gen.noted "\nFor |x| > 2^-8, U = |T/X|*2^288: the significand of T times a reciprocal of"
      (Gen.noted "that of X, shifted by the difference of the exponents."
      (Gen.emit (.and Xw cF)))
  let mX ⇐ Gen.emit (.or fX cH)
  let DX ⇐ Gen.emit (.shl mX 11)
  let V ⇐ gRcp mask one DX qw
  let aT ⇐ Gen.emit (.and Tw cA)
  let fT ⇐ Gen.emit (.and aT cF)
  let mT ⇐ Gen.emit (.or fT cH)
  let tlo ⇐ Gen.emit (.and mT mask)
  let thi ⇐ Gen.emit (.shr mT 32)
  let PT ⇐ mulLimbs mask [tlo, thi] V
  let eX ⇐ Gen.emit (.shr Xw 52)
  let eT ⇐ Gen.emit (.shr aT 52)
  let c34 ⇐ Gen.emit (.const (ow 34))
  let s0 ⇐ Gen.emit (.add c34 eX)
  let s1 ⇐ Gen.emit (.sub s0 eT)
  let sm ⇐ Gen.emit (.ltu s1 c511)
  let s ⇐ Gen.emit (.sel sm s1 c511)
  let UA ⇐ gShrV mask s PT
  let tneg ⇐ Gen.noted "\nThe sign of the term, whether T != 0, and the choice of U and sign by the arm."
      (Gen.emit (.shr Tw 63))
  let tnz ⇐ Gen.emit (.ltu zr aT)
  -- the short Horner on the selected `U`, sign
  let U ⇐ selLimbs isA (UA.take 8) UC
  let sneg ⇐ Gen.emit (.sel isA tneg xneg)
  return (U, sneg, tnz)

/-- **Arms B (and A's choice)**: the long Horner on the selected `a`, its sign and the term. -/
theorem gCnH_spec (ρ₀ : Env Γ₀) {D : PAccData} (hH : l64HorOK D.C = true)
    (hHL : paHorLinOK D.C = true) {mask one zr isA be xneg mlo mhi c511 aw2 : ℕ} (wa : List ℕ)
    {isAb xnb a2 : Bool} {bev mx a1 : ℕ} (hbe1 : 897 ≤ bev) (hbe2 : bev < 2048)
    (hmx53 : mx < 2 ^ 53) (hsmall : isAb = false → bev ≤ 1015 ∧ mx * 2 ^ (bev - 947) ≤ 2 ^ 120)
    (hP : a1 ≤ 2 ^ 120) (hwa : wa.length = 4) :
    Spec ρ₀ (gCnH D mask one zr isA be xneg mlo mhi c511 wa aw2)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs zr 0 ∧ Has vs isA (cnB01 isAb) ∧
        Has vs be (ow bev) ∧ Has vs xneg (cnB01 xnb) ∧ Has vs mlo (ow (mx % 2 ^ 32)) ∧
        Has vs mhi (ow (mx / 2 ^ 32)) ∧ Has vs c511 (ow 511) ∧ Limbs vs wa ∧ lval vs wa = a1 ∧
        Has vs aw2 (cnB01 a2))
      (fun o vs => Has vs o.1 (cnB01 (if isAb then a2 else xnb)) ∧ Limbs vs o.2 ∧
        o.2.length = 11 ∧
        lval vs o.2 = (if isAb = true then a1 else mx * 2 ^ 96 / 2 ^ (1043 - bev)) *
          l64Hor (if isAb then a2 else xnb)
            (if isAb = true then a1 else mx * 2 ^ 96 / 2 ^ (1043 - bev)) D.C / 2 ^ 96 ∧
        (if isAb = true then a1 else mx * 2 ^ 96 / 2 ^ (1043 - bev)) *
          l64Hor (if isAb then a2 else xnb)
            (if isAb = true then a1 else mx * 2 ^ 96 / 2 ^ (1043 - bev)) D.C / 2 ^ 96 <
          2 ^ 344) := by
  unfold gCnH
  refine Spec.start fun vs0 ⟨hmask, hone, hzr, hisA, hbew, hxneg, hmlo, hmhi, hc511, hw1, hw3,
    hw4⟩ => ?_
  have hw2 := hwa
  -- arm B: `a`
  refine Spec.emit_step (w := ow 1043) (fun _ _ => rfl) fun c1043 v21 e21 hc1043 => ?_
  refine Spec.emit_step (w := ow 1043 - ow bev)
    (fun vs hv => sem_sub (hc1043.mono hv) (hbew.mono (by ext_tac))) fun sB0 v22 e22 hsB0 => ?_
  refine Spec.emit_step (w := (ow 1043 - ow bev) &&& ow 511)
    (fun vs hv => sem_and (hsB0.mono hv) (hc511.mono (by ext_tac))) fun sB v23 e23 hsB => ?_
  have hlt9 : ∀ y : BitVec 64, (y &&& ow 511).toNat < 2 ^ 9 := fun y => by
    rw [BitVec.toNat_and, show (ow 511).toNat = 2 ^ 9 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  have hz23 : Has v23 zr 0 := hzr.mono (by ext_tac)
  have hmlo23 : Limbs v23 [mlo] := Limbs.of_has (hmlo.mono (by ext_tac)) (by
    rw [ow_toNat (by omega)]; exact Nat.mod_lt _ (by norm_num))
  have hmhi23 : Limbs v23 [mhi] := Limbs.of_has (hmhi.mono (by ext_tac)) (by
    rw [ow_toNat (by omega)]; omega)
  have vmm : lval v23 [mlo, mhi] = mx := by
    rw [lval_cons, lval_single, (hmlo.mono (show Ext vs0 v23 by ext_tac)).2,
      (hmhi.mono (show Ext vs0 v23 by ext_tac)).2, ow_toNat (by omega), ow_toNat (by omega)]
    omega
  have hAB : Limbs v23 [zr, zr, zr, mlo, mhi, zr] :=
    ((lrep hz23 3).append (hmlo23.append (hmhi23.append (lrep hz23 1))))
  have vAB : lval v23 [zr, zr, zr, mlo, mhi, zr] = mx * 2 ^ 96 := by
    have e : [zr, zr, zr, mlo, mhi, zr] =
        List.replicate 3 zr ++ ([mlo, mhi] ++ List.replicate 1 zr) := rfl
    rw [e, lval_append, lval_append, lvz hz23, lvz hz23, vmm]
    simp only [List.length_replicate]
    ring
  refine Spec.gen_step (gShrV_spec ρ₀ (mask := mask) (s := sB) (S := (ow 1043 - ow bev) &&& ow 511)
      (hlt9 _) [zr, zr, zr, mlo, mhi, zr])
    (fun vs hv => ⟨hmask.mono (by ext_tac), hsB.mono hv, Limbs.mono hAB hv⟩)
    fun aB v24 e24 ⟨haB1, haB2, haB3⟩ => ?_
  rw [lval_mono hAB e24, vAB] at haB3
  have haB4 : (aB.take 4).length = 4 := by simp [haB2]
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := isA) (w := cnB01 isAb) wa (aB.take 4)
      (by rw [hw2, haB4]))
    (fun vs hv => ⟨hisA.mono (by ext_tac), Limbs.mono hw1 (by ext_tac),
      Limbs.mono (Limbs.take haB1 4) hv⟩)
    fun a v25 e25 ⟨ha1, ha2, ha3⟩ => ?_
  rw [b01_sel, (lval_mono hw1 (show Ext vs0 v25 by ext_tac)), hw3,
    lval_mono (Limbs.take haB1 4) e25, lval_take haB1] at ha3
  rw [hw2] at ha2
  set hnb : Bool := if isAb then a2 else xnb with hhnb
  refine Spec.emit_step (w := cnB01 hnb)
    (fun vs hv => by
      rw [sem_sel (hisA.mono (by ext_tac)) (hw4.mono (by ext_tac)) (hxneg.mono (by ext_tac)),
        hhnb]
      exact b01_sel2 _ _ _)
    fun hneg v26 e26 hhneg => ?_
  -- the selected `a`
  set aV : ℕ := if isAb then a1 else mx * 2 ^ 96 / 2 ^ (1043 - bev) with haV
  have haVlt : aV ≤ 2 ^ 120 := by
    rw [haV]
    by_cases hc : isAb = true
    · rw [ite_eq_left hc]; exact hP
    · rw [ite_eq_right hc]
      exact cnAB_le hmx53 (hsmall (by simpa using hc)).2

  have hav : lval v25 a = aV := by
    rw [ha3, haV]
    by_cases hc : isAb = true
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      obtain ⟨hb1, hb2⟩ := hsmall (by simpa using hc)
      have hsBv : ((ow 1043 - ow bev) &&& ow 511).toNat = 1043 - bev := by
        rw [ow_sub (by omega) (by norm_num), show ow 511 = ow (2 ^ 9 - 1) from rfl,
          ow_and (by omega) (by norm_num), ow_toNat (by omega)]
        omega
      rw [haB3, hsBv]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (cnAB_le hmx53 hb2) (by norm_num))
  refine Spec.gen_step (gHorN_spec ρ₀ (mask := mask) (one := one) (neg := hneg) (nb := hnb) a
      ha2 D.C hH hHL)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hhneg.mono hv,
      Limbs.mono ha1 (by ext_tac), by
        rw [lval_mono ha1 (show Ext v25 vs by ext_tac), hav]; exact haVlt⟩)
    fun H v27 e27 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono ha1 (show Ext v25 v27 by ext_tac), hav] at hH3
  set HV := l64Hor hnb aV D.C with hHV
  have hHb : HV < 2 ^ 320 := by
    have := lval_lt hH1; rw [hH2, hH3] at this; exact this
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) a H (by rw [ha2, hH2]; norm_num))
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono ha1 (by ext_tac), Limbs.mono hH1 hv⟩)
    fun aq v28 e28 ⟨haq1, haq2, haq3⟩ => ?_
  rw [lval_mono ha1 (show Ext v25 v28 by ext_tac), hav, lval_mono hH1 e28, hH3] at haq3
  rw [ha2, hH2] at haq2
  set MV := aV * HV / 2 ^ 96 with hMV
  have hMlt : MV < 2 ^ 344 := by
    rw [hMV, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc aV * HV ≤ 2 ^ 120 * HV := Nat.mul_le_mul_right _ haVlt
      _ < 2 ^ 120 * 2 ^ 320 := Nat.mul_lt_mul_of_pos_left hHb (by positivity)
      _ = 2 ^ (344 + 96) := by rw [← pow_add]
  have hMl : Limbs v28 (aq.drop 3) := Limbs.drop haq1 3
  have hMv : lval v28 (aq.drop 3) = MV := by rw [lval_drop haq1, haq3]
  have hMn : (aq.drop 3).length = 11 := by simp [haq2]
  refine Spec.ret fun vs hv => ?_
  refine ⟨hhneg.mono (by ext_tac), Limbs.mono hMl hv, hMn, ?_, hMlt⟩
  exact (lval_mono hMl hv).trans hMv

/-- **Arms C and A**: `U`, the sign of the short Horner, and whether `T ≠ 0`. -/
theorem gCnU_spec (ρ₀ : Env Γ₀) {mask one zr isA be cF cH cA c511 mlo mhi xneg Xb Tb qb : ℕ}
    {isAb xnb : Bool} {bev mx Xw Tw qw : ℕ} (hmx53 : mx < 2 ^ 53)
    (hX64 : Xw < 2 ^ 64) (hX63 : Xw < 2 ^ 63) (hT64 : Tw < 2 ^ 64) (hqw : qw < 2 ^ 64)
    (heTX : cnBe Tw ≤ cnBe Xw) (hq : Mathri.Rootn.RcpQ0 (cnMx Xw * 2 ^ 11) qw) :
    Spec ρ₀ (gCnU mask one zr isA be cF cH cA c511 mlo mhi xneg Xb Tb qb)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs zr 0 ∧ Has vs isA (cnB01 isAb) ∧
        Has vs be (ow bev) ∧ Has vs cF 0xfffffffffffff ∧ Has vs cH 0x10000000000000 ∧
        Has vs cA 0x7fffffffffffffff ∧ Has vs c511 (ow 511) ∧ Has vs mlo (ow (mx % 2 ^ 32)) ∧
        Has vs mhi (ow (mx / 2 ^ 32)) ∧ Has vs xneg (cnB01 xnb) ∧ Has vs Xb (ow Xw) ∧
        Has vs Tb (ow Tw) ∧ Has vs qb (ow qw))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 8 ∧
        lval vs o.1 = (if isAb = true then cnU Xw Tw qw % 2 ^ 256
          else mx * 2 ^ 192 / 2 ^ (((ow 979 - ow bev) &&& ow 511).toNat)) ∧
        Has vs o.2.1 (cnB01 (if isAb then decide (2 ^ 63 ≤ Tw) else xnb)) ∧
        Has vs o.2.2 (cnB01 (decide (0 < Tw % 2 ^ 63)))) := by
  unfold gCnU
  refine Spec.start fun vs0 ⟨hmask, hone, hzr, hisA, hbew, hcF, hcH, hcA, hc511, hmlo, hmhi,
    hxneg, hhX, hhT, hhq⟩ => ?_
  have hmX : cnMx Xw < 2 ^ 53 ∧ 2 ^ 52 ≤ cnMx Xw := by unfold cnMx; omega
  have hlt9 : ∀ y : BitVec 64, (y &&& ow 511).toNat < 2 ^ 9 := fun y => by
    rw [BitVec.toNat_and, show (ow 511).toNat = 2 ^ 9 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by norm_num)
  -- arm C: `U`
  refine Spec.emit_step (w := ow 979) (fun _ _ => rfl) fun c979 v29 e29 hc979 => ?_
  refine Spec.emit_step (w := ow 979 - ow bev)
    (fun vs hv => sem_sub (hc979.mono hv) (hbew.mono (by ext_tac))) fun sC0 v30 e30 hsC0 => ?_
  refine Spec.emit_step (w := (ow 979 - ow bev) &&& ow 511)
    (fun vs hv => sem_and (hsC0.mono hv) (hc511.mono (by ext_tac))) fun sC v31 e31 hsC => ?_
  have hz31 : Has v31 zr 0 := hzr.mono (by ext_tac)
  have hmm31 : Limbs v31 [mlo, mhi] :=
    (Limbs.of_has (hmlo.mono (by ext_tac)) (by
      rw [ow_toNat (by omega)]; exact Nat.mod_lt _ (by norm_num))).append
      (Limbs.of_has (hmhi.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; omega))
  have vmm31 : lval v31 [mlo, mhi] = mx := by
    rw [lval_cons, lval_single, (hmlo.mono (show Ext vs0 v31 by ext_tac)).2,
      (hmhi.mono (show Ext vs0 v31 by ext_tac)).2, ow_toNat (by omega), ow_toNat (by omega)]
    omega
  have hAC : Limbs v31 [zr, zr, zr, zr, zr, zr, mlo, mhi] := (lrep hz31 6).append hmm31
  have vAC : lval v31 [zr, zr, zr, zr, zr, zr, mlo, mhi] = mx * 2 ^ 192 := by
    have e : [zr, zr, zr, zr, zr, zr, mlo, mhi] = List.replicate 6 zr ++ [mlo, mhi] := rfl
    rw [e, lval_append, lvz hz31, vmm31]
    simp only [List.length_replicate]
    ring
  refine Spec.gen_step (gShrV_spec ρ₀ (mask := mask) (s := sC) (S := (ow 979 - ow bev) &&& ow 511)
      (hlt9 _) [zr, zr, zr, zr, zr, zr, mlo, mhi])
    (fun vs hv => ⟨hmask.mono (by ext_tac), hsC.mono hv, Limbs.mono hAC hv⟩)
    fun UC v32 e32 ⟨hUC1, hUC2, hUC3⟩ => ?_
  rw [lval_mono hAC e32, vAC] at hUC3
  -- arm A: `U`
  set mX := cnMx Xw with hmXd
  refine Spec.emit_step (w := ow (Xw % 2 ^ 52))
    (fun vs hv => by
      rw [sem_and (hhX.mono (by ext_tac)) (hcF.mono (by ext_tac)), ow_and52 hX64])
    fun fX' v33 e33 hfX => ?_
  refine Spec.emit_step (w := ow mX)
    (fun vs hv => by
      rw [sem_or (hfX.mono hv) (hcH.mono (by ext_tac)), ow_or52 (Nat.mod_lt _ (by norm_num))]
      rfl)
    fun mXw v34 e34 hmXw => ?_
  refine Spec.emit_step (w := ow (mX * 2 ^ 11))
    (fun vs hv => by rw [sem_shl (hmXw.mono hv), ow_shl])
    fun DX v35 e35 hDX => ?_
  refine Spec.gen_step (gRcp_spec ρ₀ (mask := mask) (one := one) (Dw := DX) (qw := qb)
      (D := mX * 2 ^ 11) (Q := qw) (by omega) (by omega) hq hqw)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hDX.mono hv,
      hhq.mono (by ext_tac)⟩)
    fun V v36 e36 ⟨hV1, hV2, hV3⟩ => ?_
  set VV := Mathri.Rootn.rcp (mX * 2 ^ 11) qw with hVV
  have hVlt : VV < 2 ^ 272 := (Mathri.Rootn.rcp_spec (by omega) (by omega) hq).2
  set aTv := Tw % 2 ^ 63 with haTv
  set mT := cnMx Tw with hmTd
  have hmT : mT < 2 ^ 53 ∧ 2 ^ 52 ≤ mT := by rw [hmTd]; unfold cnMx; omega
  refine Spec.emit_step (w := ow aTv)
    (fun vs hv => by
      rw [sem_and (hhT.mono (by ext_tac)) (hcA.mono (by ext_tac)), ow_and63 hT64])
    fun aT v37 e37 haT => ?_
  refine Spec.emit_step (w := ow (aTv % 2 ^ 52))
    (fun vs hv => by
      rw [sem_and (haT.mono hv) (hcF.mono (by ext_tac)), ow_and52 (by omega)])
    fun fT' v38 e38 hfT => ?_
  have emT : 2 ^ 52 + aTv % 2 ^ 52 = mT := by rw [haTv, hmTd]; unfold cnMx; omega
  refine Spec.emit_step (w := ow mT)
    (fun vs hv => by
      rw [sem_or (hfT.mono hv) (hcH.mono (by ext_tac)), ow_or52 (Nat.mod_lt _ (by norm_num)), emT])
    fun mTw v39 e39 hmTw => ?_
  refine Spec.emit_step (w := ow (mT % 2 ^ 32))
    (fun vs hv => by
      rw [sem_and (hmTw.mono hv) (hmask.mono (by ext_tac)), ow_and32 (by omega)])
    fun tlo v40 e40 htlo => ?_
  refine Spec.emit_step (w := ow (mT / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hmTw.mono (by ext_tac)), ow_shr (by omega)])
    fun thi v41 e41 hthi => ?_
  have htl : Limbs v41 [tlo, thi] :=
    (Limbs.of_has (htlo.mono e41) (by rw [ow_toNat (by omega)]; exact Nat.mod_lt _ (by norm_num)))
      |>.append (Limbs.of_has hthi (by rw [ow_toNat (by omega)]; omega))
  have vtl : lval v41 [tlo, thi] = mT := by
    rw [lval_cons, lval_single, (htlo.mono e41).2, hthi.2, ow_toNat (by omega),
      ow_toNat (by omega)]
    omega
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [tlo, thi] V (by rw [hV2]; norm_num))
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono htl hv, Limbs.mono hV1 (by ext_tac)⟩)
    fun PT v42 e42 ⟨hPT1, hPT2, hPT3⟩ => ?_
  rw [lval_mono htl e42, vtl, lval_mono hV1 (show Ext v36 v42 by ext_tac), hV3] at hPT3
  have hPTn : PT.length = 11 := by rw [hPT2, hV2]; rfl
  set eX := cnBe Xw with heXd
  set eT := cnBe Tw with heTd
  have heX : eX < 2048 := by rw [heXd]; unfold cnBe; omega
  have heX1 : Xw / 2 ^ 52 = eX := by rw [heXd]; unfold cnBe; omega
  have heT1 : aTv / 2 ^ 52 = eT := by rw [haTv, heTd]; unfold cnBe; omega
  have hlen4 : (UC.take 8).length = 8 := by
    rw [List.take_of_length_le (by simp [hUC2])]; simpa using hUC2
  refine Spec.emit_step (w := ow eX)
    (fun vs hv => by rw [sem_shr (hhX.mono (by ext_tac)), ow_shr hX64, heX1])
    fun eXw v43 e43 heXw => ?_
  refine Spec.emit_step (w := ow eT)
    (fun vs hv => by rw [sem_shr (haT.mono (by ext_tac)), ow_shr (by omega), heT1])
    fun eTw v44 e44 heTw => ?_
  refine Spec.emit_step (w := ow 34) (fun _ _ => rfl) fun c34 v45 e45 hc34 => ?_
  refine Spec.emit_step (w := ow (34 + eX))
    (fun vs hv => by rw [sem_add (hc34.mono hv) (heXw.mono (by ext_tac)), ow_add])
    fun s0 v46 e46 hs0 => ?_
  refine Spec.emit_step (w := ow (34 + eX - eT))
    (fun vs hv => by
      rw [sem_sub (hs0.mono hv) (heTw.mono (by ext_tac)), ow_sub (by omega) (by omega)])
    fun s1 v47 e47 hs1 => ?_
  refine Spec.emit_step (w := cnB01 (decide (34 + eX - eT < 511)))
    (fun vs hv => by
      rw [sem_ltu (hs1.mono hv) (hc511.mono (by ext_tac)), ow_toNat (by omega),
        ow_toNat (by norm_num), b01_ite])
    fun sm v48 e48 hsm => ?_
  set sv := min (34 + eX - eT) 511 with hsv
  refine Spec.emit_step (w := ow sv)
    (fun vs hv => by
      rw [sem_sel (hsm.mono hv) (hs1.mono (by ext_tac)) (hc511.mono (by ext_tac)), b01_sel, hsv]
      by_cases hc : 34 + eX - eT < 511
      · rw [ite_eq_left (decide_eq_true hc), Nat.min_eq_left hc.le]
      · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact hc), Nat.min_eq_right (by omega)])
    fun sw v49 e49 hsw => ?_
  have hsvt : (ow sv).toNat = sv := ow_toNat (by omega)
  refine Spec.gen_step (gShrV_spec ρ₀ (mask := mask) (s := sw) (S := ow sv)
      (by rw [hsvt]; omega) PT)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hsw.mono hv, Limbs.mono hPT1 (by ext_tac)⟩)
    fun UA v50 e50 ⟨hUA1, hUA2, hUA3⟩ => ?_
  have hUAv : lval v50 UA = cnU Xw Tw qw := by
    rw [hUA3, lval_mono hPT1 (show Ext v42 v50 by ext_tac), hPT3, hsvt]; rfl
  rw [hPTn] at hUA2
  set tnb : Bool := decide (2 ^ 63 ≤ Tw) with htnb
  refine Spec.emit_step (w := cnB01 tnb)
    (fun vs hv => by
      rw [sem_shr (hhT.mono (by ext_tac)), ow_shr hT64]
      have : Tw / 2 ^ 63 = if tnb = true then 1 else 0 := by
        rw [htnb]
        by_cases h : 2 ^ 63 ≤ Tw
        · rw [decide_eq_true h, ite_eq_left rfl]; omega
        · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; omega
      rw [this])
    fun tneg v51 e51 htneg => ?_
  set tzb : Bool := decide (0 < aTv) with htzb
  refine Spec.emit_step (w := cnB01 tzb)
    (fun vs hv => by
      rw [sem_ltu (hzr.mono (by ext_tac)) (haT.mono (by ext_tac)), ow_toNat (by omega),
        show (0 : BitVec 64).toNat = 0 from rfl, b01_ite])
    fun tnz v52 e52 htnz => ?_
  -- the selected `U`
  set UCv := mx * 2 ^ 192 / 2 ^ (((ow 979 - ow bev) &&& ow 511).toNat) with hUCv
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := isA) (w := cnB01 isAb) (UA.take 8) UC
      (by simp [hUA2, hUC2]))
    (fun vs hv => ⟨hisA.mono (by ext_tac), Limbs.mono (Limbs.take hUA1 8) (by ext_tac),
      Limbs.mono hUC1 (by ext_tac)⟩)
    fun U v53 e53 ⟨hU1, hU2, hU3⟩ => ?_
  rw [b01_sel, lval_mono (Limbs.take hUA1 8) (show Ext v50 v53 by ext_tac), lval_take hUA1, hUAv,
    lval_mono hUC1 (show Ext v32 v53 by ext_tac), hUC3] at hU3
  have hUn : U.length = 8 := by rw [hU2]; simp [hUA2]
  set snb : Bool := if isAb then tnb else xnb with hsnb
  refine Spec.emit_step (w := cnB01 snb)
    (fun vs hv => by
      rw [sem_sel (hisA.mono (by ext_tac)) (htneg.mono (by ext_tac)) (hxneg.mono (by ext_tac)),
        hsnb]
      exact b01_sel2 _ _ _)
    fun sneg v54 e54 hsneg => ?_
  refine Spec.ret fun vs hv => ?_
  refine ⟨Limbs.mono hU1 (by ext_tac), hUn, ?_, hsneg.mono (by ext_tac), htnz.mono (by ext_tac)⟩
  exact (lval_mono hU1 (by ext_tac)).trans hU3

end Mathri.Compoundn
