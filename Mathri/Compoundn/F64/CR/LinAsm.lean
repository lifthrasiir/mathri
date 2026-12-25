/-
The assembly of the accurate path's logarithm as a word program (`gCnAsm`): the bases and the terms
that count, and that its exact values are `cnLog` (`cnLog_asm`).
-/
module

public import Mathri.IR.LinShrV
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.Compoundn.F64.CR.LinArms

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2 Mathri.Rootn FloatLib.Floats

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The assembly of `(S1, S2)`: the bases and the terms that count. `isA`, `isC`, `hneg`, `sneg`,
`tnz` are condition words; `K`, `j` of the reduction; `Mh` the long Horner's term, `M2` the short
one's. -/
def gCnAsm (D : PAccData) (mask one zr isA isC hneg sneg tnz K j : ℕ) (Mh M2 : List ℕ) :
    Gen (List ℕ × List ℕ) := do
  -- what counts
  let notC ⇐ Gen.noted "log2(1 + x)*2^320 = S1 - S2. The long term Mh counts unless |x| < 2^-76; the"
      (Gen.noted "short term M2 counts then, and for |x| > 2^-8 when T != 0."
      (Gen.emit (.xor isC one)))
  let useH ⇐ Gen.emit (.or isA notC)
  let tA ⇐ Gen.emit (.and isA tnz)
  let useS ⇐ Gen.emit (.or isC tA)
  let hpos0 ⇐ Gen.noted "Each counted term goes to S1 if positive, to S2 if negative."
      (Gen.emit (.xor hneg one))
  let hp ⇐ Gen.emit (.and useH hpos0)
  let hn ⇐ Gen.emit (.and useH hneg)
  let spos0 ⇐ Gen.emit (.xor sneg one)
  let sp ⇐ Gen.emit (.and useS spos0)
  let sn ⇐ Gen.emit (.and useS sneg)
  let Z11 := List.replicate 11 zr
  let Mh11 := (Mh ++ Z11).take 11
  let Hp ⇐ selLimbs hp Mh11 Z11
  let Hn ⇐ selLimbs hn Mh11 Z11
  let Sp ⇐ selLimbs sp M2 Z11
  let Sn ⇐ selLimbs sn M2 Z11
  -- the bases
  let c11 ⇐ Gen.noted "\nThe bases: for |x| > 2^-8 the table entry of the reduction index j plus"
      (Gen.noted "K*2^320; otherwise 2049*2^320."
      (Gen.emit (.const (ow 11))))
  let b ⇐ Gen.emit (.mul j c11)
  let Lm ⇐ tabLimbs "" (limbTab D.Lam 11 2048) b 0 11
  let XA ⇐ addRow mask none Lm (List.replicate 10 zr ++ [K])
  let C ⇐ constLimbs (2049 * 2 ^ 320) 11
  let B1 ⇐ selLimbs isA (XA.take 11) C
  let S1a ⇐ Gen.noted "\nS1 = base + positive terms, S2 = 2049*2^320 + negative terms (11 limbs of 32"
      (Gen.noted "bits)."
      (addRow mask none B1 Hp))
  let S1 ⇐ addRow mask none (S1a.take 11) Sp
  let S2a ⇐ addRow mask none C Hn
  let S2 ⇐ addRow mask none (S2a.take 11) Sn
  return (S1.take 11, S2.take 11)

/-- The sums of the assembly fit 11 limbs. -/
private theorem cn_fit {u v w : ℕ} (hu : u < 2 ^ 340 + 2 ^ 13 * 2 ^ 320 + 2049 * 2 ^ 320)
    (hv : v < 2 ^ 344) (hw : w < 2 ^ 288) :
    (u + v) % 2 ^ (32 * 11) = u + v ∧ (u + v + w) % 2 ^ (32 * 11) = u + v + w := by
  have h : u + v + w < 2 ^ (32 * 11) :=
    lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add hu hv) hw) (by norm_num)
  exact ⟨Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) h), Nat.mod_eq_of_lt h⟩

/-- **The assembly** of `(S1, S2)` as a word program. -/
theorem gCnAsm_spec (ρ₀ : Env Γ₀) {D : PAccData} {mask one zr isA isC hneg sneg tnz Kw jw : ℕ}
    {isAb isCb hnb snb tzb : Bool} {Kv J MV M2v : ℕ} (Mh M2 : List ℕ) (hK : Kv < 2 ^ 13)
    (hJ : J < 128) (hLamJ : D.Lam.getD J 0 < 2 ^ 340) (hMn : Mh.length = 11)
    (hM22 : M2.length = 11) (hMlt : MV < 2 ^ 344) (hM23 : M2v < 2 ^ 288) :
    Spec ρ₀ (gCnAsm D mask one zr isA isC hneg sneg tnz Kw jw Mh M2)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs zr 0 ∧ Has vs isA (cnB01 isAb) ∧
        Has vs isC (cnB01 isCb) ∧ Has vs hneg (cnB01 hnb) ∧ Has vs sneg (cnB01 snb) ∧
        Has vs tnz (cnB01 tzb) ∧ Has vs Kw (ow Kv) ∧ Has vs jw (ow J) ∧ Limbs vs Mh ∧ Limbs vs M2 ∧
        lval vs Mh = MV ∧ lval vs M2 = M2v)
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 11 ∧
        lval vs o.1 = (if isAb = true then D.Lam.getD J 0 + Kv * 2 ^ 320 else 2049 * 2 ^ 320) +
          (if ((isAb || !isCb) && !hnb) = true then MV else 0) +
          (if ((isCb || (isAb && tzb)) && !snb) = true then M2v else 0) ∧
        Limbs vs o.2 ∧ o.2.length = 11 ∧
        lval vs o.2 = 2049 * 2 ^ 320 + (if ((isAb || !isCb) && hnb) = true then MV else 0) +
          (if ((isCb || (isAb && tzb)) && snb) = true then M2v else 0)) := by
  unfold gCnAsm
  refine Spec.start fun vs0 ⟨hmask, hone, hzr, hisA, hisC, hhneg, hsneg, htnz, hKwv, hj, hMl,
    hM21, hMv, hM2e⟩ => ?_
  -- what counts
  refine Spec.emit_step (w := cnB01 (!isCb))
    (fun vs hv => by
      rw [sem_xor (hisC.mono (by ext_tac)) (hone.mono (by ext_tac)), b01_xor1])
    fun notC v56 e56 hnotC => ?_
  set useH : Bool := isAb || !isCb with huseH
  refine Spec.emit_step (w := cnB01 useH)
    (fun vs hv => by rw [sem_or (hisA.mono (by ext_tac)) (hnotC.mono hv), b01_or])
    fun uH v57 e57 huH => ?_
  refine Spec.emit_step (w := cnB01 (isAb && tzb))
    (fun vs hv => by rw [sem_and (hisA.mono (by ext_tac)) (htnz.mono (by ext_tac)), b01_and])
    fun tA v58 e58 htA => ?_
  set useS : Bool := isCb || (isAb && tzb) with huseS
  refine Spec.emit_step (w := cnB01 useS)
    (fun vs hv => by rw [sem_or (hisC.mono (by ext_tac)) (htA.mono hv), b01_or])
    fun uS v59 e59 huS => ?_
  refine Spec.emit_step (w := cnB01 (!hnb))
    (fun vs hv => by rw [sem_xor (hhneg.mono (by ext_tac)) (hone.mono (by ext_tac)), b01_xor1])
    fun hpos0 v60 e60 hhpos => ?_
  refine Spec.emit_step (w := cnB01 (useH && !hnb))
    (fun vs hv => by rw [sem_and (huH.mono (by ext_tac)) (hhpos.mono hv), b01_and])
    fun hp v61 e61 hhp => ?_
  refine Spec.emit_step (w := cnB01 (useH && hnb))
    (fun vs hv => by rw [sem_and (huH.mono (by ext_tac)) (hhneg.mono (by ext_tac)), b01_and])
    fun hn v62 e62 hhn => ?_
  refine Spec.emit_step (w := cnB01 (!snb))
    (fun vs hv => by rw [sem_xor (hsneg.mono (by ext_tac)) (hone.mono (by ext_tac)), b01_xor1])
    fun spos0 v63 e63 hspos => ?_
  refine Spec.emit_step (w := cnB01 (useS && !snb))
    (fun vs hv => by rw [sem_and (huS.mono (by ext_tac)) (hspos.mono hv), b01_and])
    fun sp v64 e64 hsp => ?_
  refine Spec.emit_step (w := cnB01 (useS && snb))
    (fun vs hv => by rw [sem_and (huS.mono (by ext_tac)) (hsneg.mono (by ext_tac)), b01_and])
    fun sn v65 e65 hsn => ?_
  have hz65 : Has v65 zr 0 := hzr.mono (by ext_tac)
  have hZ11 : Limbs v65 (List.replicate 11 zr) := lrep hz65 11
  have hMh11 : (Mh ++ List.replicate 11 zr).take 11 = Mh := by
    rw [List.take_append_of_le_length hMn.ge, List.take_of_length_le hMn.le]
  dsimp only
  rw [hMh11]
  have hMl65 : Limbs v65 Mh := Limbs.mono hMl (by ext_tac)
  have hM265 : Limbs v65 M2 := Limbs.mono hM21 (by ext_tac)
  have hMv65 : lval v65 Mh = MV := by
    rw [lval_mono hMl (show Ext vs0 v65 by ext_tac)]; exact hMv
  have hM2v65 : lval v65 M2 = M2v := (lval_mono hM21 (by ext_tac)).trans hM2e
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := hp) (w := cnB01 (useH && !hnb)) Mh
      (List.replicate 11 zr) (by simp [hMn]))
    (fun vs hv => ⟨hhp.mono (by ext_tac), Limbs.mono hMl65 hv, Limbs.mono hZ11 hv⟩)
    fun Hp v66 e66 ⟨hHp1, hHp2, hHp3⟩ => ?_
  rw [b01_sel, lvz (hz65.mono e66), lval_mono hMl65 e66, hMv65] at hHp3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := hn) (w := cnB01 (useH && hnb)) Mh
      (List.replicate 11 zr) (by simp [hMn]))
    (fun vs hv => ⟨hhn.mono (by ext_tac), Limbs.mono hMl65 (by ext_tac),
      Limbs.mono hZ11 (by ext_tac)⟩)
    fun Hn v67 e67 ⟨hHn1, hHn2, hHn3⟩ => ?_
  rw [b01_sel, lvz (hz65.mono (show Ext v65 v67 by ext_tac)),
    lval_mono hMl65 (show Ext v65 v67 by ext_tac), hMv65] at hHn3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := sp) (w := cnB01 (useS && !snb)) M2
      (List.replicate 11 zr) (by simp [hM22]))
    (fun vs hv => ⟨hsp.mono (by ext_tac), Limbs.mono hM265 (by ext_tac),
      Limbs.mono hZ11 (by ext_tac)⟩)
    fun Sp v68 e68 ⟨hSp1, hSp2, hSp3⟩ => ?_
  rw [b01_sel, lvz (hz65.mono (show Ext v65 v68 by ext_tac)),
    lval_mono hM265 (show Ext v65 v68 by ext_tac), hM2v65] at hSp3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := sn) (w := cnB01 (useS && snb)) M2
      (List.replicate 11 zr) (by simp [hM22]))
    (fun vs hv => ⟨hsn.mono (by ext_tac), Limbs.mono hM265 (by ext_tac),
      Limbs.mono hZ11 (by ext_tac)⟩)
    fun Sn v69 e69 ⟨hSn1, hSn2, hSn3⟩ => ?_
  rw [b01_sel, lvz (hz65.mono (show Ext v65 v69 by ext_tac)),
    lval_mono hM265 (show Ext v65 v69 by ext_tac), hM2v65] at hSn3
  have hHpn : Hp.length = 11 := by rw [hHp2]; exact hMn
  have hHnn : Hn.length = 11 := by rw [hHn2]; exact hMn
  have hSpn : Sp.length = 11 := by rw [hSp2]; exact hM22
  have hSnn : Sn.length = 11 := by rw [hSn2]; exact hM22
  -- the bases
  refine Spec.emit_step (w := ow 11) (fun _ _ => rfl) fun c11 v70 e70 hc11 => ?_
  refine Spec.emit_step (w := ow (J * 11))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc11.mono hv), ow_mul])
    fun b v71 e71 hb => ?_
  have vb : (ow (J * 11)).toNat = 11 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.Lam 11 2048) (base := b)
      (b := ow (J * 11)) (limbTab_lt D.Lam 11 2048) 0 11
      (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun L v72 e72 ⟨hL1, hL2, hL3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hLamJ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))]
    at hL3
  have hz72 : Has v72 zr 0 := hzr.mono (by ext_tac)
  have hKw : Has v72 Kw (ow Kv) := hKwv.mono (by ext_tac)
  have hK64 : Kv < 2 ^ 64 := lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hKl : Limbs v72 (List.replicate 10 zr ++ [Kw]) :=
    Limbs.append (lrep hz72 10) (Limbs.of_has hKw (by
      rw [ow_toNat hK64]
      exact lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by norm_num))))
  have vK : lval v72 (List.replicate 10 zr ++ [Kw]) = Kv * 2 ^ 320 := by
    rw [lval_append, lvz hz72, lval_single, hKw.2, ow_toNat hK64, List.length_replicate,
      Nat.zero_add, Nat.mul_comm]
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) L
      (List.replicate 10 zr ++ [Kw]) (by simp [hL2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hL1 hv, Limbs.mono hKl hv⟩)
    fun XA v73 e73 ⟨hXA1, hXA2, hXA3⟩ => ?_
  rw [lval_mono hL1 e73, hL3, lval_mono hKl e73, vK, show (0 : BitVec 64).toNat = 0 from rfl,
    Nat.add_zero] at hXA3
  refine Spec.gen_step (constLimbs_spec ρ₀ (2049 * 2 ^ 320) 11) (fun _ _ => trivial)
    fun C v74 e74 ⟨hC1, hC2, hC3⟩ => ?_
  have hCv : 2049 * 2 ^ 320 % 2 ^ (32 * 11) = 2049 * 2 ^ 320 := Nat.mod_eq_of_lt (by norm_num)
  rw [hCv] at hC3
  have hXAn : (XA.take 11).length = 11 := by simp [hXA2, hL2]
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := isA) (w := cnB01 isAb) (XA.take 11) C
      (by rw [hXAn, hC2]))
    (fun vs hv => ⟨hisA.mono (by ext_tac), Limbs.mono (Limbs.take hXA1 11) (by ext_tac),
      Limbs.mono hC1 hv⟩)
    fun B1 v75 e75 ⟨hB1, hB2, hB3⟩ => ?_
  rw [b01_sel, lval_mono (Limbs.take hXA1 11) (show Ext v73 v75 by ext_tac), lval_take hXA1, hXA3,
    lval_mono hC1 e75, hC3] at hB3
  have hB1n : B1.length = 11 := by rw [hB2]; exact hXAn
  -- the sums
  have p320 : Kv * 2 ^ 320 < 2 ^ 13 * 2 ^ 320 :=
    Nat.mul_lt_mul_of_pos_right hK (Nat.pow_pos (by norm_num))
  have big : 2 ^ 340 + 2 ^ 13 * 2 ^ 320 + 2 ^ 344 + 2 ^ 288 + 2049 * 2 ^ 320 <
      2 ^ (32 * 11) := by norm_num
  have hLK : D.Lam.getD J 0 + Kv * 2 ^ 320 < 2 ^ 340 + 2 ^ 13 * 2 ^ 320 :=
    Nat.add_lt_add hLamJ p320
  have hmod : (D.Lam.getD J 0 + Kv * 2 ^ 320) % 2 ^ (32 * 11) = D.Lam.getD J 0 + Kv * 2 ^ 320 :=
    Nat.mod_eq_of_lt (lt_trans hLK (by norm_num))
  rw [hmod] at hB3
  set B1v := if isAb = true then D.Lam.getD J 0 + Kv * 2 ^ 320 else 2049 * 2 ^ 320 with hB1v
  have hB1lt : B1v < 2 ^ 340 + 2 ^ 13 * 2 ^ 320 + 2049 * 2 ^ 320 := by
    rw [hB1v]; split_ifs
    · exact lt_of_lt_of_le hLK (Nat.le_add_right _ _)
    · exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.pow_pos (by norm_num)) _)
  set HpV := if (useH && !hnb) = true then MV else 0 with hHpV
  set HnV := if (useH && hnb) = true then MV else 0 with hHnV
  set SpV := if (useS && !snb) = true then M2v else 0 with hSpV
  set SnV := if (useS && snb) = true then M2v else 0 with hSnV
  have hHpb : HpV < 2 ^ 344 := by
    rw [hHpV]; split_ifs
    · exact hMlt
    · exact Nat.pow_pos (by norm_num)
  have hHnb : HnV < 2 ^ 344 := by
    rw [hHnV]; split_ifs
    · exact hMlt
    · exact Nat.pow_pos (by norm_num)
  have hSpb : SpV < 2 ^ 288 := by
    rw [hSpV]; split_ifs
    · exact hM23
    · exact Nat.pow_pos (by norm_num)
  have hSnb : SnV < 2 ^ 288 := by
    rw [hSnV]; split_ifs
    · exact hM23
    · exact Nat.pow_pos (by norm_num)
  have hCb : 2049 * 2 ^ 320 < 2 ^ 340 + 2 ^ 13 * 2 ^ 320 + 2049 * 2 ^ 320 :=
    Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.pow_pos (by norm_num)) _)
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) B1 Hp
      (by rw [hB1n, hHpn]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hB1 hv,
      Limbs.mono hHp1 (by ext_tac)⟩)
    fun S1a v76 e76 ⟨ha1', ha2', ha3'⟩ => ?_
  rw [lval_mono hB1 e76, hB3, lval_mono hHp1 (show Ext v66 v76 by ext_tac), hHp3,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at ha3'
  have hS1an : (S1a.take 11).length = 11 := by simp [ha2', hB1n]
  have hS1av : lval v76 (S1a.take 11) = B1v + HpV := by
    rw [lval_take ha1', ha3']
    exact (cn_fit hB1lt hHpb hSpb).1
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) (S1a.take 11) Sp
      (by rw [hS1an, hSpn]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono (Limbs.take ha1' 11) hv,
      Limbs.mono hSp1 (by ext_tac)⟩)
    fun S1 v77 e77 ⟨h11', h12', h13'⟩ => ?_
  rw [lval_mono (Limbs.take ha1' 11) e77, hS1av, lval_mono hSp1 (show Ext v68 v77 by ext_tac),
    hSp3, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at h13'
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) C Hn
      (by rw [hC2, hHnn]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hC1 (by ext_tac),
      Limbs.mono hHn1 (by ext_tac)⟩)
    fun S2a v78 e78 ⟨hb1', hb2', hb3'⟩ => ?_
  rw [lval_mono hC1 (show Ext v74 v78 by ext_tac), hC3,
    lval_mono hHn1 (show Ext v67 v78 by ext_tac), hHn3,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at hb3'
  have hS2an : (S2a.take 11).length = 11 := by simp [hb2', hC2]
  have hS2av : lval v78 (S2a.take 11) = 2049 * 2 ^ 320 + HnV := by
    rw [lval_take hb1', hb3']
    exact (cn_fit hCb hHnb hSnb).1
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) (S2a.take 11) Sn
      (by rw [hS2an, hSnn]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono (Limbs.take hb1' 11) hv,
      Limbs.mono hSn1 (by ext_tac)⟩)
    fun S2 v79 e79 ⟨h21', h22', h23'⟩ => ?_
  rw [lval_mono (Limbs.take hb1' 11) e79, hS2av, lval_mono hSn1 (show Ext v69 v79 by ext_tac),
    hSn3, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero] at h23'
  refine Spec.ret fun vs hv => ?_
  have v1 : lval vs (S1.take 11) = B1v + HpV + SpV := by
    rw [lval_mono (Limbs.take h11' 11) (show Ext v77 vs by ext_tac), lval_take h11', h13']
    exact (cn_fit hB1lt hHpb hSpb).2
  have v2 : lval vs (S2.take 11) = 2049 * 2 ^ 320 + HnV + SnV := by
    rw [lval_mono (Limbs.take h21' 11) hv, lval_take h21', h23']
    exact (cn_fit hCb hHnb hSnb).2
  refine ⟨Limbs.mono (Limbs.take h11' 11) (by ext_tac), by simp [h12', hS1an], v1,
    Limbs.mono (Limbs.take h21' 11) hv, by simp [h22', hS2an], v2⟩

/-- The exact values of the assembly are `cnLog`: `MV` the long Horner's term, `M2v` the short
one's, `UV` the `U` it was given. -/
theorem cnLog_asm {D : PAccData} {xw Xw Tw qw MV M2v UV be mx : ℕ}
    (hbev : be = cnBe xw) (hmxv : mx = cnMx xw) (hbe : 897 ≤ be) {isAb isCb xnb tnb tzb : Bool}
    (hA : isAb = decide (0x3f70000000000000 < xw % 2 ^ 63)) (hC : isCb = decide (be < 947))
    (hxnb : xnb = decide (2 ^ 63 ≤ xw)) (htnb : tnb = decide (2 ^ 63 ≤ Tw))
    (htzb : tzb = decide (0 < Tw % 2 ^ 63)) {a1 : ℕ} {a2 : Bool}
    (haw : (a1, a2) = l64W ((l64AccRed Xw).2.2 * D.Rn.getD (l64AccRed Xw).2.1 0))
    (hMV : MV = (if isAb = true then a1 else mx * 2 ^ 96 / 2 ^ (1043 - be)) *
      l64Hor (if isAb then a2 else xnb)
        (if isAb = true then a1 else mx * 2 ^ 96 / 2 ^ (1043 - be)) D.C / 2 ^ 96)
    (hUA : isAb = true → UV = cnU Xw Tw qw % 2 ^ 256)
    (hUC : isAb = false → be < 947 → UV = mx * 2 ^ 192 / 2 ^ (979 - be))
    (hUb : isAb = true → Tw % 2 ^ 63 ≠ 0 → cnU Xw Tw qw ≤ 2 ^ 236)
    (hM2 : UV ≤ 2 ^ 236 → M2v = cnHs D (if isAb then tnb else xnb) UV)
    (hsmall : isAb = false → be ≤ 1015) :
    ((if isAb = true then D.Lam.getD (l64AccRed Xw).2.1 0 + (l64AccRed Xw).1 * 2 ^ 320
          else 2049 * 2 ^ 320) +
        (if ((isAb || !isCb) && !(if isAb then a2 else xnb)) = true then MV else 0) +
        (if ((isCb || (isAb && tzb)) && !(if isAb then tnb else xnb)) = true then M2v else 0),
      2049 * 2 ^ 320 +
        (if ((isAb || !isCb) && (if isAb then a2 else xnb)) = true then MV else 0) +
        (if ((isCb || (isAb && tzb)) && (if isAb then tnb else xnb)) = true then M2v else 0)) =
      cnLog D xw Xw Tw qw := by
  subst hbev hmxv
  have hmx : cnMx xw < 2 ^ 53 := by unfold cnMx; omega
  have hax : cnBe xw = xw % 2 ^ 63 / 2 ^ 52 := by unfold cnBe; omega
  cases isAb
  · have hc : xw % 2 ^ 63 ≤ 0x3f70000000000000 := by
      have := of_decide_eq_false hA.symm; omega
    have hb := hsmall rfl
    have hM1 : cnM1 D xw = if isCb = true then M2v else MV := by
      unfold cnM1
      dsimp only
      rw [← hxnb]
      by_cases h : cnBe xw < 947
      · have eC : isCb = true := by rw [hC]; exact decide_eq_true h
        have eU : UV = cnMx xw * 2 ^ (cnBe xw - 787) := by
          rw [hUC rfl h, show (2 : ℕ) ^ 192 = 2 ^ (cnBe xw - 787) * 2 ^ (979 - cnBe xw) by
            rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num))]
        have eUb : UV ≤ 2 ^ 236 := by
          rw [eU]
          calc cnMx xw * 2 ^ (cnBe xw - 787) ≤ 2 ^ 53 * 2 ^ 160 :=
                Nat.mul_le_mul hmx.le (Nat.pow_le_pow_right (by norm_num) (by omega))
            _ ≤ 2 ^ 236 := by
                rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
        rw [ite_eq_left h, ite_eq_left eC, hM2 eUb, eU]
        rfl
      · have eC : ¬ isCb = true := by rw [hC, decide_eq_true_eq]; exact h
        have ea : cnMx xw * 2 ^ 96 / 2 ^ (1043 - cnBe xw) = cnMx xw * 2 ^ (cnBe xw - 947) := by
          rw [show (2 : ℕ) ^ 96 = 2 ^ (cnBe xw - 947) * 2 ^ (1043 - cnBe xw) by
            rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (Nat.pow_pos (by norm_num))]
        rw [ite_eq_right h, ite_eq_right eC, hMV, ite_eq_right Bool.false_ne_true,
          ite_eq_right Bool.false_ne_true, ea]
    unfold cnLog
    rw [ite_eq_left hc]
    dsimp only
    rw [hM1, hxnb]
    by_cases hs : 2 ^ 63 ≤ xw
    · rw [ite_eq_left hs, decide_eq_true hs]
      cases isCb <;> simp
    · rw [ite_eq_right hs, decide_eq_false hs]
      cases isCb <;> simp
  · have hc : 0x3f70000000000000 < xw % 2 ^ 63 := of_decide_eq_true hA.symm
    have eC : isCb = false := by
      rw [hC]; exact decide_eq_false (by omega)
    have hS : paLog D Xw = ((l64AccRed Xw).1 * 2 ^ 320 + D.Lam.getD (l64AccRed Xw).2.1 0 +
        (if a2 = true then 0 else MV), 2049 * 2 ^ 320 + (if a2 = true then MV else 0)) := by
      rw [hMV]
      unfold paLog
      dsimp only
      rw [← haw]
      rfl
    unfold cnLog
    rw [ite_eq_right (not_le.2 hc)]
    dsimp only
    rw [hS, eC]
    by_cases ht : Tw % 2 ^ 63 = 0
    · have et : tzb = false := by rw [htzb]; exact decide_eq_false (by omega)
      rw [ite_eq_left ht, et]
      cases a2 <;> simp [Nat.add_comm]
    · have et : tzb = true := by rw [htzb]; exact decide_eq_true (by omega)
      have hb := hUb rfl ht
      have eU : UV = cnU Xw Tw qw := by
        rw [hUA rfl]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt hb
          (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
      have hM := hM2 (by rw [eU]; exact hb)
      rw [eU, ite_eq_left rfl, htnb] at hM
      rw [ite_eq_right ht, ← hM, et, htnb]
      by_cases hs : 2 ^ 63 ≤ Tw
      · rw [ite_eq_left hs, decide_eq_true hs]
        cases a2 <;> simp [Nat.add_comm]
      · rw [ite_eq_right hs, decide_eq_false hs]
        cases a2 <;> simp [Nat.add_comm]

end Mathri.Compoundn
