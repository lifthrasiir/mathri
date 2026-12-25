/-
`compoundn_cr`'s `(S1, S2)` (`Mathri.Compoundn.cnLog`) as a straight-line word program (`gCnLogB`,
called as a C function by `gCnLog`), on the words of `x`, `X`, `T` and `qw`. The three arms share one long Horner and one short one,
fed by selections:

    pow's reduction of X (`gRed`) and `w` (`gW`); arm B's `a = |x|·2^128` (`gShrV`)
    the long Horner (`gHorN`, 34 terms) on `a` and its sign: arm A's `w` or arm B's `x`;
        Mh = ⌊a·H/2^96⌋ (`pow`'s `gPLog` steps)
    arm C's `U = |x|·2^288`, arm A's `U = ⌊mT·rcp(mX·2^11)/2^s⌋` (`gRcp`, `gShrV`);
        the short Horner (`gCnHs`) on the selected `U` and sign: M2
    S1 = base + [Mh, sign +]·Mh + [M2, sign +]·M2, S2 = 2049·2^320 + the negative ones, with
        base = Lam[j] + K·2^320 (arm A) or 2049·2^320 (arms B, C); Mh counts in arms A, B,
        M2 in arm C and in arm A for T ≠ 0
-/
module

public import Mathri.IR.LinShrV
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.Log2.F64.CR.LinRed
public import Mathri.Rootn.F64.CR.LinRcp
public import Mathri.Compoundn.F64.CR.Log
public import Mathri.Compoundn.F64.CR.LinHs
public import Mathri.Compoundn.F64.CR.LinArms
public import Mathri.Compoundn.F64.CR.LinAsm
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2 Mathri.Rootn FloatLib.Floats

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `S1`, `S2` (11 limbs each), the mask and the word `1`, from the words `xw`, `Xw`, `Tw`, `qw`. -/
def gCnLogB (D : PAccData) (xw Xw Tw qw : ℕ) : Gen (List ℕ × List ℕ × ℕ × ℕ) := do
  let mask ⇐ Gen.noted "log2(1 + x) as a difference S1 - S2 scaled by 2^320, for 2^-126 <= |x|. Three"
      (Gen.noted "cases share one long and one short Horner, fed by selections."
      (Gen.emit (.const 0xffffffff)))
  let one ⇐ Gen.emit (.const 1)
  let zr ⇐ Gen.emit (.const 0)
  -- the arms
  let cA ⇐ Gen.noted "\nThe cases: isA for |x| > 2^-8, isC for |x| < 2^-76, in between otherwise."
      (Gen.emit (.const 0x7fffffffffffffff))
  let ax ⇐ Gen.emit (.and xw cA)
  let cB ⇐ Gen.emit (.const 0x3f70000000000000)
  let isA ⇐ Gen.emit (.ltu cB ax)
  let be ⇐ Gen.emit (.shr ax 52)
  let c947 ⇐ Gen.emit (.const (ow 947))
  let isC ⇐ Gen.emit (.ltu be c947)
  let xneg ⇐ Gen.noted "Sign and significand of x, as two limbs." (Gen.emit (.shr xw 63))
  let cF ⇐ Gen.emit (.const 0xfffffffffffff)
  let f ⇐ Gen.emit (.and ax cF)
  let cH ⇐ Gen.emit (.const 0x10000000000000)
  let mx ⇐ Gen.emit (.or f cH)
  let mlo ⇐ Gen.emit (.and mx mask)
  let mhi ⇐ Gen.emit (.shr mx 32)
  let c511 ⇐ Gen.emit (.const (ow 511))
  -- arm A: pow's reduction of X and `w`
  let r ⇐ Gen.noted "\nFor |x| > 2^-8: the reduction of X = 1 + x as in log2, and the reduced argument"
      (Gen.noted "w."
      (gRed Xw))
  let w ⇐ gW mask one D.Rn r.2.1 r.2.2
  -- arm B: `a = mx·2^(be - 947)` = ⌊mx·2^96/2^(1043 - be)⌋
  let H ⇐ gCnH D mask one zr isA be xneg mlo mhi c511 w.1 w.2
  -- arms C and A: `U`
  let U ⇐ Gen.noted "\nThe argument U of the short Horner and its term M2."
      (gCnU mask one zr isA be cF cH cA c511 mlo mhi xneg Xw Tw qw)
  let M2 ⇐ gCnHs D mask one U.2.1 U.1
  let S ⇐ Gen.noted "\nAdd up S1 and S2."
      (gCnAsm D mask one zr isA isC H.1 U.2.1 U.2.2 r.1 r.2.1 H.2 M2)
  return (S.1, S.2, mask, one)

/-- **`(S1, S2)` as a word program**, for `x` in the accurate path's domain (`CnWords`). -/
private theorem gCnLogB_spec (ρ₀ : Env Γ₀) {D : PAccData} (hD : PAccOK D) (hL : paLinOK D = true)
    {xb Xb Tb qb : ℕ}
    {x : FloatLib.Floats.Binary64} {xw Xw Tw qw : ℕ} (hxw : xw = ExecFloat.Binary.toNatBits x)
    (hx : Mathri.F64.Fin64 x) (h1 : -1 < Mathri.F64.val x) (h2 : 1 / 2 ^ 126 ≤ |Mathri.F64.val x|)
    (hw : CnWords x Xw Tw qw) (hqw : qw < 2 ^ 64)
    (hP : (l64W ((l64AccRed Xw).2.2 * D.Rn.getD (l64AccRed Xw).2.1 0)).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gCnLogB D xb Xb Tb qb)
      (fun vs => Has vs xb (ow xw) ∧ Has vs Xb (ow Xw) ∧ Has vs Tb (ow Tw) ∧ Has vs qb (ow qw))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 11 ∧ lval vs o.1 = (cnLog D xw Xw Tw qw).1 ∧
        Limbs vs o.2.1 ∧ o.2.1.length = 11 ∧ lval vs o.2.1 = (cnLog D xw Xw Tw qw).2 ∧
        Has vs o.2.2.1 0xffffffff ∧ Has vs o.2.2.2 1) := by
  have hL' := hL
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hL'
  have hT := hL'.1.1.1.1
  have hH := hL'.1.1.1.2
  have hHL := hL'.1.1.2
  obtain ⟨X, T, fX, fT, hXw, hTw, hXT, hX0, hTX, hXn, hX63, hBe, heXX0, hTn⟩ := cn_facts hx h1 h2 hw
  obtain ⟨-, -, hq⟩ := hw
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Xw
  have hxw64 : xw < 2 ^ 64 := by rw [hxw]; exact Mathri.F64.toNatBits_lt64 x
  have hX64 : Xw < 2 ^ 64 := by rw [hXw]; exact Mathri.F64.toNatBits_lt64 X
  have hT64 : Tw < 2 ^ 64 := by rw [hTw]; exact Mathri.F64.toNatBits_lt64 T
  set ax := xw % 2 ^ 63 with hax
  have hax64 : ax < 2 ^ 64 := by omega
  set be := cnBe xw with hbe
  have hbeax : ax / 2 ^ 52 = be := by rw [hax, hbe]; unfold cnBe; omega
  have hbe2 : be < 2048 := by rw [hbe]; unfold cnBe; omega
  set mx := cnMx xw with hmx
  have hmx53 : mx < 2 ^ 53 ∧ 2 ^ 52 ≤ mx := by rw [hmx]; unfold cnMx; omega
  -- the value of `x` from its word
  have hxa : 2 ^ 52 ≤ ax ∧ |Mathri.F64.val x| = (mx : ℝ) * 2 ^ ((be : ℤ) - 1075) := by
    have hn : 2 ^ 52 ≤ ax := by
      by_contra hc
      have h3 := (Mathri.F64.word_cmp hx (c := 2 ^ 52) le_rfl).1 (by rw [← hxw]; omega)
      have h4 : Mathri.F64.wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by
        unfold Mathri.F64.wordAbs; norm_num
      have h5 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 126 := by
        have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-126 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact this.trans (by norm_num)
      exact absurd h2 (not_le.2 (h3.trans_le (h4.le.trans h5)))
    refine ⟨hn, ?_⟩
    have he : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 0 := by rw [← hxw]; omega
    rw [Mathri.F64.val_of_word x hx he, ← hxw, abs_mul, abs_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (((xw / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075))]
    have e : |(if xw / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [e, one_mul]; rfl
  have hbe897 : 897 ≤ be := by
    by_contra hc
    have hz : (2 : ℝ) ^ ((be : ℤ) - 1075) ≤ 2 ^ (-179 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 := mul_lt_mul_of_pos_right (show (mx : ℝ) < 2 ^ 53 by exact_mod_cast hmx53.1)
      (show (0 : ℝ) < 2 ^ ((be : ℤ) - 1075) by positivity)
    have h4 := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
    have e : (2 : ℝ) ^ 53 * 2 ^ (-179 : ℤ) = 1 / 2 ^ 126 := by norm_num
    rw [← hxa.2] at h3
    rw [e] at h4
    linarith only [h2, h3, h4]
  -- arms C and B: `|x| ≤ 2^-8`
  have hsmall : ¬ 0x3f70000000000000 < ax → be ≤ 1015 ∧ mx * 2 ^ (be - 947) ≤ 2 ^ 120 := by
    intro hc
    have hbe' : be ≤ 1015 := by rw [← hbeax]; omega
    refine ⟨hbe', ?_⟩
    by_cases hb : be ≤ 1014
    · calc mx * 2 ^ (be - 947) ≤ 2 ^ 53 * 2 ^ 67 :=
            Nat.mul_le_mul hmx53.1.le (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ 120 := by rw [← pow_add]
    have hax' : ax = 0x3f70000000000000 := by
      have : ax / 2 ^ 52 = 1015 := by omega
      omega
    have hm : mx = 2 ^ 52 := by
      have : xw % 2 ^ 52 = 0 := by omega
      rw [hmx]; unfold cnMx; omega
    rw [hm, show be = 1015 by omega]
    norm_num
  unfold gCnLogB
  refine Spec.start fun vs0 ⟨hhx, hhX, hhT, hhq⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask v1 e1 hmask => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one v2 e2 hone => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr v3 e3 hzr => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun cA v4 e4 hcA => ?_
  refine Spec.emit_step (w := ow ax)
    (fun vs hv => by rw [sem_and (hhx.mono (by ext_tac)) (hcA.mono hv), ow_and63 hxw64])
    fun axw v5 e5 haxw => ?_
  refine Spec.emit_step (w := 0x3f70000000000000) (fun _ _ => rfl) fun cB v6 e6 hcB => ?_
  set isAb : Bool := decide (0x3f70000000000000 < ax) with hisAb
  refine Spec.emit_step (w := cnB01 isAb)
    (fun vs hv => by
      rw [sem_ltu (hcB.mono hv) (haxw.mono (by ext_tac)), ow_toNat hax64,
        show (0x3f70000000000000 : BitVec 64).toNat = 0x3f70000000000000 from rfl, b01_ite])
    fun isA v7 e7 hisA => ?_
  refine Spec.emit_step (w := ow be)
    (fun vs hv => by rw [sem_shr (haxw.mono (by ext_tac)), ow_shr hax64, hbeax])
    fun bew v8 e8 hbew => ?_
  refine Spec.emit_step (w := ow 947) (fun _ _ => rfl) fun c947 v9 e9 hc947 => ?_
  set isCb : Bool := decide (be < 947) with hisCb
  refine Spec.emit_step (w := cnB01 isCb)
    (fun vs hv => by
      rw [sem_ltu (hbew.mono (by ext_tac)) (hc947.mono hv), ow_toNat (by omega),
        ow_toNat (by norm_num), b01_ite])
    fun isC v10 e10 hisC => ?_
  set xnb : Bool := decide (2 ^ 63 ≤ xw) with hxnb
  refine Spec.emit_step (w := cnB01 xnb)
    (fun vs hv => by
      rw [sem_shr (hhx.mono (by ext_tac)), ow_shr hxw64]
      have : xw / 2 ^ 63 = if xnb = true then 1 else 0 := by
        rw [hxnb]
        by_cases h : 2 ^ 63 ≤ xw
        · rw [decide_eq_true h, ite_eq_left rfl]; omega
        · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; omega
      rw [this])
    fun xneg v11 e11 hxneg => ?_
  refine Spec.emit_step (w := 0xfffffffffffff) (fun _ _ => rfl) fun cF v12 e12 hcF => ?_
  refine Spec.emit_step (w := ow (ax % 2 ^ 52))
    (fun vs hv => by rw [sem_and (haxw.mono (by ext_tac)) (hcF.mono hv), ow_and52 hax64])
    fun f v13 e13 hf => ?_
  refine Spec.emit_step (w := 0x10000000000000) (fun _ _ => rfl) fun cH v14 e14 hcH => ?_
  have emx : 2 ^ 52 + ax % 2 ^ 52 = mx := by rw [hax, hmx]; unfold cnMx; omega
  refine Spec.emit_step (w := ow mx)
    (fun vs hv => by
      rw [sem_or (hf.mono (by ext_tac)) (hcH.mono hv), ow_or52 (Nat.mod_lt _ (by norm_num)), emx])
    fun mxw v15 e15 hmxw => ?_
  refine Spec.emit_step (w := ow (mx % 2 ^ 32))
    (fun vs hv => by
      rw [sem_and (hmxw.mono (by ext_tac)) (hmask.mono (by ext_tac)), ow_and32 (by omega)])
    fun mlo v16 e16 hmlo => ?_
  refine Spec.emit_step (w := ow (mx / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hmxw.mono (by ext_tac)), ow_shr (by omega)])
    fun mhi v17 e17 hmhi => ?_
  refine Spec.emit_step (w := ow 511) (fun _ _ => rfl) fun c511 v18 e18 hc511 => ?_
  -- arm A: `pow`'s reduction of `X`
  refine Spec.gen_step (gRed_spec ρ₀ hX64) (fun vs hv => hhX.mono (by ext_tac))
    fun r v19 e19 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gW_spec ρ₀ (mask := mask) (one := one) (Rn := D.Rn) hJ hZ (hT _ hJ).1 hP)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hr2.mono hv, hr3.mono hv⟩)
    fun w v20 e20 ⟨hw1, hw2, hw3, hw4⟩ => ?_
  set aw := l64W ((l64AccRed Xw).2.2 * D.Rn.getD (l64AccRed Xw).2.1 0) with haw
  refine Spec.gen_step (gCnH_spec ρ₀ (D := D) hH hHL (mask := mask) (one := one) (zr := zr)
      (isA := isA) (be := bew) (xneg := xneg) (mlo := mlo) (mhi := mhi) (c511 := c511)
      (aw2 := w.2) (isAb := isAb) (xnb := xnb) (a2 := aw.2) (bev := be) (mx := mx) (a1 := aw.1)
      w.1 hbe897 hbe2 hmx53.1
      (fun h => hsmall (by rw [hisAb] at h; exact of_decide_eq_false h)) hP hw2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hzr.mono (by ext_tac),
      hisA.mono (by ext_tac), hbew.mono (by ext_tac), hxneg.mono (by ext_tac),
      hmlo.mono (by ext_tac), hmhi.mono (by ext_tac), hc511.mono (by ext_tac),
      Limbs.mono hw1 hv, (lval_mono hw1 hv).trans hw3, hw4.mono hv⟩)
    fun H v21 e21 ⟨hH1, hH2, hH3, hH4, hMlt⟩ => ?_
  refine Spec.gen_step (gCnU_spec ρ₀ (mask := mask) (one := one) (zr := zr) (isA := isA)
      (be := bew) (cF := cF) (cH := cH) (cA := cA) (c511 := c511) (mlo := mlo) (mhi := mhi)
      (xneg := xneg) (Xb := Xb) (Tb := Tb) (qb := qb) (isAb := isAb) (xnb := xnb) (bev := be)
      (mx := mx) (Xw := Xw) (Tw := Tw) (qw := qw) hmx53.1 hX64 hX63 hT64 hqw hBe hq)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hzr.mono (by ext_tac),
      hisA.mono (by ext_tac), hbew.mono (by ext_tac), hcF.mono (by ext_tac),
      hcH.mono (by ext_tac), hcA.mono (by ext_tac), hc511.mono (by ext_tac),
      hmlo.mono (by ext_tac), hmhi.mono (by ext_tac), hxneg.mono (by ext_tac),
      hhX.mono (by ext_tac), hhT.mono (by ext_tac), hhq.mono (by ext_tac)⟩)
    fun U v22 e22 ⟨hU1, hU2, hU3, hsneg, htnz⟩ => ?_
  set tnb : Bool := decide (2 ^ 63 ≤ Tw) with htnb
  set tzb : Bool := decide (0 < Tw % 2 ^ 63) with htzb
  set snb : Bool := if isAb then tnb else xnb with hsnb
  refine Spec.gen_step (gCnHs_spec ρ₀ hD (mask := mask) (one := one) (neg := U.2.1) (nb := snb)
      U.1 hU2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hsneg.mono hv,
      Limbs.mono hU1 hv⟩)
    fun M2 v23 e23 ⟨hM21, hM22, hM23, hM24⟩ => ?_
  rw [lval_mono hU1 e23] at hM24
  set hnb : Bool := if isAb then aw.2 else xnb with hhnb
  refine Spec.gen_step (gCnAsm_spec ρ₀ (D := D) (mask := mask) (one := one) (zr := zr)
      (isAb := isAb) (isCb := isCb) (hnb := hnb) (snb := snb) (tzb := tzb)
      (Kv := (l64AccRed Xw).1) (J := (l64AccRed Xw).2.1) (MV := lval v21 H.2)
      (M2v := lval v23 M2) (Kw := r.1) (jw := r.2.1) H.2 M2 hK hJ (hT _ hJ).2 hH3 hM22
      (by rw [hH4]; exact hMlt) hM23)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hzr.mono (by ext_tac),
      hisA.mono (by ext_tac), hisC.mono (by ext_tac), hH1.mono (by ext_tac),
      hsneg.mono (by ext_tac), htnz.mono (by ext_tac), hr1.mono (by ext_tac),
      hr2.mono (by ext_tac), Limbs.mono hH2 (by ext_tac), Limbs.mono hM21 hv,
      lval_mono hH2 (by ext_tac), lval_mono hM21 hv⟩)
    fun S v24 e24 ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  have key := cnLog_asm (D := D) (xw := xw) (Xw := Xw) (Tw := Tw) (qw := qw)
    (MV := lval v21 H.2) (M2v := lval v23 M2) (UV := lval v22 U.1) (isAb := isAb) (isCb := isCb)
    (xnb := xnb) (tnb := tnb) (tzb := tzb) (a1 := aw.1) (a2 := aw.2) (be := be) (mx := mx)
    hbe hmx hbe897 (by rw [hisAb]) hisCb
    hxnb htnb htzb (Prod.mk.eta.trans haw) hH4
    (fun h => by rw [hU3, ite_eq_left h])
    (fun h h' => by
      have e : ¬ isAb = true := by rw [h]; exact Bool.false_ne_true
      have h'' : be < 947 := h'
      have hsCv : ((ow 979 - ow be) &&& ow 511).toNat = 979 - be := by
        rw [ow_sub (by omega) (by norm_num), show ow 511 = ow (2 ^ 9 - 1) from rfl,
          ow_and (by omega) (by norm_num), ow_toNat (by omega)]
        omega
      rw [hU3, ite_eq_right e, hsCv])
    (fun h ht => by
      have h3 : 1 / 256 < |Mathri.F64.val x| := by
        have h8 : Mathri.F64.wordAbs 0x3f70000000000000 = 1 / 256 := by
          unfold Mathri.F64.wordAbs; norm_num
        have hcmp := Mathri.F64.word_cmp hx (c := 0x3f70000000000000) (by norm_num)
        rw [h8, ← hxw] at hcmp
        rw [hisAb] at h
        exact hcmp.2.2 (of_decide_eq_true h)
      have hXn' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits X % 2 ^ 63 := by rw [← hXw]; exact hXn
      have hTn' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits T % 2 ^ 63 := by
        rw [← hTw]; exact hTn h3 ht
      have := (cnU_bound fX fT hXn' hX0 hTn' hTX (qw := qw) (by rw [← hXw]; exact hq)).2
      rwa [← hXw, ← hTw] at this)
    (fun h => by rw [← hsnb]; exact hM24 h)
    (fun h => by
      rw [hisAb] at h
      exact (hsmall (of_decide_eq_false h)).1)
  rw [← hsnb, ← hhnb] at key
  refine ⟨Limbs.mono hS1 hv, hS2, (lval_mono hS1 hv).trans (hS3.trans (congrArg Prod.fst key)),
    Limbs.mono hS4 hv, hS5, (lval_mono hS4 hv).trans (hS6.trans (congrArg Prod.snd key)),
    hmask.mono (by ext_tac), hone.mono (by ext_tac)⟩

/-- `gCnLogB` as a call of the C function `compoundn_accurate_log`, which every accurate path of
`compoundn` shares. -/
def gCnLog (D : PAccData) (xw Xw Tw qw : ℕ) : Gen (List ℕ × List ℕ × ℕ × ℕ) := do
  let S ← Gen.call "compoundn_accurate_log" .dontCare 4
    (do
      let k ← gCnLogB D 0 1 2 3
      return k.1 ++ k.2.1) [xw, Xw, Tw, qw] (params := ["wx", "wX", "wT", "wq"])
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let one ⇐ Gen.emit (.const 1)
  return (S.take 11, S.drop 11, mask, one)

/-- **`(S1, S2)` as a word program**, for `x` in the accurate path's domain (`CnWords`). -/
theorem gCnLog_spec (ρ₀ : Env Γ₀) {D : PAccData} (hD : PAccOK D) (hL : paLinOK D = true)
    {xb Xb Tb qb : ℕ}
    {x : FloatLib.Floats.Binary64} {xw Xw Tw qw : ℕ} (hxw : xw = ExecFloat.Binary.toNatBits x)
    (hx : Mathri.F64.Fin64 x) (h1 : -1 < Mathri.F64.val x) (h2 : 1 / 2 ^ 126 ≤ |Mathri.F64.val x|)
    (hw : CnWords x Xw Tw qw) (hqw : qw < 2 ^ 64)
    (hP : (l64W ((l64AccRed Xw).2.2 * D.Rn.getD (l64AccRed Xw).2.1 0)).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gCnLog D xb Xb Tb qb)
      (fun vs => Has vs xb (ow xw) ∧ Has vs Xb (ow Xw) ∧ Has vs Tb (ow Tw) ∧ Has vs qb (ow qw))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 11 ∧ lval vs o.1 = (cnLog D xw Xw Tw qw).1 ∧
        Limbs vs o.2.1 ∧ o.2.1.length = 11 ∧ lval vs o.2.1 = (cnLog D xw Xw Tw qw).2 ∧
        Has vs o.2.2.1 0xffffffff ∧ Has vs o.2.2.2 1) := by
  have hbody : Spec (Γ₀ := []) .nil (do
      let k ← gCnLogB D 0 1 2 3
      return k.1 ++ k.2.1)
      (fun vs => Has vs 0 (ow xw) ∧ Has vs 1 (ow Xw) ∧ Has vs 2 (ow Tw) ∧ Has vs 3 (ow qw))
      (fun o vs => Limbs vs o ∧ o.length = 22 ∧ lval vs (o.take 11) = (cnLog D xw Xw Tw qw).1 ∧
        lval vs (o.drop 11) = (cnLog D xw Xw Tw qw).2) := by
    refine Spec.start fun vs0 h => ?_
    refine Spec.gen_step (gCnLogB_spec .nil hD hL hxw hx h1 h2 hw hqw hP)
      (fun vs hv => ⟨h.1.mono hv, h.2.1.mono hv, h.2.2.1.mono hv, h.2.2.2.mono hv⟩)
      fun k vs1 e1 ⟨hk1, hk2, hk3, hk4, hk5, hk6, _⟩ => Spec.ret fun vs hv => ?_
    refine ⟨Limbs.append (Limbs.mono hk1 hv) (Limbs.mono hk4 hv), by simp [hk2, hk5], ?_, ?_⟩
    · rw [← hk2, List.take_left, lval_mono hk1 hv, hk3]
    · rw [← hk2, List.drop_left, lval_mono hk4 hv, hk6]
  have hcall : Spec ρ₀ (Gen.call "compoundn_accurate_log" .dontCare 4
      (do
        let k ← gCnLogB D 0 1 2 3
        return k.1 ++ k.2.1) [xb, Xb, Tb, qb] (params := ["wx", "wX", "wT", "wq"]))
      (fun vs => Has vs xb (ow xw) ∧ Has vs Xb (ow Xw) ∧ Has vs Tb (ow Tw) ∧ Has vs qb (ow qw))
      (fun o vs => Limbs vs o ∧ o.length = 22 ∧ lval vs (o.take 11) = (cnLog D xw Xw Tw qw).1 ∧
        lval vs (o.drop 11) = (cnLog D xw Xw Tw qw).2) := by
    refine Spec.conseq (Spec.call hbody rfl) (fun vs ⟨a, b, c, d⟩ => ⟨fun i hi => ?_, ?_⟩)
      fun o vs ⟨cw, _, ⟨hq1, hq2, hq3, hq4⟩, hl, hk⟩ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      exacts [a.1, b.1, c.1, d.1]
    · exact ⟨⟨by simp, a.2⟩, ⟨by simp, b.2⟩, ⟨by simp, c.2⟩, ⟨by simp, d.2⟩⟩
    · have hl22 := hl.trans hq2
      refine ⟨Limbs.reidx hl hq1 hk, hl22, ?_, ?_⟩
      · rw [← hq3]
        refine lval_reidx (by simp [hl]) fun i hi => ?_
        simp only [List.length_take] at hi
        have := (hk i (by omega)).2
        simpa [List.getD_eq_getElem?_getD, List.getElem?_take, show i < 11 by omega] using this
      · rw [← hq4]
        refine lval_reidx (by simp [hl]) fun i hi => ?_
        simp only [List.length_drop] at hi
        have := (hk (11 + i) (by omega)).2
        simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this
  unfold gCnLog
  refine Spec.start fun vs0 h => ?_
  refine Spec.gen_step hcall
    (fun vs hv => ⟨h.1.mono hv, h.2.1.mono hv, h.2.2.1.mono hv, h.2.2.2.mono hv⟩)
    fun S vs1 e1 ⟨hS1, hS2, hS3, hS4⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs2 e2 hm => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs3 e3 ho => Spec.ret fun vs hv => ?_
  have hT := Limbs.take hS1 11
  have hD := Limbs.drop hS1 11
  exact ⟨Limbs.mono hT (by ext_tac), by simp [hS2], by rw [lval_mono hT (by ext_tac), hS3],
    Limbs.mono hD (by ext_tac), by simp [hS2], by rw [lval_mono hD (by ext_tac), hS4],
    hm.mono (by ext_tac), ho.mono hv⟩

end Mathri.Compoundn
