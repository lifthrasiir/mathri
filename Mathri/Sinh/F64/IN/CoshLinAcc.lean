/-
The accurate path of the binary64 `cosh_in` as one straight-line word program (`gChAccIn`): that of
`mathri_cosh_cr` (`Mathri.Sinh.gChAcc`) with the output of `exp2_in` (`Mathri.Exp2.gOutIn`), the
truncation of `N = 2^128 + R` with the bit 63 set when `R ≠ 0` (`gChAccIn_spec`); the IR program
(`chAccInIR`) keeps the low 63 bits, and runs as the cold C function `cosh_accurate_in`
(`chAccInCall`).
-/
module

public import Mathri.Sinh.F64.CR.LinCall
public import Mathri.Exp2.F64.IN.LinOut
import Mathri.F64.Interval
import Mathri.Sinh.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of the accurate path of `cosh_in`, before the mask of its top bit. -/
def chAccInW (D : A64Data) (Yp Yn : ℕ) : ℕ :=
  a64OutIn (chR (chT D Yp Yn)) (chIE Yp (chT D Yp Yn))

/-- The accurate path of `cosh_in`, from the word `xb` of `a = |x|`: that of `cr` with the output
of `exp2_in` (`Mathri.Exp2.gOutIn`). -/
def gChAccIn (I : ℕ) (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let Yp ⇐ Gen.noted
    "Accurate path of cosh_in, a = |x|. Exp reduction of a and -a: Y = 2^ie 2^f, 128 fraction bits"
    (gRedEY I xb)
  let sg ⇐ Gen.emit (.const 0x8000000000000000)
  let xn ⇐ Gen.emit (.add xb sg)
  let Yn ⇐ gRedEY I xn
  let op ⇐ Gen.noted "\nSplit Y into table index, fraction and exponent; R = 2^f kernel (a, -a)"
    (gSplit Yp)
  let Rp ⇐ gKer D op.1 op.2.1
  let oN ⇐ gSplit Yn
  let Rn ⇐ gKer D oN.1 oN.2.1
  let t ⇐ Gen.noted "\nN- = R- + 2^128: e^-a mantissa with leading 1" (constLimbs (2 ^ 128) 6)
  let Nn ⇐ gAdd c Rn t
  let d ⇐ Gen.noted "Align e^-a to e^a: shift right by d = ie+ - ie-, as a product by 2^(160 - d)"
    (gSubW c op.2.2 oN.2.2)
  let k ⇐ Gen.emit (.const 160)
  let s ⇐ gSubW c k d
  let P ⇐ gPow2 c s 6
  let Sh ⇐ gMulShr c Nn P 5 0 6
  let T ⇐ Gen.noted "T = R+ + (N- >> d)" (gAdd c Rp Sh)
  let big ⇐ Gen.emit (.ltu c.2.2 (T.getD 4 0))
  let Tl ⇐ Gen.noted
    "T >= 2^128 (the sum reached the next binade): use (T - 2^128) / 2 and exponent + 1"
    (gShr c (T.take 4) 0 1 4)
  let R ⇐ selLimbs big (Tl ++ [c.2.2, c.2.2]) (T.take 6)
  let ie1 ⇐ Gen.emit (.sub op.2.2 c.2.1)
  let ie ⇐ Gen.emit (.add ie1 big)
  gOutIn R ie

/-- **The accurate path of `cosh_in` as a word program**: it computes the word `chAccInW D Y⁺ Y⁻`. -/
theorem gChAccIn_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64LinOK D = true)
    {xb W : ℕ} (hW : W < 2 ^ 63) (hE : 967 ≤ W / 2 ^ 52 % 2048) (hE' : W / 2 ^ 52 % 2048 ≤ 1032)
    (hYp : ae64Red I W < 2 ^ 140) (hYn : ae64Red I (W + 2 ^ 63) < 2 ^ 140)
    (hp1 : 1 ≤ ae64Red I W / 2 ^ 128)
    (hT : chT D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) < 2 ^ 129)
    (hie : 973 ≤ chIE (ae64Red I W) (chT D (ae64Red I W) (ae64Red I (W + 2 ^ 63))))
    (hie' : chIE (ae64Red I W) (chT D (ae64Red I W) (ae64Red I (W + 2 ^ 63))) ≤ 3071) :
    Spec ρ₀ (gChAccIn I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (chAccInW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))))) := by
  set Yp := ae64Red I W with hYpd
  set Yn := ae64Red I (W + 2 ^ 63) with hYnd
  have hWn : W + 2 ^ 63 < 2 ^ 64 := by omega
  unfold gChAccIn
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  -- the two reductions
  refine Spec.gen_step (gRedEY_spec ρ₀ (xb := xb) (W := ow W) hI (by rw [ow_toNat (by omega)]; exact hE)
      (by rw [ow_toNat (by omega)]; exact hE'))
    (fun vs hv => hx.mono (by ext_tac)) fun Yp' vs2 e2 ⟨hY1, hY2, hY3⟩ => ?_
  rw [ow_toNat (by omega)] at hY3
  refine Spec.emit_step (w := ow (2 ^ 63)) (fun _ _ => rfl) fun sg vs3 e3 hsg => ?_
  refine Spec.emit_step (w := ow (W + 2 ^ 63))
    (fun vs hv => by rw [sem_add (hx.mono (by ext_tac)) (hsg.mono hv), ow_add]) fun xn vs4 e4 hxn => ?_
  refine Spec.gen_step (gRedEY_spec ρ₀ (xb := xn) (W := ow (W + 2 ^ 63)) hI
      (by rw [ow_toNat hWn, exp_neg_word W]; exact hE)
      (by rw [ow_toNat hWn, exp_neg_word W]; exact hE'))
    (fun vs hv => hxn.mono hv) fun Yn' vs5 e5 ⟨hN1, hN2, hN3⟩ => ?_
  rw [ow_toNat hWn] at hN3
  -- the two kernels
  refine Spec.gen_step (gSplit_spec ρ₀ Yp' (YV := Yp) hYp.le)
    (fun vs hv => ⟨Limbs.mono hY1 (by ext_tac), hY2, by rw [lval_mono hY1 (by ext_tac)]; exact hY3⟩)
    fun op vs6 e6 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (I := Yp / 2 ^ 122 % 64) (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun Rp vs7 e7 ⟨hRp1, hRp2, hRp3, hRp4⟩ => ?_
  rw [lval_mono hU1 e7, hU3] at hRp3
  refine Spec.gen_step (gSplit_spec ρ₀ Yn' (YV := Yn) hYn.le)
    (fun vs hv => ⟨Limbs.mono hN1 (by ext_tac), hN2, by rw [lval_mono hN1 (by ext_tac)]; exact hN3⟩)
    fun oN vs8 e8 ⟨hV1, hV2, hV3, hj0, hje0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hV2 (I := Yn / 2 ^ 122 % 64) (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hV1 hv, by rw [lval_mono hV1 hv, hV3]; exact Nat.mod_lt _ (by positivity),
      hj0.mono hv⟩)
    fun Rn vs9 e9 ⟨hRn1, hRn2, hRn3, hRn4⟩ => ?_
  rw [lval_mono hV1 e9, hV3] at hRn3
  set vRp := a64R D (Yp / 2 ^ 122 % 64) (Yp % 2 ^ 122) with hvRp
  set vRn := a64R D (Yn / 2 ^ 122 % 64) (Yn % 2 ^ 122) with hvRn
  have lRp : LV vs9 Rp 6 vRp := ⟨Limbs.mono hRp1 (by ext_tac), hRp2, by rw [lval_mono hRp1 (by ext_tac), hRp3]⟩
  have lRn : LV vs9 Rn 6 vRn := ⟨hRn1, hRn2, hRn3⟩
  have bRp : vRp < 2 ^ 130 := by rw [← hRp3]; exact hRp4
  have bRn : vRn < 2 ^ 130 := by rw [← hRn3]; exact hRn4
  -- `N⁻ = R⁻ + 2^128`
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128) (n := 6) (by norm_num)) (fun _ _ => trivial)
    fun t vs10 e10 ht => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := Rn) (y := t) (n := 6) (vx := vRn) (vy := 2 ^ 128))
    (fun vs hv => ⟨hc.mono (by ext_tac), lRn.mono (by ext_tac), ht.mono hv⟩) fun Nn vs11 e11 hNn => ?_
  -- the shift `s = 160 - d`
  have hiep : Yp / 2 ^ 128 < 2 ^ 64 := by omega
  have hien : Yn / 2 ^ 128 < 2 ^ 64 := by omega
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := op.2.2) (b := oN.2.2) hiep hien)
    (fun vs hv => ⟨hc.mono (by ext_tac), hie0.mono (by ext_tac), hje0.mono (by ext_tac)⟩)
    fun d vs12 e12 hd => ?_
  refine Spec.emit_step (w := ow 160) (fun _ _ => rfl) fun k vs13 e13 hk => ?_
  set S := 160 - (Yp / 2 ^ 128 - Yn / 2 ^ 128) with hSd
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := k) (b := d) (A := 160) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hd.mono (by ext_tac)⟩) fun s vs14 e14 hs => ?_
  have hS : S ≤ 160 := by omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s) (S := S) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P vs15 e15 hP => ?_
  have hP' : 2 ^ S % 2 ^ (32 * 6) = 2 ^ S :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hP'] at hP
  have hb : (vRn + 2 ^ 128) * 2 ^ S / 2 ^ (32 * 5 + 0) < 2 ^ (32 * 6) := by
    rw [show 32 * 5 + 0 = (160 - S) + S by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
    calc (vRn + 2 ^ 128) / 2 ^ (160 - S) ≤ vRn + 2 ^ 128 := Nat.div_le_self _ _
      _ < 2 ^ (32 * 6) := by omega
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Nn) (b := P) (na := 7) (nb := 6)
      (va := vRn + 2 ^ 128) (vb := 2 ^ S) (by norm_num) 5 (r := 0) (by norm_num) 6 hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hNn.mono (by ext_tac), hP.mono hv⟩) fun Sh vs16 e16 hSh => ?_
  -- `T = R⁺ + ⌊N⁻·2^s/2^160⌋`
  set vT := chT D Yp Yn with hvT
  have hTv : vRp + (vRn + 2 ^ 128) * 2 ^ S / 2 ^ (32 * 5 + 0) = vT := by
    rw [hvT, chT, show 32 * 5 + 0 = 160 by norm_num]; rfl
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := Rp) (y := Sh) (n := 6))
    (fun vs hv => ⟨hc.mono (by ext_tac), lRp.mono (by ext_tac), hSh.mono hv⟩) fun T vs17 e17 hT' => ?_
  rw [hTv] at hT'
  -- the case
  have hT4 := hT'.limb (k := 4) (by norm_num)
  rw [show 32 * 4 = 128 by norm_num] at hT4
  set L := vT / 2 ^ 128 % 2 ^ 32 with hLd
  refine Spec.emit_step (w := ow (if 0 < L then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hc.2.2.mono (by ext_tac)) (hT4.mono hv), big_ltu L (by omega)])
    fun big vs18 e18 hbig => ?_
  have lTl : LV vs18 (T.take 4) 4 (vT % 2 ^ 128) :=
    ⟨Limbs.take (hT'.mono e18).1 4, by simp [hT'.2.1], by
      rw [lval_take (hT'.mono e18).1, (hT'.mono e18).2.2]⟩
  refine Spec.gen_step (gShr_spec ρ₀ (c := c) (X := T.take 4) (nx := 4) (vx := vT % 2 ^ 128) 0
      (r := 1) (by norm_num) 4)
    (fun vs hv => ⟨hc.mono (by ext_tac), lTl.mono hv⟩) fun Tl vs19 e19 hTl => ?_
  have hTl' : vT % 2 ^ 128 / 2 ^ (32 * 0 + 1) % 2 ^ (32 * 4) = vT % 2 ^ 128 / 2 := by
    rw [show 32 * 0 + 1 = 1 by norm_num, pow_one]; exact Nat.mod_eq_of_lt (by omega)
  rw [hTl'] at hTl
  have lT6 : LV vs19 (T.take 6) 6 vT := (hT'.mono (by ext_tac)).take 6 (by norm_num) (by omega)
  refine Spec.gen_step (gSel_spec ρ₀ (s := big) (w := ow (if 0 < L then 1 else 0))
      (x := Tl ++ [c.2.2, c.2.2]) (y := T.take 6) (n := 6) (vx := vT % 2 ^ 128 / 2) (vy := vT))
    (fun vs hv => ⟨hbig.mono (by ext_tac), (hTl.pad (hc.2.2.mono (by ext_tac)) 2).mono hv, lT6.mono hv⟩)
    fun R vs20 e20 hR => ?_
  rw [sel_ow01] at hR
  have hRv : (if 0 < L then vT % 2 ^ 128 / 2 else vT) = chR vT := rfl
  rw [hRv] at hR
  -- the exponent
  refine Spec.emit_step (w := ow (Yp / 2 ^ 128 - 1))
    (fun vs hv => by rw [sem_sub (hie0.mono (by ext_tac)) (hc.2.1.mono (by ext_tac))]; exact ow_sub hp1 hiep)
    fun ie1 vs21 e21 hie1 => ?_
  refine Spec.emit_step (w := ow (chIE Yp vT))
    (fun vs hv => by rw [sem_add (hie1.mono hv) (hbig.mono (by ext_tac)), ow_add]; rfl)
    fun ie vs22 e22 hie2 => ?_
  have hR128 : chR vT < 2 ^ 128 := by
    unfold chR; split_ifs with h
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by positivity))
    · have : vT / 2 ^ 128 = 0 := by
        have : vT / 2 ^ 128 < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
        omega
      rw [Nat.div_eq_zero_iff_lt (by positivity)] at this; exact this
  refine Spec.last (gOutIn_spec ρ₀ (R := R) (ie := ie) (IE := chIE Yp vT) hR.2.1 hie hie')
    (fun vs hv => ⟨Limbs.mono hR.1 (by ext_tac), by rw [lval_mono hR.1 (by ext_tac), hR.2.2]; exact hR128,
      hie2.mono hv⟩)
    fun o vs hv h => ?_
  rw [lval_mono hR.1 (by ext_tac), hR.2.2] at h
  exact h

/-- The accurate path on the input word `inp 0`. -/
def gChAccInX (I : ℕ) (D : A64Data) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gChAccIn I D x

/-- The accurate path as MathriIR, on the word on top of the context: the low 63 bits of the word
program. -/
def chAccInIR (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 (.and e (.word 0x7fffffffffffffff#64))) Γ (gChAccInX I D 0).1
    (gChAccInX I D 0).2

private theorem chAccInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {D : A64Data} (hI : AE64Inst I)
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : ℕ} (hw : ρ.word 0 = ow W)
    (hok : ChAccOK I D W) :
    (chAccInIR I D Γ).evalP pool ρ =
      ExecFloat.Binary.ofNatBits (chAccInW D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) % 2 ^ 63) := by
  have hS : Spec ρ (gChAccInX I D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (chAccInW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))))) := by
    unfold gChAccInX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := ow W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    exact Spec.last (gChAccIn_spec ρ hI hD hok.w hok.e1 hok.e2 hok.yp hok.yn hok.p1 hok.t hok.ie1 hok.ie2)
      (fun vs hv => hxb.mono hv) fun _ _ _ h => h
  unfold chAccInIR
  generalize hG : gChAccInX I D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 (.and e (.word 0x7fffffffffffffff#64))) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (chAccInW D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) % 2 ^ 63))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, Mathri.F64.and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]

set_option compiler.extract_closed false in
/-- The accurate path as the cold C function `cosh_accurate_in` on the word on top of the
context. -/
def chAccInCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "cosh_accurate_in" .cold (chAccInIR I D [.u64]) (.tcons (.var .zero) .tnil)

/-- **The accurate path of `cosh_in` in MathriIR**, on the word `W` of `a`. -/
theorem chAccInCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {D : A64Data} (hI : AE64Inst I)
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : ℕ} (hok : ChAccOK I D W) :
    (chAccInCall I D Γ).evalP pool (.cons (ow W) ρ) =
      ExecFloat.Binary.ofNatBits (chAccInW D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) % 2 ^ 63) := by
  rw [chAccInCall, call_top]
  exact chAccInIR_eval _ hI hD _ (word_cons_zero .nil (ow W)) hok

end Mathri.Sinh
