/-
The accurate path of the binary64 `exp10m1_in`, the cold C function `exp10m1_accurate_in` on the
word `u` of `x`: that of `cr` (`Mathri.Exp10m1.F64.CR.LinAcc`) with truncating outputs in place of
the rounding ones, and without the case `x = 16` (`10^16 - 1` is no binary64, so the truncation needs
no exception):

    |x| < 1/32        `gASZ` on the word of `x·2^512`: `cr`'s series, then `exp2_in`'s truncating
                      output `Mathri.Exp2.a64OutIn` (its top bit cleared) and the sign of `x`
    listed inputs     the end toward zero that `Mathri.TMD.exp10m1InHard` gives (`hardZ`)
    x ≥ 1/32          `expm1_in`'s `gEmPZ` with `exp10`'s reduction (`I ≈ 2^148·log2 10`)
    x ≤ -1/32         `expm1_in`'s `gEmNZ` with `exp10`'s reduction

The specs of `gEmPZ` and `gEmNZ` on `exp10`'s reduction are copies of `expm1_in`'s private ones
(`Mathri.Exp10.gRedE10Y_spec` for `gRedEY_spec`), as `Mathri.Exp10m1.F64.CR.LinPN` does for `cr`.
-/
module

public import Mathri.Exp10m1.F64.CR.LinAcc
public import Mathri.Exp10m1.F64.IN.TMD
public import Mathri.Expm1.F64.IN.LinAcc
public import Mathri.Exp2.F64.IN.LinOut
public import Mathri.F64.ExcIR
public import Mathri.F64.EndsZ
import Mathri.Sinh.F64.CR.SinhLinAccB

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 FloatLib.Floats
open Mathri.Expm1 (emLinIR gEmPZ gEmNZ emBD emNV emAccPZW emAccNZW)
open Mathri.Atan (arcE arcM prog_eval arc_call_top gArcOutZ gArcOutZ_spec)
open Mathri.IR.Lin (word_cons_zero)
open Mathri.Exp (ae64Red)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `|x| < 1/32` -/

/-- **The output word** of the series: `RZ(|10^x - 1|)` with the sign bit of `x`. -/
def asWZ (ng : Bool) (w : ℕ) : ℕ :=
  a64OutIn (asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w) % 2 ^ 63 + (if ng then 2 ^ 63 else 0)

/-- The tail: `T`, `b`, `N` and the truncated output word. -/
def gASTailZ (ng : Bool) (c : ℕ × ℕ × ℕ) (E : ℕ) (P F : List ℕ) : Gen ℕ := do
  let T ⇐ Gen.noted "Product P*F of the mantissa term and the series factor." <|
      (gMulShr c P F 5 19 5)
  let bg ⇐ Gen.noted "Normalize: shift right once more when" <|
      Gen.noted "T reached the next binade (bit bg)." <|
      (Gen.emit (.shr (T.getD 4 0) 1))
  let T1 ⇐ gShr c T 0 1 5
  let N ⇐ selLimbs bg T1 T
  let k ⇐ Gen.noted "Exponent: that of x, rebased by 514, plus the carry bg." <|
      (Gen.emit (.const (ow 514)))
  let i0 ⇐ Gen.emit (.add E k)
  let ie ⇐ Gen.emit (.add i0 bg)
  let o ⇐ Gen.noted "Truncated binary64 word of N * 2^ie, then forced positive." <|
      gOutIn (N.take 4 ++ [c.2.2, c.2.2]) ie
  let o1 ⇐ Gen.emit (.shl o 1)
  let o2 ⇐ Gen.emit (.shr o1 1)
  if ng then do
    let sb ⇐ Gen.emit (.const (ow (2 ^ 63)))
    Gen.emit (.add o2 sb)
  else return o2

/-- **The accurate path of `_in` on `|x| < 1/32`**, from the word `xb` of `x·2^512`. -/
def gASZ (ng : Bool) (xb : ℕ) : Gen ℕ := do
  let h ⇐ Gen.noted "|x| < 1/32: integer series for |10^x - 1|, truncated (for _in)." <|
      (gASHead xb)
  let F ⇐ Gen.noted "F = 1 + the even part, plus or minus the" <|
      Gen.noted "odd part, of the series of (e^z - 1)/z." <|
      (gASF ng h.1 h.2.2.2.1 h.2.2.2.2)
  gASTailZ ng h.1 h.2.1 h.2.2.1 F

private theorem ow_clear_top (v : ℕ) : (ow v <<< 1) >>> 1 = ow (v % 2 ^ 63) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The truncated tail. -/
theorem gASTailZ_spec (ρ₀ : Env Γ₀) (ng : Bool) {c : ℕ × ℕ × ℕ} {E : ℕ} {P F : List ℕ} {w : ℕ}
    (hok : ASOK ng w) :
    Spec ρ₀ (gASTailZ ng c E P F) (fun vs => Cst vs c ∧ Has vs E (ow (arcE w)) ∧
        LV vs P 6 (arcM w * asLN) ∧ LV vs F 5 (asF ng w))
      (fun o vs => Has vs o (ow (asWZ ng w))) := by
  have ht1 := hok.t1
  have ht2 := hok.t2
  have he1 := hok.e1
  have he2 := hok.e2
  unfold gASTailZ
  refine Spec.start fun vs0 ⟨hc, hE, hP, hF⟩ => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := P) (b := F) (na := 6) (nb := 5)
      (va := arcM w * asLN) (vb := asF ng w) (by norm_num) 5 (r := 19) (by norm_num) 5
      (by have : asT ng w < 2 ^ 160 := by omega
          unfold asT at this; simpa using this))
    (fun vs hv => ⟨hc.mono hv, hP.mono hv, hF.mono hv⟩) fun T vs1 e1 hT => ?_
  have hT' : LV vs1 T 5 (asT ng w) := hT.eq (by unfold asT; simp)
  have hT4 := hT'.limb (k := 4) (by norm_num)
  refine Spec.emit_step (w := ow (asB ng w)) (fun vs hv => by
      rw [sem_shr (hT4.mono hv), ow_shr (by omega)]
      congr 1; unfold asB; omega) fun bg vs2 e2 hbg => ?_
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) (X := T) (nx := 5) (vx := asT ng w) 0 (r := 1) (by norm_num) 5
      (by norm_num; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hT'.mono (by ext_tac)⟩) fun T1 vs3 e3 hT1 => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := bg) (w := ow (asB ng w)) (x := T1) (y := T) (n := 5)
      (vx := asT ng w / 2 ^ (32 * 0 + 1)) (vy := asT ng w))
    (fun vs hv => ⟨hbg.mono (by ext_tac), hT1.mono hv, hT'.mono (by ext_tac)⟩) fun N vs4 e4 hN => ?_
  have hB2 : asB ng w < 2 ^ 64 := by unfold asB; omega
  rw [ow_toNat hB2, show asT ng w / 2 ^ (32 * 0 + 1) = asT ng w / 2 by norm_num] at hN
  have hN' : LV vs4 N 5 (asN ng w) := hN
  refine Spec.emit_step (w := ow 514) (fun _ _ => rfl) fun k vs5 e5 hk => ?_
  refine Spec.emit_step (w := ow (arcE w + 514))
    (fun vs hv => by rw [sem_add (hE.mono (by ext_tac)) (hk.mono hv), ow_add]) fun i0 vs6 e6 hi0 => ?_
  refine Spec.emit_step (w := ow (arcE w + 514 + asB ng w))
    (fun vs hv => by rw [sem_add (hi0.mono hv) (hbg.mono (by ext_tac)), ow_add]) fun ie vs7 e7 hie => ?_
  have hR4 : LV vs7 (N.take 4) 4 (asN ng w % 2 ^ 128) :=
    ⟨Limbs.take (hN'.mono (by ext_tac)).1 4, by simp [hN'.2.1],
      by rw [lval_take (hN'.mono (by ext_tac)).1, (hN'.mono (by ext_tac)).2.2]⟩
  have hR6 : LV vs7 (N.take 4 ++ [c.2.2, c.2.2]) 6 (asN ng w % 2 ^ 128) :=
    hR4.pad (hc.2.2.mono (by ext_tac)) 2
  have hBle : asB ng w ≤ 1 := by unfold asB; omega
  refine Spec.gen_step (gOutIn_spec ρ₀ (R := N.take 4 ++ [c.2.2, c.2.2]) (ie := ie)
      (IE := arcE w + 514 + asB ng w) hR6.2.1 (by omega) (by omega))
    (fun vs hv => ⟨Limbs.mono hR6.1 hv, by rw [lval_mono hR6.1 hv, hR6.2.2]; omega, hie.mono hv⟩)
    fun o vs8 e8 ho => ?_
  rw [lval_mono hR6.1 e8, hR6.2.2] at ho
  refine Spec.emit_step (w := ow (a64OutIn (asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w)) <<< 1)
    (fun vs hv => sem_shl (ho.mono hv) 1) fun o1 vs9 e9 ho1 => ?_
  refine Spec.emit_step (w := ow (a64OutIn (asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w)) <<< 1 >>> 1)
    (fun vs hv => sem_shr (ho1.mono hv) 1) fun o2 vs10 e10 ho2 => ?_
  rw [ow_clear_top] at ho2
  cases ng
  · simp only [Bool.false_eq_true, ite_false]
    exact Spec.ret fun vs hv => by unfold asWZ; simpa using ho2.mono hv
  · simp only [ite_true]
    refine Spec.emit_step (w := ow (2 ^ 63)) (fun _ _ => rfl) fun sb vs11 e11 hsb => ?_
    refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
      (fun vs hv => ⟨sem_add (ho2.mono (by ext_tac)) (hsb.mono hv), trivial⟩)
      fun r vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
    rw [ow_add]; unfold asWZ; simp

/-- **The truncating accurate path on `|x| < 1/32` computes its model.** -/
theorem gASZ_spec (ρ₀ : Env Γ₀) (ng : Bool) {xb w : ℕ} (hok : ASOK ng w) :
    Spec ρ₀ (gASZ ng xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (asWZ ng w))) := by
  unfold gASZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gASHead_spec ρ₀ (xb := xb) hok.lt hok.e2) (fun vs hv => hx.mono hv)
    fun h vs1 e1 ⟨hc, hE, hP, hUe, hZo⟩ => ?_
  refine Spec.gen_step (gASF_spec ρ₀ ng (c := h.1) (Ue := h.2.2.2.1) (Zo := h.2.2.2.2) (w := w))
    (fun vs hv => ⟨hc.mono hv, hUe.mono hv, hZo.mono hv⟩) fun F vs2 e2 hF => ?_
  exact Spec.last (gASTailZ_spec ρ₀ ng hok)
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono (by ext_tac), hP.mono (by ext_tac), hF.mono hv⟩)
    fun _ _ _ h => h

/-- The output word is a word. -/
theorem asWZ_lt (ng : Bool) (w : ℕ) : asWZ ng w < 2 ^ 64 := by
  have := Nat.mod_lt (a64OutIn (asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w)) (show 0 < 2 ^ 63 by positivity)
  unfold asWZ
  split_ifs <;> omega

/-! ## `|x| ≥ 1/32` -/

/-- `gEmPZ` on `exp10`'s reduction. -/
theorem gEmPZ10_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : Mathri.Exp10.AE10Inst I)
    (hD : A64LinOK D = true) {xb W : ℕ} (hok : EmP10OK I D W) :
    Spec ρ₀ (gEmPZ I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (emAccPZW D (ae64Red I W)))) := by
  set Y := ae64Red I W with hYd
  have hW := hok.w
  have hYp := hok.y
  have hp1 := hok.p1
  unfold gEmPZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (Mathri.Exp10.gRedE10Y_spec ρ₀ (xb := xb) (W := ow W) hI
      (by rw [ow_toNat hW]; exact hok.e1) (by rw [ow_toNat hW]; exact hok.e2))
    (fun vs hv => hx.mono (by ext_tac)) fun Y' vs2 e2 ⟨hY1, hY2, hY3⟩ => ?_
  rw [ow_toNat hW] at hY3
  refine Spec.gen_step (gSplit_spec ρ₀ Y' (YV := Y) hYp.le)
    (fun vs hv => ⟨Limbs.mono hY1 hv, hY2, by rw [lval_mono hY1 hv]; exact hY3⟩)
    fun op vs3 e3 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (I := Y / 2 ^ 122 % 64) (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e4, hU3] at hR3
  set vR := a64R D (Y / 2 ^ 122 % 64) (Y % 2 ^ 122) with hvR
  have lR : LV vs4 R 6 vR := ⟨hR1, hR2, hR3⟩
  have bR : vR < 2 ^ 130 := by rw [← hR3]; exact hR4
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128) (n := 6) (by norm_num)) (fun _ _ => trivial)
    fun t vs5 e5 ht => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := R) (y := t) (n := 6) (vx := vR) (vy := 2 ^ 128))
    (fun vs hv => ⟨hc.mono (by ext_tac), lR.mono (by ext_tac), ht.mono hv⟩) fun Np vs6 e6 hNp => ?_
  have hiep : Y / 2 ^ 128 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow 2048) (fun _ _ => rfl) fun b vs7 e7 hb => ?_
  refine Spec.emit_step (w := ow (Y / 2 ^ 128 - 2048))
    (fun vs hv => by rw [sem_sub (hie0.mono (by ext_tac)) (hb.mono hv)]; exact ow_sub hp1 hiep)
    fun ie vs8 e8 hie => ?_
  refine Spec.emit_step (w := ow 160) (fun _ _ => rfl) fun k vs9 e9 hk => ?_
  set S := 160 - (Y / 2 ^ 128 - 2048) with hSd
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := k) (b := ie) (A := 160) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hie.mono (by ext_tac)⟩) fun s vs10 e10 hs => ?_
  have hS : S ≤ 160 := by omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s) (S := S) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P vs11 e11 hP => ?_
  have hP' : 2 ^ S % 2 ^ (32 * 6) = 2 ^ S :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hP'] at hP
  have hbd : 2 ^ 128 * 2 ^ S / 2 ^ (32 * 5 + 0) < 2 ^ (32 * 6) := by
    rw [show 32 * 5 + 0 = (160 - S) + S by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
    calc 2 ^ 128 / 2 ^ (160 - S) ≤ 2 ^ 128 := Nat.div_le_self _ _
      _ < 2 ^ (32 * 6) := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := t) (b := P) (na := 6) (nb := 6)
      (va := 2 ^ 128) (vb := 2 ^ S) (by norm_num) 5 (r := 0) (by norm_num) 6 hbd)
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono (by ext_tac), hP.mono hv⟩) fun Sh vs12 e12 hSh => ?_
  have lNp6 : LV vs12 (Np.take 6) 6 (vR + 2 ^ 128) :=
    (hNp.take 6 (by norm_num) (by omega)).mono (by ext_tac)
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Np.take 6) (y := Sh) (n := 6))
    (fun vs hv => ⟨hc.mono (by ext_tac), lNp6.mono hv, hSh.mono hv⟩) fun Dl vs13 e13 hDl => ?_
  set vD := emBD D Y with hvD
  have hDv : vR + 2 ^ 128 - 2 ^ 128 * 2 ^ S / 2 ^ (32 * 5 + 0) = vD := by
    rw [hvD, emBD, show 32 * 5 + 0 = 160 by norm_num, Nat.add_comm vR]; rfl
  rw [hDv] at hDl
  have hD2 : vD < 2 ^ 129 := hok.d2
  have hD1 : 2 ^ 123 ≤ vD := hok.d1
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 62) (n := 2) (by norm_num)) (fun _ _ => trivial)
    fun q vs14 e14 hq => ?_
  have hb2 : vD * 2 ^ 62 / 2 ^ (32 * 0 + 0) < 2 ^ (32 * 6) := by
    rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one]; omega
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Dl) (b := q) (na := 6) (nb := 2) (va := vD)
      (vb := 2 ^ 62) (by norm_num) 0 (r := 0) (by norm_num) 6 hb2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDl.mono (by ext_tac), hq.mono hv⟩) fun V vs15 e15 hV => ?_
  rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one] at hV
  have hz : Has vs15 c.2.2 (if false then 1 else 0) := hc.2.2.mono (by ext_tac)
  refine Spec.gen_step (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := vD * 2 ^ 62) false (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hz.mono hv⟩) fun o vs16 e16 ho => ?_
  refine Spec.emit_step (w := ow ((Y / 2 ^ 128 - 2048) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hie.mono (by ext_tac)), ow_shl]) fun ies vs17 e17 hies => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (ho.mono (by ext_tac)) (hies.mono hv), trivial⟩)
    fun r vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  rw [ow_add]; exact (Mathri.Sinh.ow_mod64 _).symm

/-- `gEmNZ` on `exp10`'s reduction. -/
theorem gEmNZ10_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : Mathri.Exp10.AE10Inst I)
    (hD : A64LinOK D = true) {xb W : ℕ} (hok : EmN10OK I D W) :
    Spec ρ₀ (gEmNZ I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (emAccNZW D (ae64Red I W)))) := by
  set Y := ae64Red I W with hYd
  have hW := hok.w
  have hYp := hok.y
  have hp1 := hok.p1
  have hp2 := hok.p2
  unfold gEmNZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (Mathri.Exp10.gRedE10Y_spec ρ₀ (xb := xb) (W := ow W) hI
      (by rw [ow_toNat hW]; exact hok.e1) (by rw [ow_toNat hW]; exact hok.e2))
    (fun vs hv => hx.mono (by ext_tac)) fun Y' vs2 e2 ⟨hY1, hY2, hY3⟩ => ?_
  rw [ow_toNat hW] at hY3
  refine Spec.gen_step (gSplit_spec ρ₀ Y' (YV := Y) hYp.le)
    (fun vs hv => ⟨Limbs.mono hY1 hv, hY2, by rw [lval_mono hY1 hv]; exact hY3⟩)
    fun op vs3 e3 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (gKer_spec ρ₀ hD hU2 (I := Y / 2 ^ 122 % 64) (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e4, hU3] at hR3
  set vR := a64R D (Y / 2 ^ 122 % 64) (Y % 2 ^ 122) with hvR
  have lR : LV vs4 R 6 vR := ⟨hR1, hR2, hR3⟩
  have bR : vR < 2 ^ 130 := by rw [← hR3]; exact hR4
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128) (n := 6) (by norm_num)) (fun _ _ => trivial)
    fun t vs5 e5 ht => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := R) (y := t) (n := 6) (vx := vR) (vy := 2 ^ 128))
    (fun vs hv => ⟨hc.mono (by ext_tac), lR.mono (by ext_tac), ht.mono hv⟩) fun Nn vs6 e6 hNn => ?_
  have hiep : Y / 2 ^ 128 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow 1986) (fun _ _ => rfl) fun b vs7 e7 hb => ?_
  set S := Y / 2 ^ 128 - 1986 with hSd
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (a := op.2.2) (b := b) hiep (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hie0.mono (by ext_tac), hb.mono hv⟩) fun s vs8 e8 hs => ?_
  have hS : S ≤ 61 := by omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s) (S := S) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P vs9 e9 hP => ?_
  have hP' : 2 ^ S % 2 ^ (32 * 6) = 2 ^ S :=
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [hP'] at hP
  have hM : (vR + 2 ^ 128) * 2 ^ S < 2 ^ 192 := by
    calc (vR + 2 ^ 128) * 2 ^ S < 2 ^ 131 * 2 ^ 61 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) hS) (by positivity)
      _ = 2 ^ 192 := by norm_num
  have hbd : (vR + 2 ^ 128) * 2 ^ S / 2 ^ (32 * 0 + 0) < 2 ^ (32 * 6) := by
    rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one]; exact hM
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Nn) (b := P) (na := 7) (nb := 6)
      (va := vR + 2 ^ 128) (vb := 2 ^ S) (by norm_num) 0 (r := 0) (by norm_num) 6 hbd)
    (fun vs hv => ⟨hc.mono (by ext_tac), hNn.mono (by ext_tac), hP.mono hv⟩) fun M vs10 e10 hMl => ?_
  rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one] at hMl
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 190) (n := 6) (by norm_num)) (fun _ _ => trivial)
    fun F vs11 e11 hF => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := F) (y := M) (n := 6))
    (fun vs hv => ⟨hc.mono (by ext_tac), hF.mono hv, hMl.mono (by ext_tac)⟩) fun V vs12 e12 hV => ?_
  have hVv : 2 ^ 190 - (vR + 2 ^ 128) * 2 ^ S = emNV D Y := by
    rw [emNV, Nat.add_comm vR]; rfl
  rw [hVv] at hV
  have hone : Has vs12 c.2.1 (if true then 1 else 0) := hc.2.1.mono (by ext_tac)
  exact Spec.last (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := emNV D Y) true hok.v1 hok.v2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hone.mono hv⟩) fun _ _ _ h => h

/-! ## The cold function -/

/-- The listed inputs of `Mathri.TMD.exp10m1InHard`: the word of `x` and that of the end toward
zero. -/
def hardZ : List (ℕ × ℕ) := Mathri.TMD.exp10m1InHard.map fun h => (h.1, Mathri.F64.zW h.2.1 h.2.2)

/-- The body of `exp10m1_accurate_in` around the word programs, on the word `u` on top. -/
def accZBodyG (sp sn pp nn : Exp [.u64, .u64, .u64] .f64) : Exp [.u64] .f64 :=
  -- ax: [ax, u]
  .note (.rem "Accurate path of exp10m1_in: the truncation") <|
  .note (.rem "toward zero of 10^x - 1, on the word u of x.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word w1o32))
    -- the word of `x·2^512`: [ws, ax, u]
    (.note (.rem "|x| < 1/32: series on the word of x*2^512 (exact), one program per sign.") <|
      .let_ "ws" (.bits64 (.mul64 (.ofBits64 (v# 1)) (.f64 w2p512)))
      (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) sp sn))
    -- [u, ax, u]
    (.note (.rem "\n|x| >= 1/32: the listed hard inputs") <|
      .note (.rem "first, then the integer exp path by sign.") <|
      .let_ "u" (v# 1) (Mathri.F64.excIR (.word 0#64) hardZ
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) pp nn))))

/-- The body of `exp10m1_accurate_in`. -/
abbrev accZBody (I : ℕ) (D : A64Data) : Exp [.u64] .f64 :=
  accZBodyG (emLinIR (gASZ false) _) (emLinIR (gASZ true) _) (emLinIR (gEmPZ I D) _)
    (emLinIR (gEmNZ I D) _)

set_option compiler.extract_closed false in
/-- `exp10m1_accurate_in`, on the word on top of the context. -/
def accZCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) "exp10m1_accurate_in" .cold (accZBody I D) (.tcons (.var .zero) .tnil)

/-- `exp10m1_accurate_in` as a function of the word. -/
def accZF (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accZCall I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accZCall_ir (I : ℕ) (D : A64Data) : AccIR (accZCall I D) (accZF I D) := fun _Γ ρ w =>
  (arc_call_top _ "exp10m1_accurate_in" .cold (accZBody I D) w ρ).trans
    (arc_call_top _ "exp10m1_accurate_in" .cold (accZBody I D) w .nil).symm

private theorem and_mag {W : ℕ} (hW : W < 2 ^ 64) :
    (ow W &&& 0x7fffffffffffffff#64).toNat = W % 2 ^ 63 := by
  rw [show (0x7fffffffffffffff#64) = ow (2 ^ 63 - 1) from rfl, ow_and hW (by norm_num), ow_toNat (by omega)]

section
variable {sp sn pp nn : Exp [.u64, .u64, .u64] .f64} {W : ℕ} (hW : W < 2 ^ 64)
local notation "pl" => (fun w => ExecFloat.Binary.ofNatBits w : ℕ → Binary32)

include hW in
theorem accZBodyG_S (ha : W % 2 ^ 63 < 0x3fa0000000000000) :
    (accZBodyG sp sn pp nn).evalP pl (.cons (ow W) .nil) =
      (if W < 2 ^ 63 then sp else sn).evalP pl
        (.cons (ow (wS W)) (.cons (ow W &&& 0x7fffffffffffffff#64) (.cons (ow W) .nil))) := by
  have hm := and_mag hW
  have h1 : (ow W &&& 0x7fffffffffffffff#64).toNat < w1o32.toNat := by rw [hm]; exact ha
  unfold accZBodyG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, ite_true]
  have hws : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.ofNatBits (ow W).toNat * ExecFloat.Binary.ofNatBits w2p512 : Binary64))) = ow (wS W) := by
    rw [ow_toNat hW]; rfl
  rw [hws]
  by_cases hs : W < 2 ^ 63
  · have : (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hW]; exact hs
    simp only [this, ite_true, hs]
  · have : ¬ (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hW]; exact hs
    simp only [this, ite_false, hs]

include hW in
theorem accZBodyG_L (ha : 0x3fa0000000000000 ≤ W % 2 ^ 63) :
    (accZBodyG sp sn pp nn).evalP pl (.cons (ow W) .nil) =
      (Mathri.F64.excIR (.word 0#64) hardZ
        (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) pp nn)).evalP pl
        (.cons (ow W) (.cons (ow W &&& 0x7fffffffffffffff#64) (.cons (ow W) .nil))) := by
  have hm := and_mag hW
  have h1 : ¬ (ow W &&& 0x7fffffffffffffff#64).toNat < w1o32.toNat := by
    rw [hm]; unfold w1o32; simp; omega
  unfold accZBodyG
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, ite_false]

end

/-- **`exp10m1_accurate_in` on `|x| < 1/32`**, `x` of word `W`. -/
theorem accZF_S (I : ℕ) (D : A64Data) {W : ℕ} (hW : W < 2 ^ 64) (ha : W % 2 ^ 63 < 0x3fa0000000000000)
    (hok : ASOK (decide (2 ^ 63 ≤ W)) (wS W)) :
    accZF I D (ow W) = ExecFloat.Binary.ofNatBits (asWZ (decide (2 ^ 63 ≤ W)) (wS W)) := by
  unfold accZF accZCall
  rw [arc_call_top, accZBodyG_S hW ha]
  have hw := word_cons_zero (Γ := [.u64, .u64])
    (.cons (t := .u64) (ow W &&& 0x7fffffffffffffff#64) (.cons (t := .u64) (ow W) .nil)) (ow (wS W))
  have hlt := hok.lt
  by_cases hs : W < 2 ^ 63
  · have hd : decide (2 ^ 63 ≤ W) = false := by simp; omega
    rw [hd] at hok ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    exact prog_eval _ _ hw (asWZ_lt _ _) fun xb => by rw [ow_toNat hlt]; exact gASZ_spec _ false hok
  · have hd : decide (2 ^ 63 ≤ W) = true := by simp; omega
    rw [hd] at hok ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    exact prog_eval _ _ hw (asWZ_lt _ _) fun xb => by rw [ow_toNat hlt]; exact gASZ_spec _ true hok

/-- The cases of `|x| ≥ 1/32`. -/
abbrev accZL (I : ℕ) (D : A64Data) : Exp [.u64, .u64, .u64] .f64 :=
  .ite (.ult (v# 0) (.word 0x8000000000000000#64)) (emLinIR (gEmPZ I D) _) (emLinIR (gEmNZ I D) _)

/-- **`exp10m1_accurate_in` on `|x| ≥ 1/32`**: the listed inputs, then `P` or `N`. -/
theorem accZF_L (I : ℕ) (D : A64Data) {W : ℕ} (hW : W < 2 ^ 64) (ha : 0x3fa0000000000000 ≤ W % 2 ^ 63) :
    accZF I D (ow W) = (Mathri.F64.excIR (.word 0#64) hardZ (accZL I D)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ow W) (.cons (ow W &&& 0x7fffffffffffffff#64) (.cons (ow W) .nil))) := by
  unfold accZF accZCall
  rw [arc_call_top, accZBodyG_L hW ha]

/-- **`P`** on the word `W`. -/
theorem accZL_P {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64LinOK D = true) {W : ℕ}
    (hs : W < 2 ^ 63) (hok : EmP10OK I D W) (a : BitVec 64) :
    (accZL I D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow W) (.cons a (.cons (ow W) .nil))) =
      ExecFloat.Binary.ofNatBits (emAccPZW D (ae64Red I W)) := by
  have : (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hok.w]; exact hs
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, this, ite_true]
  exact prog_eval _ _ (word_cons_zero _ (ow W)) (Nat.mod_lt _ (by norm_num)) fun xb => by
    rw [ow_toNat hok.w]; exact gEmPZ10_spec _ hI hD hok

/-- **`N`** on the word `W`. -/
theorem accZL_N {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64LinOK D = true) {W : ℕ}
    (hs : 2 ^ 63 ≤ W) (hok : EmN10OK I D W) (a : BitVec 64) :
    (accZL I D).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow W) (.cons a (.cons (ow W) .nil))) =
      ExecFloat.Binary.ofNatBits (emAccNZW D (ae64Red I W)) := by
  have : ¬ (ow W).toNat < (0x8000000000000000#64).toNat := by rw [ow_toNat hok.w]; simp; omega
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, this, ite_false]
  exact prog_eval _ _ (word_cons_zero _ (ow W)) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _) fun xb => by
    rw [ow_toNat hok.w]; exact gEmNZ10_spec _ hI hD hok

end Mathri.Exp10m1
