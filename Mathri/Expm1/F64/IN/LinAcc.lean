/-
The accurate paths of the binary64 `expm1_in`: those of `cr` (`Mathri.Expm1.F64.CR.LinAcc`) with
`atan`'s truncating output (`Mathri.Atan.arcOutZ`, `gArcOutZ`) in place of the rounding one, as
models on natural numbers and as straight-line word programs, printed as the cold C functions

- `expm1_accurate_in` on `[1/16, 1024·log 2)` (`gEmPZ`, the word `emAccPZW D Y`);
- `expm1_accurate_neg_in` on `(-0x1.2b708872320e2p+5, -1/16]` (`gEmNZ`, `emAccNZW D Y`);
- `expm1_accurate_small_in` on `2^-54 ≤ |x| < 1/16` (`gEmSPZ`, `gEmSNZ`, `emAccSZW w`), after the
  inputs that `Mathri.TMD.expm1InHard` lists (`emHardZ`).
-/
module

public import Mathri.Expm1.F64.CR.LinAcc
public import Mathri.Atan.F64.IN.LinAcc
import Mathri.Sinh.F64.CR.SinhLinAccB
public import Mathri.Expm1.F64.IN.TMD
public import Mathri.F64.ExcIR
public import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.Atan (aF arcA arcS arcOutZ gArcOutZ gArcOutZ_spec prog_eval)
open Mathri.Sinh (thSerXY gThSer gThSer_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The models -/

/-- The word of `RZ(e^x - 1)` on `[1/16, 1024·log 2)`, from `Y`. -/
def emAccPZW (D : A64Data) (Y : ℕ) : ℕ :=
  (arcOutZ (emBD D Y * 2 ^ 62) false + (Y / 2 ^ 128 - 2048) * 2 ^ 52) % 2 ^ 64

/-- The word of `RZ(e^x - 1)` on `(-0x1.2b708872320e2p+5, -1/16]`, from `Y`. -/
def emAccNZW (D : A64Data) (Y : ℕ) : ℕ := arcOutZ (emNV D Y) true

/-- The word of `RZ(e^x - 1)` on `2^-54 ≤ |x| < 1/16`, from the word `w` of `x`. -/
def emAccSZW (w : ℕ) : ℕ := arcOutZ (emSV w) (arcS w)

/-! ## `[1/16, 1024·log 2)` -/

/-- The accurate path on `[1/16, 1024·log 2)`, from the word `xb` of `x`. -/
def gEmPZ (I : ℕ) (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of expm1_in for 1/16 <= x < 1024*log(2): e^x - 1 truncated"
      (Gen.noted "toward zero, in multiword integer arithmetic."
      (gCst))
  let Y ⇐ Gen.noted "Reduction: Y = (x/log 2 + 2048)*2^128, from below."
      (gRedEY I xb)
  let op ⇐ gSplit Y
  let R ⇐ Gen.noted "Kernel: R with e^x = 2^ie*(1 + R/2^128), where ie = floor(Y/2^128) - 2048."
      (gKer D op.1 op.2.1)
  let t ⇐ constLimbs (2 ^ 128) 6
  let Np ⇐ gAdd c R t
  let b ⇐ Gen.noted "D = 2^128 + R - 2^(128 - ie): (e^x - 1)/2^ie in units of 2^-128."
      (Gen.emit (.const 2048))
  let ie ⇐ Gen.emit (.sub op.2.2 b)
  let k ⇐ Gen.emit (.const 160)
  let s ⇐ gSubW c k ie
  let P ⇐ gPow2 c s 6
  let Sh ⇐ gMulShr c t P 5 0 6
  let Dl ⇐ gSubSat c (Np.take 6) Sh
  let q ⇐ Gen.noted "Truncate V = D*2^62 (units of 2^-190) to a double, then add ie to its"
      (Gen.noted "exponent field."
      (constLimbs (2 ^ 62) 2))
  let V ⇐ gMulShr c Dl q 0 0 6
  let o ⇐ gArcOutZ c V c.2.2
  let ies ⇐ Gen.emit (.shl ie 52)
  Gen.emit (.add o ies)

private theorem gEmPZ_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64LinOK D = true)
    {xb W : ℕ} (hok : EmPOK I D W) :
    Spec ρ₀ (gEmPZ I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (emAccPZW D (ae64Red I W)))) := by
  set Y := ae64Red I W with hYd
  have hW := hok.w
  have hYp := hok.y
  have hp1 := hok.p1
  unfold gEmPZ
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gRedEY_spec ρ₀ (xb := xb) (W := ow W) hI (by rw [ow_toNat hW]; exact hok.e1)
      (by rw [ow_toNat hW]; exact hok.e2))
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
  -- `ie` and the shift `s = 160 - ie`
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

/-! ## `(-0x1.2b708872320e2p+5, -1/16]` -/

/-- The accurate path on `(-0x1.2b708872320e2p+5, -1/16]`, from the word `xb` of `x`. -/
def gEmNZ (I : ℕ) (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of expm1_in for -0x1.2b708872320e2p5 < x <= -1/16: e^x - 1"
      (Gen.noted "truncated toward zero, in multiword integer arithmetic."
      (gCst))
  let Y ⇐ Gen.noted "Reduction: Y = (x/log 2 + 2048)*2^128, from below."
      (gRedEY I xb)
  let op ⇐ gSplit Y
  let R ⇐ Gen.noted "Kernel: R with 2^128 + R = e^x*2^(128 + 2048 - floor(Y/2^128))."
      (gKer D op.1 op.2.1)
  let t ⇐ constLimbs (2 ^ 128) 6
  let Nn ⇐ gAdd c R t
  let b ⇐ Gen.noted "M = e^x*2^190, a left shift of 2^128 + R."
      (Gen.emit (.const 1986))
  let s ⇐ gSubW c op.2.2 b
  let P ⇐ gPow2 c s 6
  let M ⇐ gMulShr c Nn P 0 0 6
  let F ⇐ Gen.noted "V = 2^190 - M = (1 - e^x)*2^190, output with a negative sign."
      (constLimbs (2 ^ 190) 6)
  let V ⇐ gSubSat c F M
  gArcOutZ c V c.2.1

private theorem gEmNZ_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64LinOK D = true)
    {xb W : ℕ} (hok : EmNOK I D W) :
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
  refine Spec.gen_step (gRedEY_spec ρ₀ (xb := xb) (W := ow W) hI (by rw [ow_toNat hW]; exact hok.e1)
      (by rw [ow_toNat hW]; exact hok.e2))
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

/-! ## `2^-54 ≤ |x| < 1/16` -/

/-- The series on `x > 0`, from the word `xb` of `x`. -/
def gEmSPZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of expm1_in for 2^-54 <= x < 1/16, by the series of cosh and"
      (Gen.noted "sinh."
      (gCst))
  let o ⇐ Gen.noted "X = cosh(x)*2^197 and Y = sinh(x)*2^197."
      (gThSer c xb)
  let T ⇐ Gen.noted "V = (Y + X - 2^197)/2^7 = (e^x - 1)*2^190, truncated to a double."
      (constLimbs (2 ^ 197) 7)
  let Sm ⇐ gAdd c o.2 o.1
  let P ⇐ gSubSat c (Sm.take 7) T
  let V ⇐ gShr c P 0 7 6
  gArcOutZ c V c.2.2

/-- The series on `x < 0`, from the word `xb` of `x`. -/
def gEmSNZ (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of expm1_in for -1/16 < x <= -2^-54, by the series of cosh and"
      (Gen.noted "sinh of |x|."
      (gCst))
  let o ⇐ Gen.noted "X = cosh(|x|)*2^197 and Y = sinh(|x|)*2^197."
      (gThSer c xb)
  let T ⇐ Gen.noted "V = (Y + 2^197 - X)/2^7 = (1 - e^x)*2^190, output with a negative sign."
      (constLimbs (2 ^ 197) 7)
  let Sm ⇐ gAdd c o.2 T
  let P ⇐ gSubSat c (Sm.take 7) o.1
  let V ⇐ gShr c P 0 7 6
  gArcOutZ c V c.2.1

private theorem gEmSZ_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hok : EmSOK w) :
    Spec ρ₀ (cond (arcS w) (gEmSNZ xb) (gEmSPZ xb)) (fun vs => Has vs xb (ow w))
      (fun o vs => Has vs o (ow (emAccSZW w))) := by
  have hX := hok.x
  have hY := hok.y
  by_cases hs : arcS w = true
  · rw [hs]
    unfold gEmSNZ
    refine Spec.start fun vs0 hx => ?_
    refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gThSer_spec ρ₀ (c := c) hok.lt hok.a8)
      (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun o vs2 e2 ⟨hX1, hY1⟩ => ?_
    refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
      fun T vs3 e3 hT => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := o.2) (y := T) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hT.mono hv⟩) fun Sm vs4 e4 hSm => ?_
    have lS : LV vs4 (Sm.take 7) 7 ((thSerXY w).2 + 2 ^ 197) := hSm.take 7 (by norm_num) (by omega)
    refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Sm.take 7) (y := o.1) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), lS.mono hv, hX1.mono (by ext_tac)⟩) fun P vs5 e5 hP => ?_
    have hV : emSV w = ((thSerXY w).2 + 2 ^ 197 - (thSerXY w).1) / 2 ^ (32 * 0 + 7) := by
      unfold emSV; rw [ite_eq_left hs]
    have hb : ((thSerXY w).2 + 2 ^ 197 - (thSerXY w).1) / 2 ^ (32 * 0 + 7) < 2 ^ (32 * 6) := by
      rw [← hV]; exact hok.v2
    refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hb)
      (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun V vs6 e6 hVl => ?_
    rw [← hV] at hVl
    have hone : Has vs6 c.2.1 (if true then 1 else 0) := hc.2.1.mono (by ext_tac)
    refine Spec.last (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := emSV w) true hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hone.mono hv⟩) fun _ _ _ h => ?_
    unfold emAccSZW; rw [hs]; exact h
  · rw [Bool.eq_false_iff.2 hs]
    unfold gEmSPZ
    refine Spec.start fun vs0 hx => ?_
    refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
    refine Spec.gen_step (gThSer_spec ρ₀ (c := c) hok.lt hok.a8)
      (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩) fun o vs2 e2 ⟨hX1, hY1⟩ => ?_
    refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 197) (n := 7) (by norm_num)) (fun _ _ => trivial)
      fun T vs3 e3 hT => ?_
    refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := o.2) (y := o.1) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), hY1.mono (by ext_tac), hX1.mono (by ext_tac)⟩)
      fun Sm vs4 e4 hSm => ?_
    have lS : LV vs4 (Sm.take 7) 7 ((thSerXY w).2 + (thSerXY w).1) := hSm.take 7 (by norm_num) (by omega)
    refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Sm.take 7) (y := T) (n := 7))
      (fun vs hv => ⟨hc.mono (by ext_tac), lS.mono hv, hT.mono (by ext_tac)⟩) fun P vs5 e5 hP => ?_
    have hV : emSV w = ((thSerXY w).2 + (thSerXY w).1 - 2 ^ 197) / 2 ^ (32 * 0 + 7) := by
      unfold emSV; rw [ite_eq_right hs]
    have hb : ((thSerXY w).2 + (thSerXY w).1 - 2 ^ 197) / 2 ^ (32 * 0 + 7) < 2 ^ (32 * 6) := by
      rw [← hV]; exact hok.v2
    refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hb)
      (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv⟩) fun V vs6 e6 hVl => ?_
    rw [← hV] at hVl
    have hz : Has vs6 c.2.2 (if false then 1 else 0) := hc.2.2.mono (by ext_tac)
    refine Spec.last (gArcOutZ_spec ρ₀ (c := c) (V := V) (Vv := emSV w) false hok.v1 hok.v2)
      (fun vs hv => ⟨hc.mono (by ext_tac), hVl.mono hv, hz.mono hv⟩) fun _ _ _ h => ?_
    unfold emAccSZW; rw [Bool.eq_false_iff.2 hs]; exact h

/-! ## MathriIR -/

/-- The listed inputs of `Mathri.TMD.expm1InHard`: the word of `x` and that of the end toward zero. -/
def emHardZ : List (ℕ × ℕ) := Mathri.TMD.expm1InHard.map fun h => (h.1, Mathri.F64.zW h.2.1 h.2.2)

/-- The series, on the word of `x` twice on top: the program of the sign of `x`. -/
def emAccSZ0IR : Exp [.u64, .u64] .f64 :=
  .note (.rem "One series program per sign of x.") <|
  .ite (.ult (.var .zero) (.word 0x8000000000000000#64)) (emLinIR gEmSPZ [.u64, .u64])
    (emLinIR gEmSNZ [.u64, .u64])

/-- The body of `expm1_accurate_small_in`: the listed inputs, then the series. -/
def emAccSZIR : Exp [.u64] .f64 :=
  .let_ "ux" (.var .zero) (Mathri.F64.excIR (.word 0#64) emHardZ emAccSZ0IR)

set_option compiler.extract_closed false in
/-- `expm1_accurate_in`, on the word on top of the context. -/
def emAccPZCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "expm1_accurate_in" .cold
    (emLinIR (gEmPZ I D) [.u64]) (.tcons (.var .zero) .tnil)

set_option compiler.extract_closed false in
/-- `expm1_accurate_neg_in`, on the word on top of the context. -/
def emAccNZCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "expm1_accurate_neg_in" .cold
    (emLinIR (gEmNZ I D) [.u64]) (.tcons (.var .zero) .tnil)

set_option compiler.extract_closed false in
/-- `expm1_accurate_small_in`, on the word on top of the context. -/
def emAccSZCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "expm1_accurate_small_in" .cold
    emAccSZIR (.tcons (.var .zero) .tnil)

/-- The accurate paths as functions of the word. -/
def emAccPZF (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (emAccPZCall I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def emAccNZF (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (emAccNZCall I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

def emAccSZF (w : BitVec 64) : Binary64 :=
  (emAccSZCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem emAccPZCall_ir (I : ℕ) (D : A64Data) : AccIR (emAccPZCall I D) (emAccPZF I D) := fun _Γ ρ w =>
  (call_top _ "expm1_accurate_in" .cold (emLinIR (gEmPZ I D) [.u64]) w ρ).trans
    (call_top _ "expm1_accurate_in" .cold (emLinIR (gEmPZ I D) [.u64]) w .nil).symm

theorem emAccNZCall_ir (I : ℕ) (D : A64Data) : AccIR (emAccNZCall I D) (emAccNZF I D) := fun _Γ ρ w =>
  (call_top _ "expm1_accurate_neg_in" .cold (emLinIR (gEmNZ I D) [.u64]) w ρ).trans
    (call_top _ "expm1_accurate_neg_in" .cold (emLinIR (gEmNZ I D) [.u64]) w .nil).symm

theorem emAccSZCall_ir : AccIR emAccSZCall emAccSZF := fun _Γ ρ w =>
  (Mathri.Atan.arc_call_top _ "expm1_accurate_small_in" .cold emAccSZIR w ρ).trans
    (Mathri.Atan.arc_call_top _ "expm1_accurate_small_in" .cold emAccSZIR w .nil).symm

/-- **`expm1_accurate_in`** on the word `W` of `x`. -/
theorem emAccPZF_eval {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64LinOK D = true) {W : ℕ}
    (hok : EmPOK I D W) :
    emAccPZF I D (ow W) = ExecFloat.Binary.ofNatBits (emAccPZW D (ae64Red I W)) := by
  unfold emAccPZF emAccPZCall
  rw [call_top]
  exact prog_eval _ _ (word_cons_zero .nil (ow W)) (Nat.mod_lt _ (by norm_num)) fun xb => by
    rw [ow_toNat hok.w]; exact gEmPZ_spec _ hI hD hok

/-- **`expm1_accurate_neg_in`** on the word `W` of `x`. -/
theorem emAccNZF_eval {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64LinOK D = true) {W : ℕ}
    (hok : EmNOK I D W) :
    emAccNZF I D (ow W) = ExecFloat.Binary.ofNatBits (emAccNZW D (ae64Red I W)) := by
  unfold emAccNZF emAccNZCall
  rw [call_top]
  exact prog_eval _ _ (word_cons_zero .nil (ow W)) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _) fun xb => by
    rw [ow_toNat hok.w]; exact gEmNZ_spec _ hI hD hok

/-- A `let` of the top word. -/
theorem let_top_eval {nm : String} {Γ : List Ty} {t : Ty} (b : Exp (.u64 :: .u64 :: Γ) t) (w : BitVec 64) (ρ : Env Γ) :
    (Exp.let_ nm (.var .zero) b).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) =
      b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons w ρ)) := rfl

/-- **`expm1_accurate_small_in`** on the word `w` of `x`: the chain of the listed inputs. -/
theorem emAccSZF_eq (w : BitVec 64) :
    emAccSZF w = (Mathri.F64.excIR (.word 0#64) emHardZ emAccSZ0IR).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons w (.cons w .nil)) := by
  have h1 : emAccSZF w = emAccSZIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil) :=
    Mathri.Atan.arc_call_top _ "expm1_accurate_small_in" .cold emAccSZIR w .nil
  rw [h1, emAccSZIR]
  exact let_top_eval _ w .nil

/-- **The series** on the word `w` of `x`. -/
theorem emAccSZ0_eval {w : ℕ} (hok : EmSOK w) :
    emAccSZ0IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) (.cons (ow w) .nil)) =
      ExecFloat.Binary.ofNatBits (emAccSZW w) := by
  have hw := ow_toNat hok.lt
  by_cases hs : arcS w = true
  · have hlt : ¬ w < 2 ^ 63 := by simpa [arcS] using hs
    have e : emAccSZ0IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) (.cons (ow w) .nil)) =
        (emLinIR gEmSNZ [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (ow w) (.cons (ow w) .nil)) := by
      simp only [emAccSZ0IR, Exp.evalP, Env.get, hw]
      split_ifs with h
      · exact absurd h (by simpa using hlt)
      · rfl
    rw [e]
    exact prog_eval _ _ (word_cons_zero _ (ow w)) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _) fun xb => by
      rw [hw]; have := gEmSZ_spec (Γ₀ := [.u64, .u64]) (.cons (ow w) (.cons (ow w) .nil)) (xb := xb) hok
      rw [hs] at this; exact this
  · have hlt : w < 2 ^ 63 := by simpa [arcS] using hs
    have e : emAccSZ0IR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (ow w) (.cons (ow w) .nil)) =
        (emLinIR gEmSPZ [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (ow w) (.cons (ow w) .nil)) := by
      simp only [emAccSZ0IR, Exp.evalP, Env.get, hw]
      split_ifs with h
      · rfl
      · exact absurd (by simpa using hlt) h
    rw [e]
    exact prog_eval _ _ (word_cons_zero _ (ow w)) (Mathri.Atan.arcOutZ_lt hok.v1 hok.v2 _) fun xb => by
      rw [hw]; have := gEmSZ_spec (Γ₀ := [.u64, .u64]) (.cons (ow w) (.cons (ow w) .nil)) (xb := xb) hok
      rw [Bool.eq_false_iff.2 hs] at this; exact this

end Mathri.Expm1
