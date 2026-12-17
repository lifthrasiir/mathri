/-
`expm1`'s accurate word programs `gEmP` and `gEmN` (`Mathri.Expm1.F64.CR.LinAcc`) on `exp10`'s
reduction (`Mathri.Exp10.gRedE10Y_spec`, `I ≈ 2^148·log2 10`): copies of their private specs with
that reduction (merge candidate: make `gEmP_spec` and `gEmN_spec` generic in the reduction).
-/
module

public import Mathri.Expm1.F64.CR.LinAcc
public import Mathri.Exp10.F64.CR.LinRed
import Mathri.Sinh.F64.CR.SinhLinAccB

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.Atan (aF arcA arcS arcOut gArcOut gArcOut_spec)
open Mathri.Expm1 (gEmP gEmN emBD emNV emAccPW emAccNW)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- What the program on `[1/16, 1024·log 2)` needs of the word `W` of `x`. -/
structure EmP10OK (I : ℕ) (D : A64Data) (W : ℕ) : Prop where
  w : W < 2 ^ 64
  e1 : 967 ≤ W / 2 ^ 52 % 2048
  e2 : W / 2 ^ 52 % 2048 ≤ 1031
  y : ae64Red I W < 2 ^ 140
  p1 : 2048 ≤ ae64Red I W / 2 ^ 128
  d1 : 2 ^ 123 ≤ emBD D (ae64Red I W)
  d2 : emBD D (ae64Red I W) < 2 ^ 129

theorem gEmP10_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : Mathri.Exp10.AE10Inst I) (hD : A64LinOK D = true)
    {xb W : ℕ} (hok : EmP10OK I D W) :
    Spec ρ₀ (gEmP I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (emAccPW D (ae64Red I W)))) := by
  set Y := ae64Red I W with hYd
  have hW := hok.w
  have hYp := hok.y
  have hp1 := hok.p1
  unfold gEmP
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (Mathri.Exp10.gRedE10Y_spec ρ₀ (xb := xb) (W := ow W) hI (by rw [ow_toNat hW]; exact hok.e1)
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
  refine Spec.gen_step (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := vD * 2 ^ 62) false (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hz.mono hv⟩) fun o vs16 e16 ho => ?_
  refine Spec.emit_step (w := ow ((Y / 2 ^ 128 - 2048) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hie.mono (by ext_tac)), ow_shl]) fun ies vs17 e17 hies => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (ho.mono (by ext_tac)) (hies.mono hv), trivial⟩)
    fun r vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  rw [ow_add]; exact (Mathri.Sinh.ow_mod64 _).symm


/-- What the program on `(-0x1.2b708872320e2p+5, -1/16]` needs of the word `W` of `x`. -/
structure EmN10OK (I : ℕ) (D : A64Data) (W : ℕ) : Prop where
  w : W < 2 ^ 64
  e1 : 967 ≤ W / 2 ^ 52 % 2048
  e2 : W / 2 ^ 52 % 2048 ≤ 1031
  y : ae64Red I W < 2 ^ 140
  p1 : 1993 ≤ ae64Red I W / 2 ^ 128
  p2 : ae64Red I W / 2 ^ 128 ≤ 2047
  v1 : 2 ^ 134 ≤ emNV D (ae64Red I W)
  v2 : emNV D (ae64Red I W) < 2 ^ 192

theorem gEmN10_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : Mathri.Exp10.AE10Inst I) (hD : A64LinOK D = true)
    {xb W : ℕ} (hok : EmN10OK I D W) :
    Spec ρ₀ (gEmN I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (emAccNW D (ae64Red I W)))) := by
  set Y := ae64Red I W with hYd
  have hW := hok.w
  have hYp := hok.y
  have hp1 := hok.p1
  have hp2 := hok.p2
  unfold gEmN
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (Mathri.Exp10.gRedE10Y_spec ρ₀ (xb := xb) (W := ow W) hI (by rw [ow_toNat hW]; exact hok.e1)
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
  exact Spec.last (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := emNV D Y) true hok.v1 hok.v2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hone.mono hv⟩) fun _ _ _ h => h


end Mathri.Exp10m1
