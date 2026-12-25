/-
The accurate path of the correctly rounded binary64 `sinh` on `[1/16, ∞)` as one straight-line word
program (`gShAccB`), proved to compute the Nat model `Mathri.Sinh.shAccBW` (`gShAccB_spec`), and as
the cold C function `sinh_accurate` (`shAccBCall`).

As `cosh`'s (`Mathri.Sinh.gChAcc`) up to the shifted `N⁻`; then `D = N⁺ - ⌊N⁻/2^d⌋` (`gSubSat`),
`atan`'s output on `D·2^61` (`Mathri.Atan.gArcOut`), and `ie⁺ = ⌊Y⁺/2^128⌋ - 2048` added to the
exponent field.
-/
module

public import Mathri.Sinh.F64.CR.SinhAccB
public import Mathri.Sinh.F64.CR.LinAcc
public import Mathri.Atan.F64.CR.LinAtan

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.Atan (gArcOut gArcOut_spec prog_eval)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The accurate path on `[1/16, ∞)`, from the word `xb` of `a = |x|`. -/
def gShAccB (I : ℕ) (D : A64Data) (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let Yp ⇐ Gen.noted
    "Accurate path for sinh a, a = |x| >= 1/16. Exp reduction of a and -a: Y = 2^ie 2^f"
    (gRedEY I xb)
  let sg ⇐ Gen.emit (.const 0x8000000000000000)
  let xn ⇐ Gen.emit (.add xb sg)
  let Yn ⇐ gRedEY I xn
  let op ⇐ Gen.noted "\nSplit Y into table index, fraction and exponent; R = 2^f kernel (a, -a)"
    (gSplit Yp)
  let Rp ⇐ gKer D op.1 op.2.1
  let oN ⇐ gSplit Yn
  let Rn ⇐ gKer D oN.1 oN.2.1
  let t ⇐ Gen.noted "\nAdd the leading 1 (2^128) to the kernels: N+ = R+ + 2^128, N- = R- + 2^128"
    (constLimbs (2 ^ 128) 6)
  let Nn ⇐ gAdd c Rn t
  let d ⇐ Gen.noted "Align e^-a to e^a: shift right by d = ie+ - ie-, as a product by 2^(160 - d)"
    (gSubW c op.2.2 oN.2.2)
  let k ⇐ Gen.emit (.const 160)
  let s ⇐ gSubW c k d
  let P ⇐ gPow2 c s 6
  let Sh ⇐ gMulShr c Nn P 5 0 6
  let Np ⇐ Gen.noted "D = N+ - (N- >> d), saturating: the difference e^a - e^-a" (gAdd c Rp t)
  let Dl ⇐ gSubSat c (Np.take 6) Sh
  let q ⇐ Gen.noted "\nRound D 2^61 (190 fraction bits) to a double; this scaling halves D"
    (constLimbs (2 ^ 61) 2)
  let V ⇐ gMulShr c Dl q 0 0 6
  let o ⇐ gArcOut c V c.2.2
  let b ⇐ Gen.emit (.const 2048)
  let ie ⇐ Gen.emit (.sub op.2.2 b)
  let ies ⇐ Gen.emit (.shl ie 52)
  Gen.emit (.add o ies)

theorem ow_mod64 (x : ℕ) : ow (x % 2 ^ 64) = ow x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- **The accurate path on `[1/16, ∞)` as a word program**: it computes the word
`shAccBW D Y⁺ Y⁻`, given the facts of the analysis on `Y⁺`, `Y⁻` and `D`. -/
private theorem gShAccB_spec (ρ₀ : Env Γ₀) {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64LinOK D = true)
    {xb W : ℕ} (hW : W < 2 ^ 63) (hE : 967 ≤ W / 2 ^ 52 % 2048) (hE' : W / 2 ^ 52 % 2048 ≤ 1032)
    (hYp : ae64Red I W < 2 ^ 140) (hYn : ae64Red I (W + 2 ^ 63) < 2 ^ 140)
    (hp1 : 2048 ≤ ae64Red I W / 2 ^ 128)
    (hD1 : 2 ^ 124 ≤ shBD D (ae64Red I W) (ae64Red I (W + 2 ^ 63)))
    (hD2 : shBD D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) < 2 ^ 129) :
    Spec ρ₀ (gShAccB I D xb) (fun vs => Has vs xb (ow W))
      (fun o vs => Has vs o (ow (shAccBW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))))) := by
  set Yp := ae64Red I W with hYpd
  set Yn := ae64Red I (W + 2 ^ 63) with hYnd
  have hWn : W + 2 ^ 63 < 2 ^ 64 := by omega
  unfold gShAccB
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
  -- `D = N⁺ - ⌊N⁻·2^s/2^160⌋`
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (x := Rp) (y := t) (n := 6) (vx := vRp) (vy := 2 ^ 128))
    (fun vs hv => ⟨hc.mono (by ext_tac), lRp.mono (by ext_tac), ht.mono (by ext_tac)⟩)
    fun Np vs17 e17 hNp => ?_
  have lNp6 : LV vs17 (Np.take 6) 6 (vRp + 2 ^ 128) := hNp.take 6 (by norm_num) (by omega)
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c) (x := Np.take 6) (y := Sh) (n := 6))
    (fun vs hv => ⟨hc.mono (by ext_tac), lNp6.mono hv, hSh.mono (by ext_tac)⟩) fun Dl vs18 e18 hDl => ?_
  set vD := shBD D Yp Yn with hvD
  have hDv : vRp + 2 ^ 128 - (vRn + 2 ^ 128) * 2 ^ S / 2 ^ (32 * 5 + 0) = vD := by
    rw [hvD, shBD, show 32 * 5 + 0 = 160 by norm_num, Nat.add_comm vRp]; rfl
  rw [hDv] at hDl
  -- `atan`'s output on `D·2^61`
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 61) (n := 2) (by norm_num)) (fun _ _ => trivial)
    fun q vs19 e19 hq => ?_
  have hb2 : vD * 2 ^ 61 / 2 ^ (32 * 0 + 0) < 2 ^ (32 * 6) := by
    rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one]; omega
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Dl) (b := q) (na := 6) (nb := 2) (va := vD)
      (vb := 2 ^ 61) (by norm_num) 0 (r := 0) (by norm_num) 6 hb2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDl.mono (by ext_tac), hq.mono hv⟩) fun V vs20 e20 hV => ?_
  rw [show 32 * 0 + 0 = 0 by norm_num, pow_zero, Nat.div_one] at hV
  have hz : Has vs20 c.2.2 (if false then 1 else 0) := hc.2.2.mono (by ext_tac)
  refine Spec.gen_step (gArcOut_spec ρ₀ (c := c) (V := V) (Vv := vD * 2 ^ 61) false (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono hv, hz.mono hv⟩) fun o vs21 e21 ho => ?_
  -- the exponent
  refine Spec.emit_step (w := ow 2048) (fun _ _ => rfl) fun b vs22 e22 hb => ?_
  refine Spec.emit_step (w := ow (Yp / 2 ^ 128 - 2048))
    (fun vs hv => by rw [sem_sub (hie0.mono (by ext_tac)) (hb.mono hv)]; exact ow_sub hp1 hiep)
    fun ie vs23 e23 hie => ?_
  refine Spec.emit_step (w := ow ((Yp / 2 ^ 128 - 2048) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (hie.mono hv), ow_shl]) fun ies vs24 e24 hies => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨sem_add (ho.mono (by ext_tac)) (hies.mono hv), trivial⟩)
    fun r vs _ h => ⟨h.1.1, h.1.2.trans ?_⟩
  rw [ow_add]; exact (ow_mod64 _).symm

/-! ## MathriIR -/

/-- The accurate path on `[1/16, ∞)` on the input word `inp 0`. -/
def gShAccBX (I : ℕ) (D : A64Data) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gShAccB I D x

/-- The accurate path on `[1/16, ∞)` as MathriIR, on the word on top of the context. -/
def shAccBIR (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gShAccBX I D 0).1 (gShAccBX I D 0).2

/-- What the word program needs of the word `W` of `a`, from the analysis. -/
structure ShAccBOK (I : ℕ) (D : A64Data) (W : ℕ) : Prop where
  w : W < 2 ^ 63
  e1 : 967 ≤ W / 2 ^ 52 % 2048
  e2 : W / 2 ^ 52 % 2048 ≤ 1032
  yp : ae64Red I W < 2 ^ 140
  yn : ae64Red I (W + 2 ^ 63) < 2 ^ 140
  p1 : 2048 ≤ ae64Red I W / 2 ^ 128
  d1 : 2 ^ 124 ≤ shBD D (ae64Red I W) (ae64Red I (W + 2 ^ 63))
  d2 : shBD D (ae64Red I W) (ae64Red I (W + 2 ^ 63)) < 2 ^ 129

private theorem shAccBIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {D : A64Data} (hI : AE64Inst I)
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : ℕ} (hw : ρ.word 0 = ow W)
    (hok : ShAccBOK I D W) :
    (shAccBIR I D Γ).evalP pool ρ =
      ExecFloat.Binary.ofNatBits (shAccBW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))) := by
  have hW : (ow W).toNat = W := ow_toNat (by have := hok.w; omega)
  exact prog_eval pool ρ hw (Nat.mod_lt _ (by norm_num)) fun xb => by
    rw [hW]
    exact gShAccB_spec ρ hI hD hok.w hok.e1 hok.e2 hok.yp hok.yn hok.p1 hok.d1 hok.d2

set_option compiler.extract_closed false in
/-- The accurate path on `[1/16, ∞)` as the cold C function `sinh_accurate`, on the word on top of
the context. -/
def shAccBCall (I : ℕ) (D : A64Data) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["w"]) "sinh_accurate" .cold (shAccBIR I D [.u64]) (.tcons (.var .zero) .tnil)

/-- **The accurate path on `[1/16, ∞)` in MathriIR**, on the word `W` of `a`. -/
theorem shAccBCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} {D : A64Data} (hI : AE64Inst I)
    (hD : A64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {W : ℕ} (hok : ShAccBOK I D W) :
    (shAccBCall I D Γ).evalP pool (.cons (ow W) ρ) =
      ExecFloat.Binary.ofNatBits (shAccBW D (ae64Red I W) (ae64Red I (W + 2 ^ 63))) := by
  rw [shAccBCall, call_top]
  exact shAccBIR_eval _ hI hD _ (word_cons_zero .nil (ow W)) hok

end Mathri.Sinh
