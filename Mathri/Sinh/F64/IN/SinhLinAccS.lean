/-
The accurate path of the binary64 `sinh_in` on `[2^-26, 1/16)` as one straight-line word program
(`gShAccSIn`): that of `mathri_sinh_cr` (`Mathri.Sinh.gShAccS`) with `atan`'s truncating output
(`Mathri.Atan.gArcOutZ`), computing the word `shAccSInW w` (`gShAccSIn_spec`), printed as the cold C
function `sinh_accurate_small_in` (`shAccSInCall`). The proof follows
`Mathri.Sinh.gShAccS_spec`, on `cr`'s Horner's scheme (`Mathri.Sinh.gShHor_spec`).
-/
module

public import Mathri.Sinh.F64.CR.SinhLinAccS
public import Mathri.Atan.F64.IN.LinAcc

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (aF arcA arcM arcE gDec gDec_spec gA gA_spec gA_val arcM_lt arcE_lt gArcOutZ
  gArcOutZ_spec arcOutZ_lt prog_eval)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Horner's scheme -/

/-! ## The program -/

/-- The word of the strict truncation of the series: `atan`'s truncating output. -/
def shAccSInW (w : ℕ) : ℕ := Mathri.Atan.arcOutZ (shAccSV w) false


/-- The accurate path on `[2^-26, 1/16)`, from the word `xb` of `a`. -/
def gShAccSIn (xb : ℕ) : Gen ℕ := do
  let c ⇐ gCst
  let d ⇐ Gen.noted
    "Accurate path for sinh a, 2^-26 <= a < 1/16, truncated: A = a in fixed point"
    (gDec c xb)
  let A ⇐ gA c d.2.1 d.2.2.2.1
  let U ⇐ Gen.noted
    "\nTaylor series: U = a^2, H = Horner's scheme on the coefficients in U"
    (gMulShr c A A 5 30 6)
  let H ⇐ gShHor c U (shCRCs 0 8)
  let W ⇐ Gen.noted
    "S = a + a^3*H(a^2)"
    (gMulShr c A U 5 30 6)
  let V ⇐ gMulShr c W H 5 30 6
  let S ⇐ Gen.noted "\nAdd, then convert S to binary64, truncating" (gAdd c A V)
  gArcOutZ c (S.take 6) c.2.2

/-- **The accurate path on `[2^-26, 1/16)` as a word program.** -/
private theorem gShAccSIn_spec (ρ₀ : Env Γ₀) {xb w : ℕ} (hw : w < 2 ^ 64) (hE1 : 967 ≤ arcE w)
    (hE2 : arcE w ≤ 1018) :
    Spec ρ₀ (gShAccSIn xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (shAccSInW w))) := by
  unfold gShAccSIn
  have hM := arcM_lt w
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hp : 2 ^ (arcE w - 885) ≤ 2 ^ 133 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp0 : 2 ^ 82 ≤ 2 ^ (arcE w - 885) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : arcA w < 2 ^ 186 := by
    unfold arcA
    calc arcM w * 2 ^ (arcE w - 885) < 2 ^ 53 * 2 ^ 133 :=
          Nat.mul_lt_mul_of_lt_of_le hM hp (by positivity)
      _ = 2 ^ 186 := by norm_num
  have hA0 : 2 ^ 134 ≤ arcA w := by
    unfold arcA
    calc 2 ^ 134 = 2 ^ 52 * 2 ^ 82 := by norm_num
      _ ≤ arcM w * 2 ^ (arcE w - 885) := Nat.mul_le_mul hM1 hp0
  set A := arcA w with hAd
  have hAA : A * A / 2 ^ (32 * 5 + 30) < 2 ^ 182 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc A * A < 2 ^ 186 * 2 ^ 186 := Nat.mul_lt_mul'' hA hA
      _ = 2 ^ 182 * 2 ^ (32 * 5 + 30) := by norm_num
  set U := A * A / 2 ^ (32 * 5 + 30) with hUd
  have hAU : A * U / 2 ^ (32 * 5 + 30) < 2 ^ 178 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc A * U < 2 ^ 186 * 2 ^ 182 := Nat.mul_lt_mul'' hA hAA
      _ = 2 ^ 178 * 2 ^ (32 * 5 + 30) := by norm_num
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨hix, hE, hMw, hm, hsg⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun Al vs3 e3 hAl => ?_
  rw [gA_val (show arcM w * 2 ^ (arcE w - 885) < 2 ^ 192 from lt_of_lt_of_le hA (by norm_num))
    (by omega)] at hAl
  change LV vs3 Al 6 A at hAl
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6
      (lt_of_lt_of_le hAA (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono hv, hAl.mono hv⟩) fun Ul vs4 e4 hUl => ?_
  rw [← hUd] at hUl
  refine Spec.gen_step (gShHor_spec ρ₀ (c := c) (U := U) (by omega) (shCRCs 0 8) (shCRCs_lt 8 0))
    (fun vs hv => ⟨hc.mono (by ext_tac), hUl.mono hv⟩) fun Hl vs5 e5 ⟨hHl, hHb⟩ => ?_
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6
      (lt_of_lt_of_le hAU (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono (by ext_tac), hUl.mono (by ext_tac)⟩)
    fun Wl vs6 e6 hWl => ?_
  set W := A * U / 2 ^ (32 * 5 + 30) with hWd
  set H := shCRHor U (shCRCs 0 8) with hHd
  have hWH : W * H / 2 ^ (32 * 5 + 30) < 2 ^ 177 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc W * H < 2 ^ 178 * 2 ^ 189 := Nat.mul_lt_mul'' hAU hHb
      _ = 2 ^ 177 * 2 ^ (32 * 5 + 30) := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6
      (lt_of_lt_of_le hWH (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hWl.mono (by ext_tac), hHl.mono (by ext_tac)⟩)
    fun Vl vs7 e7 hVl => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono (by ext_tac), hVl.mono hv⟩) fun Sl vs8 e8 hSl => ?_
  have hSv : A + W * H / 2 ^ (32 * 5 + 30) = shAccSV w := rfl
  rw [hSv] at hSl
  have hS1 : 2 ^ 134 ≤ shAccSV w := by rw [← hSv]; omega
  have hS2 : shAccSV w < 2 ^ 192 := by rw [← hSv]; omega
  have hS6 := hSl.take 6 (by norm_num) hS2
  have hz : Has vs8 c.2.2 (if false then 1 else 0) := hc.2.2.mono (by ext_tac)
  exact Spec.last (gArcOutZ_spec ρ₀ (c := c) false hS1 hS2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hS6.mono hv, hz.mono hv⟩) fun o vs _ h => h

/-! ## MathriIR -/

/-- The accurate path on `[2^-26, 1/16)` on the input word `inp 0`. -/
def gShAccSInX : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gShAccSIn x

/-- The accurate path on `[2^-26, 1/16)` as MathriIR, on the word on top of the context. -/
def shAccSInIR (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gShAccSInX 0).1 (gShAccSInX 0).2

private theorem shAccSInIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {w : BitVec 64} (hw : ρ.word 0 = w) (hE1 : 967 ≤ arcE w.toNat) (hE2 : arcE w.toNat ≤ 1018) :
    (shAccSInIR Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (shAccSInW w.toNat) := by
  have hM := arcM_lt w.toNat
  have hM1 : 2 ^ 52 ≤ arcM w.toNat := by unfold arcM; omega
  have hp0 : 2 ^ 82 ≤ 2 ^ (arcE w.toNat - 885) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA0 : 2 ^ 134 ≤ arcA w.toNat := by
    unfold arcA
    calc 2 ^ 134 = 2 ^ 52 * 2 ^ 82 := by norm_num
      _ ≤ arcM w.toNat * 2 ^ (arcE w.toNat - 885) := Nat.mul_le_mul hM1 hp0
  have hv : shAccSInW w.toNat < 2 ^ 64 := by
    unfold shAccSInW
    refine arcOutZ_lt (le_trans hA0 (Nat.le_add_right _ _)) ?_ _
    -- the bound of `S` as in `gShAccSIn_spec`
    have hp : 2 ^ (arcE w.toNat - 885) ≤ 2 ^ 133 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hA : arcA w.toNat < 2 ^ 186 := by
      unfold arcA
      calc arcM w.toNat * 2 ^ (arcE w.toNat - 885) < 2 ^ 53 * 2 ^ 133 :=
            Nat.mul_lt_mul_of_lt_of_le hM hp (by positivity)
        _ = 2 ^ 186 := by norm_num
    set A := arcA w.toNat
    have hAA : A * A / aF < 2 ^ 182 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc A * A < 2 ^ 186 * 2 ^ 186 := Nat.mul_lt_mul'' hA hA
        _ = 2 ^ 182 * aF := by norm_num [aF]
    have hAU : A * (A * A / aF) / aF < 2 ^ 178 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc A * (A * A / aF) < 2 ^ 186 * 2 ^ 182 := Nat.mul_lt_mul'' hA hAA
        _ = 2 ^ 178 * aF := by norm_num [aF]
    have hH : shCRHor (A * A / aF) (shCRCs 0 8) < 2 ^ 189 := by
      -- the bound of Horner's scheme, from its word program's
      have := shCRHor_err (u := A * A / aF) (by have : aF = 2 ^ 190 := rfl; omega) 7 0
      have h2 := this.2
      have : (shCRHor (A * A / aF) (shCRCs 0 8) : ℝ) < 2 ^ 189 := by linarith only [h2]
      exact_mod_cast this
    have hWH : A * (A * A / aF) / aF * shCRHor (A * A / aF) (shCRCs 0 8) / aF < 2 ^ 177 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc A * (A * A / aF) / aF * shCRHor (A * A / aF) (shCRCs 0 8) < 2 ^ 178 * 2 ^ 189 :=
            Nat.mul_lt_mul'' hAU hH
        _ = 2 ^ 177 * aF := by norm_num [aF]
    show A + A * (A * A / aF) / aF * shCRHor (A * A / aF) (shCRCs 0 8) / aF < 2 ^ 192
    omega
  exact prog_eval pool ρ hw hv fun xb => gShAccSIn_spec ρ w.isLt hE1 hE2

set_option compiler.extract_closed false in
/-- The accurate path on `[2^-26, 1/16)` as the cold C function `sinh_accurate_small_in`, on the word on
top of the context. -/
def shAccSInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["a"]) "sinh_accurate_small_in" .cold (shAccSInIR [.u64])
    (.tcons (.var .zero) .tnil)

/-- **The accurate path on `[2^-26, 1/16)` in MathriIR**, on the word `w` of `a`. -/
theorem shAccSInCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ)
    {w : BitVec 64} (hE1 : 967 ≤ arcE w.toNat) (hE2 : arcE w.toNat ≤ 1018) :
    (shAccSInCall Γ).evalP pool (.cons w ρ) = ExecFloat.Binary.ofNatBits (shAccSInW w.toNat) := by
  rw [shAccSInCall, Mathri.Atan.arc_call_top]
  exact shAccSInIR_eval _ _ (word_cons_zero .nil w) hE1 hE2

end Mathri.Sinh
