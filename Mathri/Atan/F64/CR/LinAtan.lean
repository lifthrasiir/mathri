/-
The accurate path of the correctly rounded binary64 `atan` as one straight-line word program
(`gAtan`), proved to compute the word `atanAcc D w` (`Mathri.Atan.atanAcc`), and as the cold C
function `atan_accurate` (`atanAccCall`).

Both arguments of `θ` are computed and selected by `|x| > 1`: `(F, A)` or `(M·2^138, 2^(1213-E))`
(the exponent `1213 - E` is `0` below zero, as on naturals); one call of `arc_theta`, then `θ` or
`PI2 - θ`, rounded by `gArcOut`. For every word, `X ∈ [F, 2F)` and `Y ≤ X`; the program needs of
`w` only that the rounded value is in `[2^134, 2^192)` (`ArcPreAtan`).
-/
module

public import Mathri.IR.LinInline
public import Mathri.Atan.F64.CR.LinDec
public import Mathri.Atan.F64.CR.LinThetaFn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin FloatLib.Floats

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The arguments of `θ` -/

private theorem atan_small {w : ℕ} (h : w % 2 ^ 63 ≤ 0x3ff0000000000000) : arcA w ≤ aF := by
  have hm : w % 2 ^ 52 = w % 2 ^ 63 % 2 ^ 52 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have hix := Nat.div_add_mod (w % 2 ^ 63) (2 ^ 52)
  have hE : arcE w ≤ 1023 := by unfold arcE; rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega
  unfold arcA
  rcases Nat.lt_or_ge (arcE w) 1023 with h1 | h1
  · have h2 : 2 ^ (arcE w - 885) ≤ 2 ^ 137 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc arcM w * 2 ^ (arcE w - 885) ≤ 2 ^ 53 * 2 ^ 137 := Nat.mul_le_mul (arcM_lt w).le h2
      _ = aF := by norm_num [aF]
  · have hE' : arcE w = 1023 := by omega
    have hf : w % 2 ^ 52 = 0 := by unfold arcE at hE'; omega
    rw [hE']; unfold arcM; rw [hf]; norm_num [aF]

private theorem atan_big_E {w : ℕ} (h : ¬ w % 2 ^ 63 ≤ 0x3ff0000000000000) : 1023 ≤ arcE w := by
  unfold arcE; rw [Nat.le_div_iff_mul_le (by norm_num)]; omega

/-- The arguments of `θ` as the program selects them: in `[F, 2F)`, `Y ≤ X`, and `V`. -/
theorem atan_xy (D : ArcAccData) (w : ℕ) :
    let inv := decide (0x3ff0000000000000 < w % 2 ^ 63)
    let Xv := if inv then arcM w * 2 ^ 138 else aF
    let Yv := if inv then 2 ^ (1213 - arcE w) % 2 ^ (32 * 6)
      else arcM w * (2 ^ (arcE w - 885) % 2 ^ (32 * 6)) % 2 ^ (32 * 6)
    aF ≤ Xv ∧ Xv < 2 * aF ∧ Yv ≤ Xv ∧
      atanV D w = if inv then D.PI2 - arcTheta D Xv Yv else arcTheta D Xv Yv := by
  intro inv Xv Yv
  have hM := arcM_lt w
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  by_cases h : w % 2 ^ 63 ≤ 0x3ff0000000000000
  · have hinv : inv = false := by simp [inv]; omega
    have hA := atan_small h
    have hY : Yv = arcA w := by
      simp only [Yv, hinv, Bool.false_eq_true, ↓reduceIte]
      exact gA_val (lt_of_le_of_lt hA (by norm_num [aF])) (by omega)
    simp only [Xv, hinv, Bool.false_eq_true, ↓reduceIte] at hY ⊢
    rw [hY]
    refine ⟨le_rfl, by norm_num [aF], hA, ?_⟩
    unfold atanV; rw [Mathri.IR.Lin.ite_t h]
  · have hinv : inv = true := by simp [inv]; omega
    have hE := atan_big_E h
    have h2 : 2 ^ (1213 - arcE w) ≤ 2 ^ 190 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hY : Yv = 2 ^ (1213 - arcE w) := by
      simp only [Yv, hinv, ↓reduceIte]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt h2 (by norm_num))
    simp only [Xv, hinv, ↓reduceIte] at hY ⊢
    rw [hY]
    refine ⟨by norm_num [aF]; omega, by norm_num [aF]; omega, by norm_num at h2 ⊢; omega, ?_⟩
    unfold atanV; rw [Mathri.IR.Lin.ite_f h]

/-! ## The program -/

/-- The accurate path of `atan`, from the word `xb` of `w`. -/
def gAtan (D : ArcAccData) (xb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
      "Slow path of atan, F = 2^190: theta(X, Y) is about atan(Y/X)*F. A = |x|*F."
      gCst
  let d ⇐ gDec c xb
  let A ⇐ gA c d.2.1 d.2.2.2.1
  let XB ⇐ Gen.noted "For |x| > 1: (X, Y) = (M*2^138, 2^(1213-e)), and atan x = pi/2 - theta."
    (gXB c d.2.2.1)
  let c1213 ⇐ Gen.emit (.const (ow 1213))
  let s2 ⇐ gSubW c c1213 d.2.1
  let YB ⇐ gPow2 c s2 6
  let FX ⇐ constLimbs aF 6
  let cO ⇐ Gen.noted "Otherwise (X, Y) = (F, A); inv tells whether |x| > 1."
    (Gen.emit (.const (ow 0x3ff0000000000000)))
  let inv ⇐ Gen.emit (.ltu cO d.1)
  let X ⇐ selLimbs inv XB FX
  let Y ⇐ selLimbs inv YB A
  let th ⇐ Gen.noted "V = theta or PI2 - theta (PI2 about (pi/2)*F); round V/F." (gTheta D X Y)
  let P ⇐ constLimbs D.PI2 7
  let Vi ⇐ gSubSat c P th
  let V ⇐ selLimbs inv Vi th
  gArcOut c (V.take 6) d.2.2.2.2

/-- **The accurate path of `atan` as a word program.** -/
private theorem gAtan_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hP : ArcPreAtan D w) :
    Spec ρ₀ (gAtan D xb) (fun vs => Has vs xb (ow w)) (fun o vs => Has vs o (ow (atanAcc D w))) := by
  unfold gAtan
  obtain ⟨hX1, hX2, hYX, hV⟩ := atan_xy D w
  set inv := decide (0x3ff0000000000000 < w % 2 ^ 63) with hinv
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨hix, hE, hM, hm, hsg⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun A vs3 e3 hA => ?_
  refine Spec.gen_step (gXB_spec ρ₀ (c := c) (arcM_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hM.mono (by ext_tac)⟩) fun XB vs4 e4 hXB => ?_
  refine Spec.emit_step (w := ow 1213) (fun _ _ => rfl) fun c1213 vs5 e5 hc1213 => ?_
  have hE11 := arcE_lt w
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := 1213) (B := arcE w) (by norm_num) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hc1213.mono hv, hE.mono (by ext_tac)⟩) fun s2 vs6 e6 hs2 => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 1213 - arcE w) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs2.mono hv⟩) fun YB vs7 e7 hYB => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := aF) (n := 6) (by norm_num [aF])) (fun _ _ => trivial)
    fun FX vs8 e8 hFX => ?_
  refine Spec.emit_step (w := ow 0x3ff0000000000000) (fun _ _ => rfl) fun cO vs9 e9 hcO => ?_
  have hix63 : w % 2 ^ 63 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if inv then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hcO.mono hv) (hix.mono (by ext_tac)), ow_ltu (by norm_num) hix63, hinv]
      (split_ifs <;> simp_all); omega) fun iv vs10 e10 hiv => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono hv, hXB.mono (by ext_tac), hFX.mono (by ext_tac)⟩) fun X vs11 e11 hX => ?_
  rw [sel01] at hX
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono (by ext_tac), hYB.mono (by ext_tac), hA.mono (by ext_tac)⟩) fun Y vs12 e12 hY => ?_
  rw [sel01] at hY
  refine Spec.gen_step (gTheta_spec ρ₀ hD hX1 hX2 hYX)
    (fun vs hv => ⟨hX.mono (by ext_tac), hY.mono hv⟩) fun th vs13 e13 hth => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7)
      (lt_of_lt_of_le (ArcLinOK.pi hD) (by norm_num))) (fun _ _ => trivial) fun P vs14 e14 hPI => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono hv, hth.mono (by ext_tac)⟩) fun Vi vs15 e15 hVi => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := iv))
    (fun vs hv => ⟨hiv.mono (by ext_tac), hVi.mono hv, hth.mono (by ext_tac)⟩) fun V vs16 e16 hVv => ?_
  rw [sel01, ← hV] at hVv
  have hV6 := hVv.take 6 (by norm_num) (lt_of_lt_of_le hP.2 (by norm_num))
  refine Spec.last (gArcOut_spec ρ₀ (c := c) (arcS w) hP.1 hP.2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hsg.mono (by ext_tac)⟩) fun o vs _ h => ?_
  rw [atanAcc_eq]; exact h

/-! ## MathriIR -/

/-- The accurate path of `atan` on the input word `inp 0`. -/
def gAtanX (D : ArcAccData) : Gen ℕ := do
  let x ⇐ Gen.emit (.inp 0)
  gAtan D x

/-- The accurate path of `atan` as MathriIR, on the word on top of the context. -/
def atanAccIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAtanX D 0).1 (gAtanX D 0).2

/-- From the triple of a whole program to the value of its chain. -/
theorem prog_eval {nm : String} (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {W : BitVec 64}
    (hw : ρ.word 0 = W) {g : ℕ → Gen ℕ} {v : ℕ} (hv : v < 2 ^ 64)
    (hg : ∀ xb, Spec ρ (g xb) (fun vs => Has vs xb (ow W.toNat)) (fun o vs => Has vs o (ow v))) :
    (Lin.compile (fun _ e => .ofBits64 e) Γ ((do let x ← Gen.named nm (Gen.emit (.inp 0)); g x : Gen ℕ) 0).1
        ((do let x ← Gen.named nm (Gen.emit (.inp 0)); g x : Gen ℕ) 0).2).evalP pool ρ =
      ExecFloat.Binary.ofNatBits v := by
  have hS : Spec ρ (do let x ← Gen.named nm (Gen.emit (.inp 0)); g x : Gen ℕ) (fun vs => vs = [])
      (fun o vs => Has vs o (ow v)) := by
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := W) (fun _ _ => by rw [← hw]; rfl) fun xb vs1 e1 hxb => ?_
    have hxb' : Has vs1 xb (ow W.toNat) := by
      refine ⟨hxb.1, hxb.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
      rw [ow_toNat W.isLt]
    exact Spec.last (hg xb) (fun vs hv => hxb'.mono hv) fun _ _ _ h => h
  generalize hG : (do let x ← Gen.named nm (Gen.emit (.inp 0)); g x : Gen ℕ) 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits v)
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- **The accurate path of `atan` in MathriIR**: with a word `w` on top of the context that meets
`ArcPreAtan`, the chain evaluates to the binary64 of word `atanAcc D w`. -/
theorem atanAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hw : ρ.word 0 = w) (hP : ArcPreAtan D w.toNat) :
    (atanAccIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (atanAcc D w.toNat) := by
  have hv : atanAcc D w.toNat < 2 ^ 64 := by rw [atanAcc_eq]; exact arcOut_lt hP.1 hP.2 _
  exact prog_eval pool ρ hw hv fun xb => gAtan_spec ρ hD w.isLt hP

/-- A call on the word on top of the context runs its body on that word alone. -/
theorem arc_call_top {prm : List String} (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} {t : Ty} (name : String)
    (h : Inline) (body : Exp [.u64] t) (w : BitVec 64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64]) (params := prm) name h body (.tcons (v# 0) .tnil)).evalP pool
        (.cons w ρ) =
      body.evalP pool (.cons w .nil) := rfl

set_option compiler.extract_closed false in
/-- The accurate path of `atan` as the cold C function `atan_accurate`, on the word on top of the
context. -/
def atanAccCall (D : ArcAccData) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "atan_accurate" .cold (atanAccIR D [.u64])
    (.tcons (v# 0) .tnil)

private theorem atanAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {w : BitVec 64} (hP : ArcPreAtan D w.toNat) :
    (atanAccCall D Γ).evalP pool (.cons w ρ) = ExecFloat.Binary.ofNatBits (atanAcc D w.toNat) := by
  rw [atanAccCall, arc_call_top]
  exact atanAccIR_eval pool hD _ (word_cons_zero .nil w) hP

end Mathri.Atan
