/-
The square root of the binary64 `asin`/`acos` accurate path as the C function `arc_sqrt`
(`gSqrt`): `arcSqrt D A` in 6 limbs from the 6 limbs of `A`, `0 < A ≤ F - 2^137`.
-/
import Mathri.Atan.F64.CR.LinSqrt

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin
open Mathri.Log2 (ow ow_toNat ow_add ow_mul ow_sub ow_shr ow_shl)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The body of `gSqrt`: `arcSqrt D A` from `A` at the words `0 … 5`. -/
def gSqrtBody (D : ArcAccData) : Gen (List ℕ) := do
  let c ← gCst
  let AA ← mulLimbs c.1 (List.range' 0 6) (List.range' 0 6)
  let FF ← constLimbs (aF * aF) 12
  let W ← gSubSat c FF AA
  let L ← gLogW c W
  let c379 ← Gen.emit (.const (ow 379))
  let t ← Gen.emit (.sub c379 L)
  let k ← Gen.emit (.shr t 1)
  let s ← Gen.emit (.shl k 1)
  let P ← gPow2 c s 2
  let WP ← mulLimbs c.1 W P
  let wt ← gShr c WP 5 30 6
  let y0 ← gSeed c D.SD wt 6
  let y ← gRsqIter c wt 4 y0
  let Sp ← gMulShr c wt y 5 30 6
  let p ← Gen.emit (.tab Mathri.Sin.c64Pow k)
  shrWin c.1 p (Sp ++ [c.2.2])

theorem sqrt_W {Av : ℕ} (h0 : 0 < Av) (h1 : Av + 2 ^ 137 ≤ aF) :
    2 ^ 320 ≤ aF * aF - Av * Av ∧ aF * aF - Av * Av < 2 ^ 380 := by
  have hA : Av ≤ 2 ^ 190 - 2 ^ 137 := by norm_num [aF] at h1 ⊢; omega
  have h2 : Av * Av ≤ (2 ^ 190 - 2 ^ 137) * (2 ^ 190 - 2 ^ 137) := Nat.mul_le_mul hA hA
  have h3 : 1 ≤ Av * Av := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h4 : 2 ^ 320 + (2 ^ 190 - 2 ^ 137) * (2 ^ 190 - 2 ^ 137) ≤ aF * aF := by norm_num [aF]
  have h5 : aF * aF = 2 ^ 380 := by norm_num [aF]
  omega

theorem gSqrtBody_spec {D : ArcAccData} (hD : ArcLinOK D = true) {Av : ℕ} (h0 : 0 < Av)
    (h1 : Av + 2 ^ 137 ≤ aF) :
    Spec (Γ₀ := []) .nil (gSqrtBody D)
      (fun vs => LV vs (List.range' 0 6) 6 Av ∧ LV vs (List.range' 6 0) 0 0)
      (fun r vs => LV vs r 6 (arcSqrt D Av)) := by
  unfold gSqrtBody
  refine Spec.start fun vs0 ⟨hA, _⟩ => ?_
  refine Spec.gen_step (gCst_spec .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gMul_spec .nil (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono hv, hA.mono (by ext_tac), hA.mono (by ext_tac)⟩) fun AA vs2 e2 hAA => ?_
  refine Spec.gen_step (gConst_spec .nil (c := aF * aF) (n := 12) (by norm_num [aF])) (fun _ _ => trivial)
    fun FF vs3 e3 hFF => ?_
  refine Spec.gen_step (gSubSat_spec .nil (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hFF.mono hv, hAA.mono (by ext_tac)⟩) fun W vs4 e4 hW => ?_
  obtain ⟨hW1, hW2⟩ := sqrt_W h0 h1
  set Wv := aF * aF - Av * Av with hWv
  obtain ⟨hk29, hk1, hk2⟩ := sqk_facts hW1 hW2
  have hL : Wv.log2 < 380 := (Nat.log2_lt (by positivity)).2 hW2
  refine Spec.gen_step (gLogW_spec .nil (c := c) hW1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hW.mono hv⟩) fun L vs5 e5 hLw => ?_
  refine Spec.emit_step (w := ow 379) (fun _ _ => rfl) fun c379 vs6 e6 hc379 => ?_
  refine Spec.emit_step (w := ow (379 - Wv.log2))
    (fun vs hv => by rw [sem_sub (hc379.mono hv) (hLw.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun t vs7 e7 ht => ?_
  set k := arcSqK Wv with hkd
  refine Spec.emit_step (w := ow k)
    (fun vs hv => by rw [sem_shr (ht.mono hv), ow_shr (by omega)]; rfl) fun kw vs8 e8 hkw => ?_
  refine Spec.emit_step (w := ow (2 * k))
    (fun vs hv => by rw [sem_shl (hkw.mono hv), ow_shl, Nat.pow_one, Nat.mul_comm]) fun s vs9 e9 hs => ?_
  refine Spec.gen_step (gPow2_spec .nil (c := c) (S := 2 * k) (by omega) 2 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P vs10 e10 hP => ?_
  have h4k : 2 ^ (2 * k) % 2 ^ (32 * 2) = 4 ^ k := by
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)), Nat.pow_mul]
  rw [h4k] at hP
  refine Spec.gen_step (gMul_spec .nil (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hW.mono (by ext_tac), hP.mono hv⟩) fun WP vs11 e11 hWP => ?_
  have hwtb : Wv * 4 ^ k / 2 ^ (32 * 5 + 30) < 2 ^ 190 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at hk2 ⊢; omega
  refine Spec.gen_step (gShr_spec' .nil (c := c) 5 (by norm_num) 6 (lt_trans hwtb (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hWP.mono hv⟩) fun wt vs12 e12 hwt => ?_
  set Wt := Wv * 4 ^ k / 2 ^ (32 * 5 + 30) with hWt
  have hwt1 : 2 ^ 188 ≤ Wt := by
    rw [hWt, Nat.le_div_iff_mul_le (by positivity)]; norm_num at hk1 ⊢; omega
  refine Spec.gen_step (gSeed_spec .nil (c := c) (A := D.SD) 6 (by norm_num) (fun i hi => ArcLinOK.sd hD hi))
    (fun vs hv => ⟨hc.mono (by ext_tac), hwt.mono hv⟩) fun y0 vs13 e13 hy0 => ?_
  refine Spec.gen_step (gRsqIter_spec .nil (c := c) hwt1 hwtb 4 y0 _)
    (fun vs hv => ⟨hc.mono (by ext_tac), hwt.mono (by ext_tac), hy0.mono hv⟩) fun y vs14 e14 hy => ?_
  set Yv := (arcRsqStep Wt)^[4] (D.SD.getD (Wt / 2 ^ 180 % 1024) 0 * 2 ^ 178) with hYv
  have hYlt := hy.lt
  have hSp : Wt * Yv / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Wt * Yv < 2 ^ 190 * 2 ^ (32 * 6) := Nat.mul_lt_mul'' hwtb hYlt
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec .nil (c := c) (by norm_num) 5 (by norm_num) 6 hSp)
    (fun vs hv => ⟨hc.mono (by ext_tac), hwt.mono (by ext_tac), hy.mono hv⟩) fun Sp vs15 e15 hS => ?_
  have hk32 : k < 32 := by omega
  refine Spec.emit_step (w := Mathri.Sin.c64Pow.getD k 0) (fun vs hv => by
      simp only [Ins.sem]
      rw [(hkw.mono (by ext_tac)).2, BitVec.toNat_setWidth, ow_toNat (by omega),
        show Mathri.Sin.c64Pow.length = 32 by simp [Mathri.Sin.c64Pow],
        Nat.mod_eq_of_lt (a := k) (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt hk32]) fun p vs16 e16 hp => ?_
  have hS7 : LV vs16 (Sp ++ [c.2.2]) 7 (Wt * Yv / 2 ^ (32 * 5 + 30)) :=
    (hS.pad (hc.2.2.mono (by ext_tac)) 1).mono e16
  refine Spec.last (shrWin_spec .nil (mask := c.1) (p := p) (Mathri.Sin.c64Pow_getD hk32) (Sp ++ [c.2.2]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hp.mono hv, Limbs.mono hS7.1 hv⟩) fun o vs hv ⟨h1, h2, h3⟩ => ?_
  rw [hS7.2.1] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h3, hS7.2.1, lval_mono hS7.1 hv, hS7.2.2, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hSp)]
  simp only [hYv, hWt, e190, hkd, hWv]
  rfl

/-- **`S` as a call** of the C function `arc_sqrt`: from the 6 limbs of `A`, `0 < A ≤ F - 2^137`,
the 6 limbs of `arcSqrt D A`. -/
def gSqrt (D : ArcAccData) (A : List ℕ) : Gen (List ℕ) :=
  Gen.call "arc_sqrt" .dontCare (6 + 0) (gSqrtBody D) (A ++ [])

theorem gSqrt_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {A : List ℕ} {Av : ℕ}
    (h0 : 0 < Av) (h1 : Av + 2 ^ 137 ≤ aF) :
    Spec ρ₀ (gSqrt D A) (fun vs => LV vs A 6 Av) (fun r vs => LV vs r 6 (arcSqrt D Av)) := by
  refine Spec.intro fun vs0 hA => ?_
  exact (call2_spec ρ₀ (b := []) (vb := 0) (gSqrtBody_spec hD h0 h1) hA.2.1 rfl).conseq
    (fun vs h => by subst h; exact ⟨hA, by simp [LV, Limbs, lval]⟩) fun _ _ h => h

end Mathri.Atan
