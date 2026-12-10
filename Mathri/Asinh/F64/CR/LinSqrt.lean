/-
The square root of the binary64 `asinh_cr`'s accurate path as the C function `asinh_sqrt`
(`gAsSqrt`): `asSqrt D W` in 6 limbs from the 12 limbs of `W`, `2^320 ≤ W < 2^380`. It is the body of
`atan`'s `arc_sqrt` (`Mathri.Atan.gSqrtBody`) from `W` on.
-/
import Mathri.Asinh.F64.CR.Acc
import Mathri.Atan.F64.CR.LinSqrtFn

namespace Mathri.Asinh

open Mathri.IR Mathri.IR.Lin Mathri.Atan
open Mathri.Log2 (ow ow_toNat ow_add ow_mul ow_sub ow_shr ow_shl)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The body of `gAsSqrt`: `asSqrt D W` from `W` at the words `0 … 11`. -/
def gAsSqrtBody (D : ArcAccData) : Gen (List ℕ) := do
  let c ← gCst
  let W := List.range' 0 12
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

theorem gAsSqrtBody_spec {D : ArcAccData} (hD : ArcLinOK D = true) {Wv : ℕ} (hW1 : 2 ^ 320 ≤ Wv)
    (hW2 : Wv < 2 ^ 380) :
    Spec (Γ₀ := []) .nil (gAsSqrtBody D)
      (fun vs => LV vs (List.range' 0 12) 12 Wv ∧ LV vs (List.range' 12 0) 0 0)
      (fun r vs => LV vs r 6 (asSqrt D Wv)) := by
  unfold gAsSqrtBody
  refine Spec.start fun vs0 ⟨hW, _⟩ => ?_
  refine Spec.gen_step (gCst_spec .nil) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  obtain ⟨hk29, hk1, hk2⟩ := sqk_facts hW1 hW2
  have hL : Wv.log2 < 380 := (Nat.log2_lt (by positivity)).2 hW2
  refine Spec.gen_step (gLogW_spec .nil (c := c) hW1)
    (fun vs hv => ⟨hc.mono hv, hW.mono (by ext_tac)⟩) fun L vs5 e5 hLw => ?_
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
  simp only [hYv, hWt, e190, hkd]
  rfl

/-- `S` as a call of the C function `asinh_sqrt`. -/
def gAsSqrt (D : ArcAccData) (W : List ℕ) : Gen (List ℕ) :=
  Gen.call "asinh_sqrt" .dontCare (12 + 0) (gAsSqrtBody D) (W ++ [])

theorem gAsSqrt_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {W : List ℕ} {Wv : ℕ}
    (hW1 : 2 ^ 320 ≤ Wv) (hW2 : Wv < 2 ^ 380) :
    Spec ρ₀ (gAsSqrt D W) (fun vs => LV vs W 12 Wv) (fun r vs => LV vs r 6 (asSqrt D Wv)) := by
  refine Spec.intro fun vs0 hW => ?_
  exact (call2_spec ρ₀ (b := []) (vb := 0) (gAsSqrtBody_spec hD hW1 hW2) hW.2.1 rfl).conseq
    (fun vs h => by subst h; exact ⟨hW, by simp [LV, Limbs, lval]⟩) fun _ _ h => h

end Mathri.Asinh
