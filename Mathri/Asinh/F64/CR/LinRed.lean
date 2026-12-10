/-
The reduction of `v = V/2^376` in the accurate path of the binary64 `asinh_cr` as a straight-line word
program (`gAsRed`): from the 12 limbs of `V`, the words of `q = asQ V` and `j = asJ V`, and the 15 limbs
of `P = V·2^(1029 - q)·Rn[j]` (`asP`).

The word `asWv V` is `⌊V/2^(320 + r)⌋ + (log2 V + 646)·2^52` with `r = log2 V - 372`, from limbs 10
and 11 of `V`.
-/
import Mathri.Asinh.F64.CR.AccLogRed
import Mathri.Atan.F64.CR.LinSqrt
import Mathri.Atan.F64.CR.LinTheta
import Mathri.Log2.F64.CR.LinKernel

namespace Mathri.Asinh

open Mathri.IR Mathri.IR.Lin Mathri.Atan
open Mathri.Log2 (ow ow_toNat ow_add ow_mul ow_sub ow_shr ow_shl ow_and limbTab limbTab_lt
  limbTab_length limbTab_val L64AccData L64LinOK L64LinOK_spec)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `q`, `j` and `P` from the 12 limbs of `V`. -/
def gAsRed (D : L64AccData) (c : ℕ × ℕ × ℕ) (V : List ℕ) : Gen (ℕ × ℕ × List ℕ) := do
  let L ← gLogW c V
  let c372 ← Gen.emit (.const (ow 372))
  let r ← Gen.emit (.sub L c372)
  let p ← Gen.emit (.tab Mathri.Sin.c64Pow r)
  let N ← shrWin c.1 p (V.drop 10 ++ [c.2.2])
  let hi ← Gen.emit (.shl (N.getD 1 0) 32)
  let n ← Gen.emit (.add (N.getD 0 0) hi)
  let c646 ← Gen.emit (.const (ow 646))
  let e ← Gen.emit (.add L c646)
  let es ← Gen.emit (.shl e 52)
  let wv ← Gen.emit (.add n es)
  let cR ← Gen.emit (.const (ow 7201068154180949))
  let t ← Gen.emit (.add wv cR)
  let q ← Gen.emit (.shr t 52)
  let t45 ← Gen.emit (.shr t 45)
  let c127 ← Gen.emit (.const (ow (2 ^ 7 - 1)))
  let j ← Gen.emit (.and t45 c127)
  let c1029 ← Gen.emit (.const (ow 1029))
  let e5 ← Gen.emit (.sub c1029 q)
  let pw ← gPow2 c e5 1
  let Vs ← mulLimbs c.1 V pw
  let c2 ← Gen.emit (.const (ow 2))
  let b ← Gen.emit (.mul j c2)
  let R ← tabLimbs (limbTab D.Rn 2 256) b 0 2
  let P ← mulLimbs c.1 Vs R
  return (q, j, P)

/-- The pieces of `asWv`. -/
theorem asWv_facts {V : ℕ} (hV0 : 2 ^ 376 ≤ V) (hV1 : V < 2 ^ 381) :
    376 ≤ V.log2 ∧ V.log2 ≤ 380 ∧ asEv V = V.log2 - 376 ∧
      V / 2 ^ 320 / 2 ^ (V.log2 - 372) < 2 ^ 53 ∧
      asWv V = V / 2 ^ 320 / 2 ^ (V.log2 - 372) + (V.log2 + 646) * 2 ^ 52 := by
  have hV : V ≠ 0 := by positivity
  have h1 : 376 ≤ V.log2 := (Nat.le_log2 hV).2 hV0
  have h2 : V.log2 < 381 := (Nat.log2_lt hV).2 hV1
  have hs := Mathri.Sin.log2_shift (C := V) (k := 320) (le_trans (by norm_num) hV0)
  have hev : asEv V = V.log2 - 376 := by unfold asEv; omega
  have hlt : V < 2 ^ (V.log2 + 1) := Nat.lt_log2_self
  have e : V / 2 ^ 320 / 2 ^ (V.log2 - 372) = V / 2 ^ (324 + asEv V) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, hev]; congr 2; omega
  refine ⟨h1, by omega, hev, ?_, ?_⟩
  · rw [e, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [e]; unfold asWv; rw [hev]; congr 2; omega

theorem gAsRed_spec (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true) {c : ℕ × ℕ × ℕ}
    {V : List ℕ} {Vv : ℕ} (hV0 : 2 ^ 376 ≤ Vv) (hV1 : Vv < 2 ^ 381) :
    Spec ρ₀ (gAsRed D c V) (fun vs => Cst vs c ∧ LV vs V 12 Vv)
      (fun o vs => Has vs o.1 (ow (asQ Vv)) ∧ Has vs o.2.1 (ow (asJ Vv)) ∧
        LV vs o.2.2 15 (asP D Vv)) := by
  obtain ⟨hq1, hq2, hj, -⟩ := asRed_spec hV0 hV1
  obtain ⟨hL1, hL2, -, hN53, hWv⟩ := asWv_facts hV0 hV1
  have hRn := ((L64LinOK_spec hD).1 (asJ Vv) hj).1
  unfold gAsRed
  refine Spec.start fun vs0 ⟨hc, hV⟩ => ?_
  refine Spec.gen_step (gLogW_spec ρ₀ (c := c) (le_trans (by norm_num) hV0))
    (fun vs hv => ⟨hc.mono hv, hV.mono hv⟩) fun L vs1 e1 hL => ?_
  refine Spec.emit_step (w := ow 372) (fun _ _ => rfl) fun c372 vs2 e2 hc372 => ?_
  set r := Vv.log2 - 372 with hrd
  refine Spec.emit_step (w := ow r)
    (fun vs hv => by rw [sem_sub (hL.mono (by ext_tac)) (hc372.mono hv), ow_sub (by omega) (by omega)])
    fun rw' vs3 e3 hr => ?_
  have hr32 : r < 32 := by omega
  refine Spec.emit_step (w := Mathri.Sin.c64Pow.getD r 0) (fun vs hv => by
      simp only [Ins.sem]
      rw [(hr.mono hv).2, BitVec.toNat_setWidth, ow_toNat (by omega),
        show Mathri.Sin.c64Pow.length = 32 by simp [Mathri.Sin.c64Pow],
        Nat.mod_eq_of_lt (a := r) (b := 2 ^ 32) (by omega), Nat.mod_eq_of_lt hr32]) fun p vs4 e4 hp => ?_
  have hVd : LV vs4 (V.drop 10 ++ [c.2.2]) 3 (Vv / 2 ^ 320) := by
    have h1 : LV vs4 (V.drop 10) 2 (Vv / 2 ^ 320) :=
      ⟨Limbs.drop (hV.mono (by ext_tac)).1 10, by simp [hV.2.1], by
        rw [lval_drop (hV.mono (by ext_tac)).1, (hV.mono (by ext_tac)).2.2]⟩
    exact h1.pad (hc.2.2.mono (by ext_tac)) 1
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := c.1) (p := p) (Mathri.Sin.c64Pow_getD hr32)
      (V.drop 10 ++ [c.2.2]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hp.mono hv, Limbs.mono hVd.1 hv⟩)
    fun N vs5 e5 ⟨hN1, hN2, hN3⟩ => ?_
  rw [hVd.2.1] at hN2
  rw [lval_mono hVd.1 e5, hVd.2.2, hVd.2.1, Nat.mod_eq_of_lt (lt_trans hN53 (by norm_num))] at hN3
  set n := Vv / 2 ^ 320 / 2 ^ r with hnd
  have hNL : LV vs5 N 2 n := ⟨hN1, hN2, hN3⟩
  have hN0 := hNL.limb (k := 0) (by norm_num)
  have hN1' := hNL.limb (k := 1) (by norm_num)
  have hn1 : n / 2 ^ (32 * 1) % 2 ^ 32 = n / 2 ^ 32 := Nat.mod_eq_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega)
  rw [hn1] at hN1'
  rw [Nat.mul_zero, pow_zero, Nat.div_one] at hN0
  refine Spec.emit_step (w := ow (n / 2 ^ 32 * 2 ^ 32))
    (fun vs hv => by rw [sem_shl (hN1'.mono hv), ow_shl]) fun hi vs6 e6 hhi => ?_
  refine Spec.emit_step (w := ow n)
    (fun vs hv => by
      rw [sem_add (hN0.mono (by ext_tac)) (hhi.mono hv), ow_add]
      congr 1; have := Nat.mod_add_div n (2 ^ 32); rw [Nat.mul_comm] at this; omega)
    fun nw vs7 e7 hn => ?_
  refine Spec.emit_step (w := ow 646) (fun _ _ => rfl) fun c646 vs8 e8 hc646 => ?_
  refine Spec.emit_step (w := ow (Vv.log2 + 646))
    (fun vs hv => by rw [sem_add (hL.mono (by ext_tac)) (hc646.mono hv), ow_add]) fun e vs9 e9 he => ?_
  refine Spec.emit_step (w := ow ((Vv.log2 + 646) * 2 ^ 52))
    (fun vs hv => by rw [sem_shl (he.mono hv), ow_shl]) fun es vs10 e10 hes => ?_
  refine Spec.emit_step (w := ow (asWv Vv))
    (fun vs hv => by rw [sem_add (hn.mono (by ext_tac)) (hes.mono hv), ow_add, hWv])
    fun wv vs11 e11 hwv => ?_
  refine Spec.emit_step (w := ow 7201068154180949) (fun _ _ => rfl) fun cR vs12 e12 hcR => ?_
  have hWlt : asWv Vv + 7201068154180949 < 2 ^ 64 := by rw [hWv]; omega
  refine Spec.emit_step (w := ow (asWv Vv + 7201068154180949))
    (fun vs hv => by rw [sem_add (hwv.mono (by ext_tac)) (hcR.mono hv), ow_add]) fun t vs13 e13 ht => ?_
  refine Spec.emit_step (w := ow (asQ Vv))
    (fun vs hv => by rw [sem_shr (ht.mono hv), ow_shr hWlt]; rfl) fun q vs14 e14 hq => ?_
  refine Spec.emit_step (w := ow ((asWv Vv + 7201068154180949) / 2 ^ 45))
    (fun vs hv => by rw [sem_shr (ht.mono (by ext_tac)), ow_shr hWlt]) fun t45 vs15 e15 ht45 => ?_
  refine Spec.emit_step (w := ow (2 ^ 7 - 1)) (fun _ _ => rfl) fun c127 vs16 e16 hc127 => ?_
  refine Spec.emit_step (w := ow (asJ Vv))
    (fun vs hv => by
      rw [sem_and (ht45.mono (by ext_tac)) (hc127.mono hv), ow_and (by omega) (by norm_num)]; rfl)
    fun j vs17 e17 hjw => ?_
  refine Spec.emit_step (w := ow 1029) (fun _ _ => rfl) fun c1029 vs18 e18 hc1029 => ?_
  refine Spec.emit_step (w := ow (1029 - asQ Vv))
    (fun vs hv => by rw [sem_sub (hc1029.mono hv) (hq.mono (by ext_tac)), ow_sub hq2 (by norm_num)])
    fun e5 vs19 e19 he5 => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 1029 - asQ Vv) (by omega) 1 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), he5.mono hv⟩) fun pw vs20 e20 hpw => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hpw
  refine Spec.gen_step (gMul_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hV.mono (by ext_tac), hpw.mono hv⟩) fun Vs vs21 e21 hVs => ?_
  refine Spec.emit_step (w := ow 2) (fun _ _ => rfl) fun c2 vs22 e22 hc2 => ?_
  refine Spec.emit_step (w := ow (asJ Vv * 2))
    (fun vs hv => by rw [sem_mul (hjw.mono (by ext_tac)) (hc2.mono hv), ow_mul]) fun b vs23 e23 hb => ?_
  have vb : (ow (asJ Vv * 2)).toNat = 2 * asJ Vv := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.Rn 2 256) (base := b) (b := ow (asJ Vv * 2))
    (limbTab_lt D.Rn 2 256) 0 2 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun R vs24 e24 ⟨hR1, hR2, hR3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hj (by norm_num), Nat.mod_eq_of_lt (by simpa using hRn)] at hR3
  refine Spec.gen_step (gMul_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hVs.mono (by ext_tac), LV.mono (v := D.Rn.getD (asJ Vv) 0) ⟨hR1, hR2, hR3⟩ hv⟩)
    fun P vs25 e25 hP => ?_
  exact Spec.ret fun vs hv => ⟨hq.mono (by ext_tac), hjw.mono (by ext_tac), (hP.mono hv).eq rfl⟩

end Mathri.Asinh
