/-
The arctangent `θ(X, Y)` of the binary64 `atan`/`asin`/`acos` accurate path as a word program,
first part: the rotation (`gRot`) and the reciprocal (`gRecIter`).

From the 6 limbs of `X` and `Y` (`Y < 2^191`), `gRot` computes the word of `j = arcJ D X Y`
(`j < 256`, from the top limbs and the table `Q`), the 6 limbs of `T[j]`, the 6 limbs of
`D = ⌊X1/2^9⌋` and the 7 limbs of `Y1 = 128·Y - j·X` (`0` below zero, as on naturals), through
`X1 = 128·X + j·Y` in 8 limbs. `gRecIter` runs Newton's steps of `1/D` on 7 limbs: from
`D ≥ 2^188` every step lands below `2^193` (`Mathri.Atan.rec_lt`).
-/
import Mathri.Atan.F64.CR.LinBase
import Mathri.Atan.F64.CR.LinBound

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin
open Mathri.Log2 (ow ow_toNat ow_add ow_mul ow_sub ow_shr ow_shl ow_and ow_and32 limbTab limbTab_lt
  limbTab_length limbTab_val)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The full product. -/
theorem gMul_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {a b : List ℕ} {na nb va vb : ℕ}
    (hab : na * nb ≤ 2 ^ 20) :
    Spec ρ₀ (mulLimbs c.1 a b) (fun vs => Cst vs c ∧ LV vs a na va ∧ LV vs b nb vb)
      (fun o vs => LV vs o (na + nb) (va * vb)) := by
  refine Spec.start fun vs0 ⟨hc, ha, hb⟩ => ?_
  refine Spec.last (mulLimbs_spec ρ₀ (mask := c.1) a b (by rw [ha.2.1, hb.2.1]; exact hab))
    (fun vs hv => ⟨hc.1.mono hv, Limbs.mono ha.1 hv, Limbs.mono hb.1 hv⟩)
    fun o vs hv ⟨h1, h2, h3⟩ => ⟨h1, by rw [h2, ha.2.1, hb.2.1], ?_⟩
  rw [h3, lval_mono ha.1 hv, lval_mono hb.1 hv, ha.2.2, hb.2.2]

/-! ## The rotation -/

/-- From the 6 limbs of `X` and `Y`: the word of `j`, the 6 limbs of `T[j]` and of `⌊X1/2^9⌋`,
and the 7 limbs of `Y1`. -/
def gRot (D : ArcAccData) (c : ℕ × ℕ × ℕ) (X Y : List ℕ) : Gen (ℕ × List ℕ × List ℕ × List ℕ) := do
  let yt ← Gen.emit (.shr (Y.getD 5 0) 20)
  let xt ← Gen.emit (.shr (X.getD 5 0) 20)
  let m ← Gen.emit (.const (ow (2 ^ 10 - 1)))
  let xi ← Gen.emit (.and xt m)
  let q ← Gen.emit (.tab (wTab D.Q) xi)
  let jp ← Gen.emit (.mul yt q)
  let j ← Gen.emit (.shr jp 17)
  let c6 ← Gen.emit (.const (ow 6))
  let b ← Gen.emit (.mul j c6)
  let T ← tabLimbs (limbTab D.T 6 2048) b 0 6
  let c128 ← Gen.emit (.const (ow 128))
  let x128 ← mulLimbs c.1 [c128] X
  let jy ← mulLimbs c.1 [j] Y
  let X1 ← gAdd c x128 jy
  let y128 ← mulLimbs c.1 [c128] Y
  let jx ← mulLimbs c.1 [j] X
  let Y1 ← gSubSat c y128 jx
  let Dd ← gShr c X1 0 9 6
  return (j, T, Dd, Y1)

theorem rot_j_lt {Yv Q : ℕ} (hY : Yv < 2 ^ 191) (hQ : Q < 2 ^ 14) : Yv / 2 ^ 180 * Q / 2 ^ 17 < 256 := by
  have h1 : Yv / 2 ^ 180 < 2 ^ 11 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc Yv / 2 ^ 180 * Q < 2 ^ 11 * 2 ^ 14 := Nat.mul_lt_mul'' h1 hQ
    _ ≤ 256 * 2 ^ 17 := by norm_num

theorem rot_top {Yv : ℕ} (hY : Yv < 2 ^ 192) : Yv / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 20 = Yv / 2 ^ 180 := by
  rw [Nat.mod_eq_of_lt (a := Yv / 2 ^ (32 * 5)) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem gRot_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {c : ℕ × ℕ × ℕ}
    {X Y : List ℕ} {Xv Yv : ℕ} (hY : Yv < 2 ^ 191) :
    Spec ρ₀ (gRot D c X Y) (fun vs => Cst vs c ∧ LV vs X 6 Xv ∧ LV vs Y 6 Yv)
      (fun o vs => arcJ D Xv Yv < 256 ∧ Has vs o.1 (ow (arcJ D Xv Yv)) ∧
        LV vs o.2.1 6 (D.T.getD (arcJ D Xv Yv) 0) ∧
        LV vs o.2.2.1 6 ((Xv * 128 + arcJ D Xv Yv * Yv) / 2 ^ 9) ∧
        LV vs o.2.2.2 7 (Yv * 128 - arcJ D Xv Yv * Xv)) := by
  unfold gRot
  refine Spec.start fun vs0 ⟨hc, hX, hYl⟩ => ?_
  have hXlt := hX.lt
  have hYlt := hYl.lt
  set I := Xv / 2 ^ 180 % 1024 with hI
  have hIl : I < 1024 := Nat.mod_lt _ (by norm_num)
  have hQ := ArcLinOK.q hD hIl
  set J := arcJ D Xv Yv with hJ
  have hJe : J = Yv / 2 ^ 180 * D.Q.getD I 0 / 2 ^ 17 := rfl
  have hJl : J < 256 := hJe ▸ rot_j_lt hY hQ
  have hy11 : Yv / 2 ^ 180 < 2 ^ 11 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  refine Spec.emit_step (w := ow (Yv / 2 ^ 180))
    (fun vs hv => by rw [sem_shr ((hYl.limb (by norm_num)).mono hv), ow_shr (by omega), rot_top hYlt])
    fun yt vs1 e1 hyt => ?_
  refine Spec.emit_step (w := ow (Xv / 2 ^ (32 * 5) % 2 ^ 32 / 2 ^ 20))
    (fun vs hv => by rw [sem_shr ((hX.limb (by norm_num)).mono (by ext_tac)), ow_shr (by omega)])
    fun xt vs2 e2 hxt => ?_
  refine Spec.emit_step (w := ow (2 ^ 10 - 1)) (fun _ _ => rfl) fun m vs3 e3 hm => ?_
  refine Spec.emit_step (w := ow I) (fun vs hv => by
      rw [sem_and (hxt.mono (by ext_tac)) (hm.mono hv), ow_and (by omega) (by norm_num), seed_idx hXlt])
    fun xi vs4 e4 hxi => ?_
  refine Spec.emit_step (w := ow (D.Q.getD I 0)) (fun vs hv => by
      simp only [Ins.sem]; rw [(hxi.mono hv).2, wTab_read hIl]) fun q vs5 e5 hq => ?_
  refine Spec.emit_step (w := ow (Yv / 2 ^ 180 * D.Q.getD I 0))
    (fun vs hv => by rw [sem_mul (hyt.mono (by ext_tac)) (hq.mono hv), ow_mul]) fun jp vs6 e6 hjp => ?_
  have hjp64 : Yv / 2 ^ 180 * D.Q.getD I 0 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mul_lt_mul'' hy11 hQ) (by norm_num)
  refine Spec.emit_step (w := ow J)
    (fun vs hv => by rw [sem_shr (hjp.mono hv), ow_shr hjp64, ← hJe]) fun j vs7 e7 hj => ?_
  refine Spec.emit_step (w := ow 6) (fun _ _ => rfl) fun c6 vs8 e8 hc6 => ?_
  refine Spec.emit_step (w := ow (J * 6))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc6.mono hv), ow_mul]) fun b vs9 e9 hb => ?_
  have vb : (ow (J * 6)).toNat = 6 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.T 6 2048) (base := b) (b := ow (J * 6))
    (limbTab_lt D.T 6 2048) 0 6 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun T vs10 e10 ⟨hT1, hT2, hT3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJl (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (ArcLinOK.t hD hJl) (by norm_num))] at hT3
  have hTv : LV vs10 T 6 (D.T.getD J 0) := ⟨hT1, hT2, hT3⟩
  refine Spec.emit_step (w := ow 128) (fun _ _ => rfl) fun c128 vs11 e11 hc128 => ?_
  have h128 : LV vs11 [c128] 1 128 := LV.single hc128 (by norm_num)
  have hjv : LV vs11 [j] 1 J := LV.single (hj.mono (by ext_tac)) (by omega)
  refine Spec.gen_step (gMul_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), h128.mono hv, hX.mono (by ext_tac)⟩)
    fun x128 vs12 e12 hx128 => ?_
  refine Spec.gen_step (gMul_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hjv.mono (by ext_tac), hYl.mono (by ext_tac)⟩)
    fun jy vs13 e13 hjy => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hx128.mono (by ext_tac), hjy.mono hv⟩)
    fun X1 vs14 e14 hX1 => ?_
  refine Spec.gen_step (gMul_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), h128.mono (by ext_tac), hYl.mono (by ext_tac)⟩)
    fun y128 vs15 e15 hy128 => ?_
  refine Spec.gen_step (gMul_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hjv.mono (by ext_tac), hX.mono (by ext_tac)⟩)
    fun jx vs16 e16 hjx => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hy128.mono (by ext_tac), hjx.mono hv⟩)
    fun Y1 vs17 e17 hY1 => ?_
  have hX1b : (128 * Xv + J * Yv) / 2 ^ (32 * 0 + 9) < 2 ^ (32 * 6) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : J * Yv < 256 * 2 ^ 192 := Nat.mul_lt_mul'' hJl hYlt
    norm_num at hXlt this ⊢
    omega
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 6 hX1b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX1.mono (by ext_tac)⟩)
    fun Dd vs18 e18 hDd => ?_
  refine Spec.ret fun vs hv => ⟨hJl, hj.mono (by ext_tac), hTv.mono (by ext_tac), ?_, ?_⟩
  · exact (hDd.mono hv).eq (by rw [Nat.mul_comm 128 Xv])
  · exact (hY1.mono (by ext_tac)).eq (by rw [Nat.mul_comm 128 Yv])

/-! ## The reciprocal -/

/-- A Newton step of `1/D` on 7 limbs, `D` in 6. -/
def gRecStep (c : ℕ × ℕ × ℕ) (Dd R : List ℕ) : Gen (List ℕ) := do
  let e ← gMulShr c Dd R 5 30 7
  let k ← constLimbs (2 * aF) 7
  let d ← gSubSat c k e
  gMulShr c R (d.take 6) 5 30 7

theorem gRecStep_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Dd R : List ℕ} {Dv Rv : ℕ}
    (hD : 2 ^ 188 ≤ Dv) (hR : Rv < 2 ^ 194) :
    Spec ρ₀ (gRecStep c Dd R) (fun vs => Cst vs c ∧ LV vs Dd 6 Dv ∧ LV vs R 7 Rv)
      (fun o vs => LV vs o 7 (arcRecStep Dv Rv)) := by
  unfold gRecStep
  refine Spec.start fun vs0 ⟨hc, hDd, hRl⟩ => ?_
  have hDlt := hDd.lt
  have he : Dv * Rv / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 7) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Dv * Rv < 2 ^ (32 * 6) * 2 ^ 194 := Nat.mul_lt_mul'' hDlt hR
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 7 he)
    (fun vs hv => ⟨hc.mono hv, hDd.mono hv, hRl.mono hv⟩) fun e vs1 e1 hE => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * aF) (n := 7) (by norm_num [aF])) (fun _ _ => trivial)
    fun k vs2 e2 hk => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hE.mono (by ext_tac)⟩) fun d vs3 e3 hd => ?_
  have hd6 := hd.take 6 (by norm_num) (lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num [aF]))
  have hr : Rv * (2 * aF - Dv * Rv / 2 ^ (32 * 5 + 30)) / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 7) :=
    lt_of_lt_of_le (rec_lt (R := Rv) hD) (by norm_num)
  refine Spec.last (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 7 hr)
    (fun vs hv => ⟨hc.mono (by ext_tac), hRl.mono (by ext_tac), hd6.mono hv⟩)
    fun o vs hv h => h

/-- `n` Newton steps of `1/D`. -/
def gRecIter (c : ℕ × ℕ × ℕ) (Dd : List ℕ) : ℕ → List ℕ → Gen (List ℕ)
  | 0, R => pure R
  | n + 1, R => do
      let R' ← gRecStep c Dd R
      gRecIter c Dd n R'

theorem gRecIter_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Dd : List ℕ} {Dv : ℕ} (hD : 2 ^ 188 ≤ Dv) :
    ∀ (n : ℕ) (R : List ℕ) (Rv : ℕ), Rv < 2 ^ 194 →
      Spec ρ₀ (gRecIter c Dd n R) (fun vs => Cst vs c ∧ LV vs Dd 6 Dv ∧ LV vs R 7 Rv)
        (fun o vs => LV vs o 7 ((arcRecStep Dv)^[n] Rv))
  | 0, R, Rv, _ => by
      unfold gRecIter
      exact Spec.pure fun vs h => h.2.2
  | n + 1, R, Rv, hR => by
      unfold gRecIter
      refine Spec.start fun vs0 ⟨hc, hDd, hRl⟩ => ?_
      refine Spec.gen_step (gRecStep_spec ρ₀ (c := c) hD hR)
        (fun vs hv => ⟨hc.mono hv, hDd.mono hv, hRl.mono hv⟩) fun R' vs1 e1 hR' => ?_
      exact Spec.last (gRecIter_spec ρ₀ hD n R' _ (lt_trans (rec_lt hD) (by norm_num)))
        (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR'.mono hv⟩) fun _ _ _ h => h

end Mathri.Atan
