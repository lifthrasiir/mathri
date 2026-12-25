/-
The arctangent `θ'` of the binary64 `atan2` accurate path as a word program, first part: what the
program needs of the data (`A2LinOK`), the rotation (`gBRot`) and the reciprocal (`gBRecIter`), on
32-bit limbs as the binary64 `atan`'s (`Mathri.Atan.gRot`), at `F = 2^254`.

From the 8 limbs of `X` and `Y` (`Y < 2^255`), `gBRot` computes the word of `j = bJ D X Y`
(`j < 256`), the 8 limbs of `T[j]`, the 8 limbs of `D = ⌊X1/2^9⌋` and the 9 limbs of
`128·Y - j·X` (`0` below zero, as on naturals), through `X1 = 128·X + j·Y` in 9 limbs. `gBRecIter`
runs Newton's steps of `1/D` on 9 limbs: from `D ≥ 2^252` every step lands below `2^257`.
-/
module

public import Mathri.Atan2.F64.CR.Acc
public import Mathri.Atan.F64.CR.LinTheta
import Mathri.Atan.F64.CR.LinBound

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin
open Mathri.Atan (wTab wTab_read rec_fine_gen)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## What the word program needs of the data -/

/-- Every entry of the seeds and of `Q` below `2^14`, of `T` below `2^254`, and `PI2` below
`2^255` (stated on the elements, so the kernel walks each list once). -/
def A2LinOK (D : A2AccData) : Bool :=
  D.RD.all (fun v => decide (v < 2 ^ 14)) && D.Q.all (fun v => decide (v < 2 ^ 14)) &&
    D.T.all (fun v => decide (v < 2 ^ 254)) && decide (D.PI2 < 2 ^ 255)

private theorem a2LinOK_parts {D : A2AccData} (h : A2LinOK D = true) :
    D.RD.all (fun v => decide (v < 2 ^ 14)) = true ∧ D.Q.all (fun v => decide (v < 2 ^ 14)) = true ∧
      D.T.all (fun v => decide (v < 2 ^ 254)) = true ∧ D.PI2 < 2 ^ 255 := by
  simp only [A2LinOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem A2LinOK.rd {D : A2AccData} (h : A2LinOK D = true) (i : ℕ) : D.RD.getD i 0 < 2 ^ 14 :=
  getD_lt_of_all (a2LinOK_parts h).1 (by norm_num) i

private theorem A2LinOK.q {D : A2AccData} (h : A2LinOK D = true) (i : ℕ) : D.Q.getD i 0 < 2 ^ 14 :=
  getD_lt_of_all (a2LinOK_parts h).2.1 (by norm_num) i

private theorem A2LinOK.t {D : A2AccData} (h : A2LinOK D = true) (j : ℕ) : D.T.getD j 0 < 2 ^ 254 :=
  getD_lt_of_all (a2LinOK_parts h).2.2.1 (by norm_num) j

theorem A2LinOK.pi {D : A2AccData} (h : A2LinOK D = true) : D.PI2 < 2 ^ 255 :=
  (a2LinOK_parts h).2.2.2

/-- The top bits `⌊Z/2^244⌋` of `Z < 2^256`, from its top limb. -/
private theorem b_top {Z : ℕ} (hZ : Z < 2 ^ 256) : Z / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 20 = Z / 2 ^ 244 := by
  rw [Nat.mod_eq_of_lt (a := Z / 2 ^ (32 * 7)) (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-! ## The rotation -/

/-- From the 8 limbs of `X` and `Y`: the word of `j`, the 8 limbs of `T[j]` and of `⌊X1/2^9⌋`,
and the 9 limbs of `128·Y - j·X`. -/
def gBRot (D : A2AccData) (c : ℕ × ℕ × ℕ) (X Y : List ℕ) :
    Gen (ℕ × List ℕ × List ℕ × List ℕ) := do
  let yt ⇐ Gen.noted "Rotation: j is close to 128*Y/X from below, by a table of reciprocals" <|
           Gen.noted "on the top bits, so that arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)."
    (Gen.emit (.shr (Y.getD 7 0) 20))
  let xt ⇐ Gen.emit (.shr (X.getD 7 0) 20)
  let m ⇐ Gen.emit (.const (ow (2 ^ 10 - 1)))
  let xi ⇐ Gen.emit (.and xt m)
  let q ⇐ Gen.emit (.tab "" (wTab D.Q) xi)
  let jp ⇐ Gen.emit (.mul yt q)
  let j ⇐ Gen.emit (.shr jp 17)
  let c8 ⇐ Gen.emit (.const (ow 8))
  let b ⇐ Gen.emit (.mul j c8)
  let T ⇐ Gen.noted "T = arctan(j/128) * 2^254." (tabLimbs "" (limbTab D.T 8 2048) b 0 8)
  let c128 ⇐ Gen.noted "Dd = X1/2^9 with X1 = 128*X + j*Y, and Y1 = 128*Y - j*X (0 if negative)."
    (Gen.emit (.const (ow 128)))
  let x128 ⇐ mulLimbs c.1 [c128] X
  let jy ⇐ mulLimbs c.1 [j] Y
  let X1 ⇐ gAdd c x128 jy
  let y128 ⇐ mulLimbs c.1 [c128] Y
  let jx ⇐ mulLimbs c.1 [j] X
  let Y1 ⇐ gSubSat c y128 jx
  let Dd ⇐ gShr c X1 0 9 8
  return (j, T, Dd, Y1)

private theorem b_j_lt {Yv Q : ℕ} (hY : Yv < 2 ^ 255) (hQ : Q < 2 ^ 14) : Yv / 2 ^ 244 * Q / 2 ^ 17 < 256 := by
  have h1 : Yv / 2 ^ 244 < 2 ^ 11 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc Yv / 2 ^ 244 * Q < 2 ^ 11 * 2 ^ 14 := Nat.mul_lt_mul'' h1 hQ
    _ ≤ 256 * 2 ^ 17 := by norm_num

theorem gBRot_spec (ρ₀ : Env Γ₀) {D : A2AccData} (hD : A2LinOK D = true) {c : ℕ × ℕ × ℕ}
    {X Y : List ℕ} {Xv Yv : ℕ} (hY : Yv < 2 ^ 255) :
    Spec ρ₀ (gBRot D c X Y) (fun vs => Cst vs c ∧ LV vs X 8 Xv ∧ LV vs Y 8 Yv)
      (fun o vs => bJ D Xv Yv < 256 ∧ Has vs o.1 (ow (bJ D Xv Yv)) ∧
        LV vs o.2.1 8 (D.T.getD (bJ D Xv Yv) 0) ∧
        LV vs o.2.2.1 8 ((Xv * 128 + bJ D Xv Yv * Yv) / 2 ^ 9) ∧
        LV vs o.2.2.2 9 (Yv * 128 - bJ D Xv Yv * Xv)) := by
  unfold gBRot
  refine Spec.start fun vs0 ⟨hc, hX, hYl⟩ => ?_
  have hXlt := hX.lt
  have hYlt := hYl.lt
  set I := Xv / 2 ^ 244 % 1024 with hI
  have hIl : I < 1024 := Nat.mod_lt _ (by norm_num)
  have hQ := A2LinOK.q hD I
  set J := bJ D Xv Yv with hJ
  have hJe : J = Yv / 2 ^ 244 * D.Q.getD I 0 / 2 ^ 17 := rfl
  have hJl : J < 256 := hJe ▸ b_j_lt hY hQ
  have hy11 : Yv / 2 ^ 244 < 2 ^ 11 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hx12 : Xv / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 20 < 2 ^ 12 := by
    rw [b_top (by omega), Nat.div_lt_iff_lt_mul (by positivity)]; omega
  refine Spec.emit_step (w := ow (Yv / 2 ^ 244))
    (fun vs hv => by
      rw [sem_shr ((hYl.limb (by norm_num)).mono hv), ow_shr (by omega), b_top (by omega)])
    fun yt vs1 e1 hyt => ?_
  refine Spec.emit_step (w := ow (Xv / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 20))
    (fun vs hv => by rw [sem_shr ((hX.limb (by norm_num)).mono (by ext_tac)), ow_shr (by omega)])
    fun xt vs2 e2 hxt => ?_
  refine Spec.emit_step (w := ow (2 ^ 10 - 1)) (fun _ _ => rfl) fun m vs3 e3 hm => ?_
  refine Spec.emit_step (w := ow I) (fun vs hv => by
      rw [sem_and (hxt.mono (by ext_tac)) (hm.mono hv), ow_and (by omega) (by norm_num),
        b_top (by omega)]
      rfl)
    fun xi vs4 e4 hxi => ?_
  refine Spec.emit_step (w := ow (D.Q.getD I 0)) (fun vs hv => by
      simp only [Ins.sem]; rw [(hxi.mono hv).2, wTab_read hIl]) fun q vs5 e5 hq => ?_
  refine Spec.emit_step (w := ow (Yv / 2 ^ 244 * D.Q.getD I 0))
    (fun vs hv => by rw [sem_mul (hyt.mono (by ext_tac)) (hq.mono hv), ow_mul]) fun jp vs6 e6 hjp => ?_
  have hjp64 : Yv / 2 ^ 244 * D.Q.getD I 0 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mul_lt_mul'' hy11 hQ) (by norm_num)
  refine Spec.emit_step (w := ow J)
    (fun vs hv => by rw [sem_shr (hjp.mono hv), ow_shr hjp64, ← hJe]) fun j vs7 e7 hj => ?_
  refine Spec.emit_step (w := ow 8) (fun _ _ => rfl) fun c8 vs8 e8 hc8 => ?_
  refine Spec.emit_step (w := ow (J * 8))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc8.mono hv), ow_mul]) fun b vs9 e9 hb => ?_
  have vb : (ow (J * 8)).toNat = 8 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.T 8 2048) (base := b) (b := ow (J * 8))
    (limbTab_lt D.T 8 2048) 0 8 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun T vs10 e10 ⟨hT1, hT2, hT3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJl (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (A2LinOK.t hD J) (by norm_num))] at hT3
  have hTv : LV vs10 T 8 (D.T.getD J 0) := ⟨hT1, hT2, hT3⟩
  refine Spec.emit_step (w := ow 128) (fun _ _ => rfl) fun c128 vs11 e11 hc128 => ?_
  have h128 : LV vs11 [c128] 1 128 := LV.single hc128 (by norm_num)
  have hjv : LV vs11 [j] 1 J := LV.single (hj.mono (by ext_tac)) (by omega)
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), h128.mono hv, hX.mono (by ext_tac)⟩)
    fun x128 vs12 e12 hx128 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hjv.mono (by ext_tac), hYl.mono (by ext_tac)⟩)
    fun jy vs13 e13 hjy => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hx128.mono (by ext_tac), hjy.mono hv⟩)
    fun X1 vs14 e14 hX1 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), h128.mono (by ext_tac), hYl.mono (by ext_tac)⟩)
    fun y128 vs15 e15 hy128 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hjv.mono (by ext_tac), hX.mono (by ext_tac)⟩)
    fun jx vs16 e16 hjx => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hy128.mono (by ext_tac), hjx.mono hv⟩)
    fun Y1 vs17 e17 hY1 => ?_
  have hX1b : (128 * Xv + J * Yv) / 2 ^ (32 * 0 + 9) < 2 ^ (32 * 8) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : J * Yv < 256 * 2 ^ 255 := Nat.mul_lt_mul'' hJl hY
    norm_num at hXlt this ⊢
    omega
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 0 (by norm_num) 8 hX1b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hX1.mono (by ext_tac)⟩)
    fun Dd vs18 e18 hDd => ?_
  refine Spec.ret fun vs hv => ⟨hJl, hj.mono (by ext_tac), hTv.mono (by ext_tac), ?_, ?_⟩
  · exact (hDd.mono hv).eq (by rw [Nat.mul_comm 128 Xv])
  · exact (hY1.mono (by ext_tac)).eq (by rw [Nat.mul_comm 128 Yv])

/-! ## The reciprocal -/

/-- A step from `D ≥ 2^252` lands below `2^257`. -/
theorem b_rec_lt {Dd R : ℕ} (hD : 2 ^ 252 ≤ Dd) : bRecStep Dd R < 2 ^ 257 := by
  have h : 4 * Dd * bRecStep Dd R ≤ (2 * bF + 1) ^ 2 := rec_fine_gen (by norm_num [bF])
  by_contra hc
  have : 4 * 2 ^ 252 * 2 ^ 257 ≤ 4 * Dd * bRecStep Dd R :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) (not_lt.1 hc)
  have : (2 * bF + 1) ^ 2 < 4 * 2 ^ 252 * 2 ^ 257 := by norm_num [bF]
  omega

/-- The seed index `⌊D/2^244⌋ mod 1024`, from the top limb of `D < 2^256`. -/
private theorem b_seed_idx {Z : ℕ} (hZ : Z < 2 ^ 256) :
    Z / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 20 % 2 ^ 10 = Z / 2 ^ 244 % 1024 := by
  rw [b_top hZ]; rfl

/-- The seed `RD[⌊D/2^244⌋ mod 1024]·2^242` in 9 limbs, from the 8 limbs of `D`. -/
def gBSeed (c : ℕ × ℕ × ℕ) (A : List ℕ) (Z : List ℕ) : Gen (List ℕ) := do
  let t ⇐ Gen.noted "Seed of 1/Z: a table value on the top bits of Z, placed at its scale."
    (Gen.emit (.shr (Z.getD 7 0) 20))
  let m ⇐ Gen.emit (.const (ow (2 ^ 10 - 1)))
  let i ⇐ Gen.emit (.and t m)
  let a ⇐ Gen.emit (.tab "" (wTab A) i)
  let s ⇐ Gen.emit (.shl a 18)
  return List.replicate 7 c.2.2 ++ [s] ++ List.replicate 1 c.2.2

theorem gBSeed_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {A Z : List ℕ} {Zv : ℕ}
    (hA : ∀ i, A.getD i 0 < 2 ^ 14) :
    Spec ρ₀ (gBSeed c A Z) (fun vs => Cst vs c ∧ LV vs Z 8 Zv)
      (fun o vs => LV vs o 9 (A.getD (Zv / 2 ^ 244 % 1024) 0 * 2 ^ 242)) := by
  unfold gBSeed
  refine Spec.start fun vs0 ⟨hc, hZ⟩ => ?_
  have hZlt := hZ.lt
  have hz7 := hZ.limb (k := 7) (by norm_num)
  set I := Zv / 2 ^ 244 % 1024 with hI
  have hIl : I < 1024 := Nat.mod_lt _ (by norm_num)
  have hAI := hA I
  refine Spec.emit_step (w := ow (Zv / 2 ^ (32 * 7) % 2 ^ 32 / 2 ^ 20))
    (fun vs hv => by rw [sem_shr (hz7.mono hv), ow_shr (by omega)]) fun t vs1 e1 ht => ?_
  refine Spec.emit_step (w := ow (2 ^ 10 - 1)) (fun _ _ => rfl) fun m vs2 e2 hm => ?_
  refine Spec.emit_step (w := ow I) (fun vs hv => by
      rw [sem_and (ht.mono (by ext_tac)) (hm.mono hv), ow_and (by omega) (by norm_num),
        b_seed_idx hZlt])
    fun i vs3 e3 hi => ?_
  refine Spec.emit_step (w := ow (A.getD I 0)) (fun vs hv => by
      simp only [Ins.sem]; rw [(hi.mono hv).2, wTab_read hIl]) fun a vs4 e4 ha => ?_
  refine Spec.emit_step (w := ow (A.getD I 0 * 2 ^ 18))
    (fun vs hv => by rw [sem_shl (ha.mono hv), ow_shl]) fun s vs5 e5 hs => ?_
  refine Spec.ret fun vs hv => ?_
  have hz := hc.2.2.mono (show Ext vs0 vs by ext_tac)
  have h1 := ((LV.zeros hz 7).append (LV.single (hs.mono hv) (by omega))).append (LV.zeros hz 1)
  refine ⟨h1.1, by rw [h1.2.1], by rw [h1.2.2]; ring⟩

/-- A Newton step of `1/D` on 9 limbs, `D` in 8. -/
def gBRecStep (c : ℕ × ℕ × ℕ) (Dd R : List ℕ) : Gen (List ℕ) := do
  let e ⇐ Gen.noted "Newton step for 1/Dd at F = 2^254: R = R*(2*F - Dd*R/F)/F."
    (gMulShr c Dd R 7 30 9)
  let k ⇐ constLimbs (2 * bF) 9
  let d ⇐ gSubSat c k e
  gMulShr c R (d.take 8) 7 30 9

private theorem gBRecStep_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Dd R : List ℕ} {Dv Rv : ℕ}
    (hD : 2 ^ 252 ≤ Dv) (hR : Rv < 2 ^ 257) :
    Spec ρ₀ (gBRecStep c Dd R) (fun vs => Cst vs c ∧ LV vs Dd 8 Dv ∧ LV vs R 9 Rv)
      (fun o vs => LV vs o 9 (bRecStep Dv Rv)) := by
  unfold gBRecStep
  refine Spec.start fun vs0 ⟨hc, hDd, hRl⟩ => ?_
  have hDlt := hDd.lt
  have he : Dv * Rv / 2 ^ (32 * 7 + 30) < 2 ^ (32 * 9) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Dv * Rv < 2 ^ (32 * 8) * 2 ^ 257 := Nat.mul_lt_mul'' hDlt hR
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 7 (by norm_num) 9 he)
    (fun vs hv => ⟨hc.mono hv, hDd.mono hv, hRl.mono hv⟩) fun e vs1 e1 hE => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * bF) (n := 9) (by norm_num [bF]))
    (fun _ _ => trivial) fun k vs2 e2 hk => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hE.mono (by ext_tac)⟩) fun d vs3 e3 hd => ?_
  have hd8 := hd.take 8 (by norm_num) (lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num [bF]))
  have hr : Rv * (2 * bF - Dv * Rv / 2 ^ (32 * 7 + 30)) / 2 ^ (32 * 7 + 30) < 2 ^ (32 * 9) :=
    lt_of_lt_of_le (b_rec_lt (R := Rv) hD) (by norm_num)
  refine Spec.last (gMulShr_spec ρ₀ (c := c) (by norm_num) 7 (by norm_num) 9 hr)
    (fun vs hv => ⟨hc.mono (by ext_tac), hRl.mono (by ext_tac), hd8.mono hv⟩)
    fun o vs hv h => h

/-- `n` Newton steps of `1/D`. -/
def gBRecIter (c : ℕ × ℕ × ℕ) (Dd : List ℕ) : ℕ → List ℕ → Gen (List ℕ)
  | 0, R => pure R
  | n + 1, R => do
      let R' ⇐ gBRecStep c Dd R
      gBRecIter c Dd n R'

theorem gBRecIter_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Dd : List ℕ} {Dv : ℕ} (hD : 2 ^ 252 ≤ Dv) :
    ∀ (n : ℕ) (R : List ℕ) (Rv : ℕ), Rv < 2 ^ 257 →
      Spec ρ₀ (gBRecIter c Dd n R) (fun vs => Cst vs c ∧ LV vs Dd 8 Dv ∧ LV vs R 9 Rv)
        (fun o vs => LV vs o 9 ((bRecStep Dv)^[n] Rv))
  | 0, R, Rv, _ => by
      unfold gBRecIter
      exact Spec.pure fun vs h => h.2.2
  | n + 1, R, Rv, hR => by
      unfold gBRecIter
      refine Spec.start fun vs0 ⟨hc, hDd, hRl⟩ => ?_
      refine Spec.gen_step (gBRecStep_spec ρ₀ (c := c) hD hR)
        (fun vs hv => ⟨hc.mono hv, hDd.mono hv, hRl.mono hv⟩) fun R' vs1 e1 hR' => ?_
      exact Spec.last (gBRecIter_spec ρ₀ hD n R' _ (b_rec_lt hD))
        (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR'.mono hv⟩) fun _ _ _ h => h

end Mathri.Atan2
