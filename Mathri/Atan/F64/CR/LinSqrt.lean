/-
The square root `S = arcSqrt D A` of the binary64 `asin`/`acos` accurate path as a word program,
the C function `arc_sqrt` (`gSqrt`), from the 6 limbs of `A` with `0 < A ≤ F - 2^137`.

`W = F² - A²` is exact in 12 limbs and at least `2^327`, so its top limb `11` or `10` gives
`log₂ W` (`gLogW`, by `Mathri.F64.gLog`), hence `k`. `wt = ⌊W·4^k/F⌋ ∈ [2^188, 2^190)` comes from
the product of `W` by the 2 limbs of `4^k`; the four Newton steps of `1/√z` run on 6 limbs (their
squares and products in 7), each landing below `2^192` (`Mathri.Atan.rsq_lt`); `⌊S'/2^k⌋` is a
shift by the word `k` (`Mathri.IR.Lin.shrWin`).
-/
module

public import Mathri.Atan.F64.CR.LinThetaFn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `k` -/

/-- `log₂ W` from the 12 limbs of `W ≥ 2^320`. -/
def gLogW (c : ℕ × ℕ × ℕ) (W : List ℕ) : Gen ℕ := do
  let cur ⇐ Gen.noted
      "log2 W from its top nonzero limb (11 or 10)." <|
      Gen.emit (.sel (W.getD 11 0) (W.getD 11 0) (W.getD 10 0))
  let b1 ⇐ Gen.emit (.const (ow 352))
  let b0 ⇐ Gen.emit (.const (ow 320))
  let base ⇐ Gen.emit (.sel (W.getD 11 0) b1 b0)
  let lg ⇐ Mathri.F64.gLog c.2.2 cur
  Gen.emit (.add base lg)

private theorem logW_facts {Wv : ℕ} (h1 : 2 ^ 320 ≤ Wv) (h2 : Wv < 2 ^ (32 * 12)) :
    let t := Wv / 2 ^ (32 * 11) % 2 ^ 32
    let C := if 0 < t then t else Wv / 2 ^ (32 * 10) % 2 ^ 32
    1 ≤ C ∧ C < 2 ^ 32 ∧ (if 0 < t then 352 else 320) + C.log2 = Wv.log2 := by
  intro t C
  have ht : t = Wv / 2 ^ 352 := Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
  by_cases h : 0 < t
  · simp only [C, h, ↓reduceIte]
    rw [ht] at h ⊢
    have hb : 2 ^ 352 ≤ Wv := by
      by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h; omega
    refine ⟨h, by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega, ?_⟩
    have := Mathri.F64.log2_shift hb; omega
  · simp only [C, h, ↓reduceIte]
    have hlt : Wv < 2 ^ 352 := by
      by_contra hc; exact h (by rw [ht]; exact Nat.div_pos (by omega) (by positivity))
    have e : Wv / 2 ^ (32 * 10) % 2 ^ 32 = Wv / 2 ^ 320 :=
      Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    rw [e]
    refine ⟨Nat.div_pos h1 (by positivity), by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega, ?_⟩
    have := Mathri.F64.log2_shift h1; omega

theorem gLogW_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {W : List ℕ} {Wv : ℕ} (h1 : 2 ^ 320 ≤ Wv) :
    Spec ρ₀ (gLogW c W) (fun vs => Cst vs c ∧ LV vs W 12 Wv) (fun o vs => Has vs o (ow Wv.log2)) := by
  unfold gLogW
  refine Spec.start fun vs0 ⟨hc, hW⟩ => ?_
  obtain ⟨hC1, hC2, hL⟩ := logW_facts h1 hW.lt
  set t := Wv / 2 ^ (32 * 11) % 2 ^ 32 with htd
  set C := if 0 < t then t else Wv / 2 ^ (32 * 10) % 2 ^ 32 with hCd
  have h11 := hW.limb (k := 11) (by norm_num)
  have h10 := hW.limb (k := 10) (by norm_num)
  have ht64 : t < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow C) (fun vs hv => by
      rw [sem_sel (h11.mono hv) (h11.mono hv) (h10.mono hv), ow_toNat ht64, hCd]
      split_ifs <;> rfl) fun cur vs1 e1 hcur => ?_
  refine Spec.emit_step (w := ow 352) (fun _ _ => rfl) fun b1 vs2 e2 hb1 => ?_
  refine Spec.emit_step (w := ow 320) (fun _ _ => rfl) fun b0 vs3 e3 hb0 => ?_
  refine Spec.emit_step (w := ow (if 0 < t then 352 else 320)) (fun vs hv => by
      rw [sem_sel (h11.mono (by ext_tac)) (hb1.mono (by ext_tac)) (hb0.mono hv), ow_toNat ht64]
      split_ifs <;> rfl) fun base vs4 e4 hbase => ?_
  have hcw : (ow C).toNat = C := ow_toNat (by omega)
  refine Spec.gen_step (Mathri.F64.gLog_spec ρ₀ (zr := c.2.2) (cur := cur) (C := ow C)
      (by rw [hcw]; exact hC1) (by rw [hcw]; exact hC2))
    (fun vs hv => ⟨hc.2.2.mono (by ext_tac), hcur.mono (by ext_tac)⟩) fun lg vs5 e5 hlg => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hbase.mono (by ext_tac)) (hlg.mono hv), hcw, ow_add, hL], trivial⟩)
    fun _ _ _ h => h.1

/-- `k` and `wt`: `F²/4 ≤ W·4^k < F²`, `k ≤ 29`, for `2^320 ≤ W < F²`. -/
theorem sqk_facts {W : ℕ} (h1 : 2 ^ 320 ≤ W) (h2 : W < 2 ^ 380) :
    arcSqK W ≤ 29 ∧ 2 ^ 378 ≤ W * 4 ^ arcSqK W ∧ W * 4 ^ arcSqK W < 2 ^ 380 := by
  have hW0 : W ≠ 0 := by positivity
  set L := W.log2 with hL
  have hL1 : 320 ≤ L := (Nat.le_log2 hW0).2 h1
  have hL2 : L < 380 := (Nat.log2_lt hW0).2 h2
  have hlo : 2 ^ L ≤ W := (Nat.le_log2 hW0).1 le_rfl
  have hhi : W < 2 ^ (L + 1) := (Nat.log2_lt hW0).1 (by omega)
  have hk : arcSqK W = (379 - L) / 2 := rfl
  set k := arcSqK W
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [Nat.pow_mul]
  refine ⟨by omega, ?_, ?_⟩
  · calc 2 ^ 378 ≤ 2 ^ (L + 2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ L * 4 ^ k := by rw [h4, Nat.pow_add]
      _ ≤ W * 4 ^ k := Nat.mul_le_mul_right _ hlo
  · calc W * 4 ^ k < 2 ^ (L + 1) * 4 ^ k := Nat.mul_lt_mul_of_pos_right hhi (by positivity)
      _ = 2 ^ (L + 1 + 2 * k) := by rw [h4, ← Nat.pow_add]
      _ ≤ 2 ^ 380 := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## The reciprocal square root -/

/-- A Newton step of `1/√z` on 6 limbs. -/
def gRsqStep (c : ℕ × ℕ × ℕ) (wt y : List ℕ) : Gen (List ℕ) := do
  let q ⇐ Gen.noted "Newton step of 1/sqrt(z): y = y*(3F - wt*y^2/F^2)/(2F), with F = 2^190."
    (gMulShr c y y 5 30 7)
  let e ⇐ gMulShr c wt q 5 30 7
  let k ⇐ constLimbs (3 * aF) 7
  let d ⇐ gSubSat c k e
  gMulShr c y (d.take 6) 5 31 6

private theorem gRsqStep_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {wt y : List ℕ} {Wt Y : ℕ} (hwt : 2 ^ 188 ≤ Wt)
    (hwt2 : Wt < 2 ^ 190) :
    Spec ρ₀ (gRsqStep c wt y) (fun vs => Cst vs c ∧ LV vs wt 6 Wt ∧ LV vs y 6 Y)
      (fun o vs => LV vs o 6 (arcRsqStep Wt Y)) := by
  unfold gRsqStep
  refine Spec.start fun vs0 ⟨hc, hw, hy⟩ => ?_
  have hYlt := hy.lt
  have hq : Y * Y / 2 ^ (32 * 5 + 30) < 2 ^ 194 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Y * Y < 2 ^ (32 * 6) * 2 ^ (32 * 6) := Nat.mul_lt_mul'' hYlt hYlt
      _ = _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 7
      (lt_of_lt_of_le hq (by norm_num)))
    (fun vs hv => ⟨hc.mono hv, hy.mono hv, hy.mono hv⟩) fun q vs1 e1 hQ => ?_
  have he : Wt * (Y * Y / 2 ^ (32 * 5 + 30)) / 2 ^ (32 * 5 + 30) < 2 ^ (32 * 7) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc Wt * (Y * Y / 2 ^ (32 * 5 + 30)) < 2 ^ 190 * 2 ^ 194 := Nat.mul_lt_mul'' hwt2 hq
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 7 he)
    (fun vs hv => ⟨hc.mono (by ext_tac), hw.mono (by ext_tac), hQ.mono hv⟩) fun e vs2 e2 hE => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 3 * aF) (n := 7) (by norm_num [aF])) (fun _ _ => trivial)
    fun k vs3 e3 hk => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hk.mono hv, hE.mono (by ext_tac)⟩) fun d vs4 e4 hd => ?_
  have hd6 := hd.take 6 (by norm_num) (lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num [aF]))
  have hr := rsq_lt (y := Y) hwt
  unfold arcRsqStep at hr
  rw [← e190] at hr
  refine Spec.last (gMulShr_spec ρ₀ (c := c) (by norm_num) 5 (by norm_num) 6 (lt_of_lt_of_le hr (by norm_num)))
    (fun vs hv => ⟨hc.mono (by ext_tac), hy.mono (by ext_tac), hd6.mono hv⟩) fun o vs hv h => h.eq ?_
  unfold arcRsqStep; rw [← e190]

/-- `n` Newton steps of `1/√z`. -/
def gRsqIter (c : ℕ × ℕ × ℕ) (wt : List ℕ) : ℕ → List ℕ → Gen (List ℕ)
  | 0, y => pure y
  | n + 1, y => do
      let y' ⇐ gRsqStep c wt y
      gRsqIter c wt n y'

theorem gRsqIter_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {wt : List ℕ} {Wt : ℕ} (hwt : 2 ^ 188 ≤ Wt)
    (hwt2 : Wt < 2 ^ 190) :
    ∀ (n : ℕ) (y : List ℕ) (Y : ℕ),
      Spec ρ₀ (gRsqIter c wt n y) (fun vs => Cst vs c ∧ LV vs wt 6 Wt ∧ LV vs y 6 Y)
        (fun o vs => LV vs o 6 ((arcRsqStep Wt)^[n] Y))
  | 0, y, Y => by
      unfold gRsqIter
      exact Spec.pure fun vs h => h.2.2
  | n + 1, y, Y => by
      unfold gRsqIter
      refine Spec.start fun vs0 ⟨hc, hw, hy⟩ => ?_
      refine Spec.gen_step (gRsqStep_spec ρ₀ (c := c) hwt hwt2)
        (fun vs hv => ⟨hc.mono hv, hw.mono hv, hy.mono hv⟩) fun y' vs1 e1 hy' => ?_
      exact Spec.last (gRsqIter_spec ρ₀ hwt hwt2 n y' _)
        (fun vs hv => ⟨hc.mono (by ext_tac), hw.mono (by ext_tac), hy'.mono hv⟩) fun _ _ _ h => h

end Mathri.Atan
