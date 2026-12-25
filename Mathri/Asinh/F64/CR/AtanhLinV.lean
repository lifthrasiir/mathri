/-
`V` of the binary64 `atanh_cr`'s accurate path as a straight-line word program (`gAtV`): from the word
of `E` and the 2 limbs of `M`, the word of `K = atCRK w` and the 12 limbs of `V = atCRV DA w`.

`d = 2^s - M` in 3 limbs (`s = 1075 - E ≤ 79`), `⌊log2 d⌋` from its top nonzero limb (`gAtLog3`, by
`Mathri.F64.gLog`), `Dd = d·2^t` in 6 limbs, `atan`'s seed and four Newton steps of `1/Dd`
(`Mathri.Atan.gRecIter`), and `V = 2^(376 - K) + M·R·2^m` with `m = min(t, 138) - 3`.
-/
module

public import Mathri.Asinh.F64.CR.AtanhAcc
import Mathri.Asinh.F64.CR.LinW
public import Mathri.Atan.F64.CR.LinTheta

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.IR.Lin Mathri.Atan

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## `⌊log2 d⌋` -/

/-- `⌊log2 d⌋` from the 3 limbs of `d ≥ 1`. -/
def gAtLog3 (c : ℕ × ℕ × ℕ) (d : List ℕ) : Gen ℕ := do
  let c1 ⇐ Gen.noted "floor(log2 d) for d != 0 in 3 limbs: cur is the top nonzero limb, base its \
      bit\noffset, lg its bit length less 1"
      (Gen.emit (.sel (d.getD 1 0) (d.getD 1 0) (d.getD 0 0)))
  let cur ⇐ Gen.emit (.sel (d.getD 2 0) (d.getD 2 0) c1)
  let b32 ⇐ Gen.emit (.const (ow 32))
  let b64 ⇐ Gen.emit (.const (ow 64))
  let b1 ⇐ Gen.emit (.sel (d.getD 1 0) b32 c.2.2)
  let base ⇐ Gen.emit (.sel (d.getD 2 0) b64 b1)
  let lg ⇐ Mathri.F64.gLog c.2.2 cur
  Gen.emit (.add base lg)

private theorem atCR_log3 {v : ℕ} (h1 : 1 ≤ v) (h2 : v < 2 ^ (32 * 3)) :
    let t2 := v / 2 ^ (32 * 2) % 2 ^ 32
    let t1 := v / 2 ^ (32 * 1) % 2 ^ 32
    let t0 := v / 2 ^ (32 * 0) % 2 ^ 32
    let C := if 0 < t2 then t2 else if 0 < t1 then t1 else t0
    1 ≤ C ∧ C < 2 ^ 32 ∧ (if 0 < t2 then 64 else if 0 < t1 then 32 else 0) + C.log2 = v.log2 := by
  intro t2 t1 t0 C
  have ht2 : t2 = v / 2 ^ 64 :=
    Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at h2 ⊢; omega)
  by_cases h : 0 < t2
  · simp only [C, h, ↓reduceIte]
    rw [ht2] at h ⊢
    have hb : 2 ^ 64 ≤ v := by
      by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h; omega
    refine ⟨h, by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at h2 ⊢; omega, ?_⟩
    have := Mathri.F64.log2_shift hb; omega
  · have hlt : v < 2 ^ 64 := by
      by_contra hc; exact h (by rw [ht2]; exact Nat.div_pos (by omega) (by positivity))
    have ht1 : t1 = v / 2 ^ 32 :=
      Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
    by_cases h' : 0 < t1
    · simp only [C, h, h', ↓reduceIte]
      rw [ht1] at h' ⊢
      have hb : 2 ^ 32 ≤ v := by
        by_contra hc; rw [Nat.div_eq_of_lt (by omega)] at h'; omega
      refine ⟨h', by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega, ?_⟩
      have := Mathri.F64.log2_shift hb; omega
    · simp only [C, h, h', ↓reduceIte]
      have hlt' : v < 2 ^ 32 := by
        by_contra hc; exact h' (by rw [ht1]; exact Nat.div_pos (by omega) (by positivity))
      have ht0 : t0 = v := by
        show v / 2 ^ (32 * 0) % 2 ^ 32 = v
        rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt']
      rw [ht0]
      exact ⟨h1, hlt', by omega⟩

private theorem gAtLog3_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {d : List ℕ} {dv : ℕ} (h1 : 1 ≤ dv) :
    Spec ρ₀ (gAtLog3 c d) (fun vs => Cst vs c ∧ LV vs d 3 dv) (fun o vs => Has vs o (ow dv.log2)) := by
  unfold gAtLog3
  refine Spec.start fun vs0 ⟨hc, hd⟩ => ?_
  obtain ⟨hC1, hC2, hL⟩ := atCR_log3 h1 hd.lt
  set t2 := dv / 2 ^ (32 * 2) % 2 ^ 32 with ht2d
  set t1 := dv / 2 ^ (32 * 1) % 2 ^ 32 with ht1d
  set t0 := dv / 2 ^ (32 * 0) % 2 ^ 32 with ht0d
  set C := if 0 < t2 then t2 else if 0 < t1 then t1 else t0 with hCd
  have h2 := hd.limb (k := 2) (by norm_num)
  have h1' := hd.limb (k := 1) (by norm_num)
  have h0 := hd.limb (k := 0) (by norm_num)
  have l2 : t2 < 2 ^ 64 := by omega
  have l1 : t1 < 2 ^ 64 := by omega
  have l0 : t0 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if 0 < t1 then t1 else t0)) (fun vs hv => by
      rw [sem_sel (h1'.mono hv) (h1'.mono hv) (h0.mono hv), ow_toNat l1]
      split_ifs <;> rfl) fun c1 vs1 e1 hc1 => ?_
  refine Spec.emit_step (w := ow C) (fun vs hv => by
      rw [sem_sel (h2.mono (by ext_tac)) (h2.mono (by ext_tac)) (hc1.mono hv), ow_toNat l2, hCd]
      split_ifs <;> rfl) fun cur vs2 e2 hcur => ?_
  refine Spec.emit_step (w := ow 32) (fun _ _ => rfl) fun b32 vs3 e3 hb32 => ?_
  refine Spec.emit_step (w := ow 64) (fun _ _ => rfl) fun b64 vs4 e4 hb64 => ?_
  refine Spec.emit_step (w := ow (if 0 < t1 then 32 else 0)) (fun vs hv => by
      rw [sem_sel (h1'.mono (by ext_tac)) (hb32.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)),
        ow_toNat l1]
      split_ifs <;> rfl) fun b1 vs5 e5 hb1 => ?_
  refine Spec.emit_step (w := ow (if 0 < t2 then 64 else if 0 < t1 then 32 else 0)) (fun vs hv => by
      rw [sem_sel (h2.mono (by ext_tac)) (hb64.mono (by ext_tac)) (hb1.mono hv), ow_toNat l2]
      split_ifs <;> rfl) fun base vs6 e6 hbase => ?_
  have hcw : (ow C).toNat = C := ow_toNat (by omega)
  refine Spec.gen_step (Mathri.F64.gLog_spec ρ₀ (zr := c.2.2) (cur := cur) (C := ow C)
      (by rw [hcw]; exact hC1) (by rw [hcw]; exact hC2))
    (fun vs hv => ⟨hc.2.2.mono (by ext_tac), hcur.mono (by ext_tac)⟩) fun lg vs7 e7 hlg => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by rw [sem_add (hbase.mono (by ext_tac)) (hlg.mono hv), hcw, ow_add, hL], trivial⟩)
    fun _ _ _ h => h.1

/-! ## `V` -/

/-- `K` and `V` from the word of `E` and the 2 limbs of `M`. -/
def gAtV (DA : ArcAccData) (c : ℕ × ℕ × ℕ) (E : ℕ) (m : List ℕ) : Gen (ℕ × List ℕ) := do
  let c1075 ⇐ Gen.noted "K and V = 2^(376 - K)*u for u = (1 + a)/(1 - a) = 1 + 2a/(1 - a), a = \
      |x|.\ns = 1075 - E, so a = M/2^s and 1 - a = d/2^s with d = 2^s - M"
      (Gen.emit (.const (ow 1075)))
  let s ⇐ Gen.emit (.sub c1075 E)
  let P ⇐ gPow2 c s 3
  let d ⇐ gSubSat c P (m ++ [c.2.2])
  let l ⇐ Gen.noted "\nNormalize: Dd = d*2^t in [2^189, 2^190), t = 189 - floor(log2 d)"
      (gAtLog3 c d)
  let c189 ⇐ Gen.emit (.const (ow 189))
  let t ⇐ Gen.emit (.sub c189 l)
  let Pt ⇐ gPow2 c t 6
  let Dl ⇐ mulLimbs c.1 d Pt
  let R0 ⇐ Gen.noted "\nR ~= 2^380/Dd: a table seed and 4 Newton steps"
      (gSeed c DA.RD (Dl.take 6) 7)
  let R ⇐ gRecIter c (Dl.take 6) 4 R0
  let c138 ⇐ Gen.noted "\nK = max(t - 138, 0) keeps V in range; V = 2^(376 - K) + M*R*2^(min(t, \
      138) - 3)"
      (Gen.emit (.const (ow 138)))
  let lt ⇐ Gen.emit (.ltu t c138)
  let tm ⇐ Gen.emit (.sel lt t c138)
  let c3 ⇐ Gen.emit (.const (ow 3))
  let mw ⇐ Gen.emit (.sub tm c3)
  let big ⇐ Gen.emit (.ltu c138 t)
  let tk ⇐ Gen.emit (.sub t c138)
  let K ⇐ Gen.emit (.sel big tk c.2.2)
  let c376 ⇐ Gen.emit (.const (ow 376))
  let e ⇐ Gen.emit (.sub c376 K)
  let Pm ⇐ gPow2 c mw 5
  let MR ⇐ mulLimbs c.1 m R
  let MRP ⇐ mulLimbs c.1 MR Pm
  let P0 ⇐ gPow2 c e 12
  let V ⇐ gAdd c P0 (MRP.take 12)
  return (K, V.take 12)

theorem gAtV_spec (ρ₀ : Env Γ₀) {DA : ArcAccData} (hDA : ArcLinOK DA = true) {c : ℕ × ℕ × ℕ}
    {E : ℕ} {m : List ℕ} {w : ℕ} (hE0 : 996 ≤ arcE w) (hE1 : arcE w ≤ 1022)
    (hV : atCRV DA w < 2 ^ 381) :
    Spec ρ₀ (gAtV DA c E m) (fun vs => Cst vs c ∧ Has vs E (ow (arcE w)) ∧ LV vs m 2 (arcM w))
      (fun o vs => Has vs o.1 (ow (atCRK w)) ∧ LV vs o.2 12 (atCRV DA w)) := by
  obtain ⟨hd1, hdM, -, -, -, hl78, ht1, ht2, hlt, hD1, hD2⟩ := atCR_d_facts hE0 hE1
  have hM2 : arcM w < 2 ^ 53 := arcM_lt w
  unfold gAtV
  refine Spec.start fun vs0 ⟨hc, hE, hm⟩ => ?_
  refine Spec.emit_step (w := ow 1075) (fun _ _ => rfl) fun c1075 vs1 e1 hc1075 => ?_
  refine Spec.emit_step (w := ow (1075 - arcE w)) (fun vs hv => by
      rw [sem_sub (hc1075.mono hv) (hE.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun s vs2 e2 hs => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 1075 - arcE w) (by omega) 3 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv⟩) fun P vs3 e3 hP => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hP
  have hm3 : LV vs3 (m ++ [c.2.2]) 3 (arcM w) := (hm.mono (by ext_tac)).pad (hc.2.2.mono (by ext_tac)) 1
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP.mono hv, hm3.mono hv⟩) fun d vs4 e4 hd => ?_
  have hdv : 2 ^ (1075 - arcE w) - arcM w = atCRd w := rfl
  rw [hdv] at hd
  refine Spec.gen_step (gAtLog3_spec ρ₀ (c := c) hd1)
    (fun vs hv => ⟨hc.mono (by ext_tac), hd.mono hv⟩) fun l vs5 e5 hl => ?_
  refine Spec.emit_step (w := ow 189) (fun _ _ => rfl) fun c189 vs6 e6 hc189 => ?_
  refine Spec.emit_step (w := ow (atCRt w)) (fun vs hv => by
      rw [sem_sub (hc189.mono hv) (hl.mono (by ext_tac)), ow_sub (by omega) (by norm_num)]; rfl)
    fun t vs7 e7 ht => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := atCRt w) (by omega) 6 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono hv⟩) fun Pt vs8 e8 hPt => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hPt
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hd.mono (by ext_tac), hPt.mono hv⟩) fun Dl vs9 e9 hDl => ?_
  have hDd : LV vs9 (Dl.take 6) 6 (atCRDd w) := hDl.take 6 (by norm_num) (by
    show atCRDd w < 2 ^ (32 * 6); exact lt_trans hD2 (by norm_num))
  refine Spec.gen_step (gSeed_spec ρ₀ (c := c) (A := DA.RD) 7 (by norm_num)
      (fun i hi => ArcLinOK.rd hDA hi))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono hv⟩) fun R0 vs10 e10 hR0 => ?_
  set I := atCRDd w / 2 ^ 180 % 1024
  have hR0b : DA.RD.getD I 0 * 2 ^ 178 < 2 ^ 194 := by
    have := ArcLinOK.rd hDA (i := I) (Nat.mod_lt _ (by norm_num)); omega
  refine Spec.gen_step (gRecIter_spec ρ₀ (c := c) (by omega : 2 ^ 188 ≤ atCRDd w) 4 R0 _ hR0b)
    (fun vs hv => ⟨hc.mono (by ext_tac), hDd.mono (by ext_tac), hR0.mono hv⟩) fun R vs11 e11 hR => ?_
  have hRd : (arcRecStep (atCRDd w))^[4] (DA.RD.getD I 0 * 2 ^ 178) = atCRR DA w := rfl
  rw [hRd] at hR
  refine Spec.emit_step (w := ow 138) (fun _ _ => rfl) fun c138 vs12 e12 hc138 => ?_
  refine Spec.emit_step (w := ow (if atCRt w < 138 then 1 else 0)) (fun vs hv => by
      rw [sem_ltu (ht.mono (by ext_tac)) (hc138.mono hv), ow_toNat (by omega), ow_toNat (by norm_num)]
      split_ifs <;> rfl) fun lt vs13 e13 hlt' => ?_
  refine Spec.emit_step (w := ow (min (atCRt w) 138)) (fun vs hv => by
      rw [sem_sel (hlt'.mono hv) (ht.mono (by ext_tac)) (hc138.mono (by ext_tac))]
      by_cases h : atCRt w < 138
      · rw [Mathri.IR.Lin.ite_t h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_t (by norm_num : (0 : ℕ) < 1),
          min_eq_left h.le]
      · rw [Mathri.IR.Lin.ite_f h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_f (by norm_num : ¬ (0 : ℕ) < 0),
          min_eq_right (by omega)]) fun tm vs14 e14 htm => ?_
  refine Spec.emit_step (w := ow 3) (fun _ _ => rfl) fun c3 vs15 e15 hc3 => ?_
  refine Spec.emit_step (w := ow (min (atCRt w) 138 - 3)) (fun vs hv => by
      rw [sem_sub (htm.mono (by ext_tac)) (hc3.mono hv), ow_sub (by omega) (by omega)])
    fun mw vs16 e16 hmw => ?_
  refine Spec.emit_step (w := ow (if 138 < atCRt w then 1 else 0)) (fun vs hv => by
      rw [sem_ltu (hc138.mono (by ext_tac)) (ht.mono (by ext_tac)), ow_toNat (by norm_num),
        ow_toNat (by omega)]
      split_ifs <;> rfl) fun big vs17 e17 hbig => ?_
  refine Spec.emit_step (w := ow (atCRt w) - ow 138)
    (fun vs hv => by rw [sem_sub (ht.mono (by ext_tac)) (hc138.mono (by ext_tac))])
    fun tk vs18 e18 htk => ?_
  refine Spec.emit_step (w := ow (atCRK w)) (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (htk.mono hv) (hc.2.2.mono (by ext_tac))]
      by_cases h : 138 < atCRt w
      · rw [Mathri.IR.Lin.ite_t h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_t (by norm_num : (0 : ℕ) < 1),
          ow_sub (by omega) (by omega)]; rfl
      · rw [Mathri.IR.Lin.ite_f h, ow_toNat (by norm_num), Mathri.IR.Lin.ite_f (by norm_num : ¬ (0 : ℕ) < 0)]
        show (0 : BitVec 64) = ow (atCRt w - 138)
        rw [show atCRt w - 138 = 0 by omega]; rfl) fun K vs19 e19 hK => ?_
  have hK51 : atCRK w ≤ 51 := by unfold atCRK; omega
  refine Spec.emit_step (w := ow 376) (fun _ _ => rfl) fun c376 vs20 e20 hc376 => ?_
  refine Spec.emit_step (w := ow (376 - atCRK w)) (fun vs hv => by
      rw [sem_sub (hc376.mono hv) (hK.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun e vs21 e21 he => ?_
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := min (atCRt w) 138 - 3) (by omega) 5 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hmw.mono (by ext_tac)⟩) fun Pm vs22 e22 hPm => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hPm
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hm.mono (by ext_tac), hR.mono (by ext_tac)⟩)
    fun MR vs23 e23 hMR => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMR.mono hv, hPm.mono (by ext_tac)⟩)
    fun MRP vs24 e24 hMRP => ?_
  have hVd : atCRV DA w = 2 ^ (376 - atCRK w) + arcM w * atCRR DA w * 2 ^ (min (atCRt w) 138 - 3) :=
    rfl
  have hMRP12 := hMRP.take 12 (by norm_num) (by
    show arcM w * atCRR DA w * 2 ^ (min (atCRt w) 138 - 3) < 2 ^ (32 * 12)
    calc _ ≤ 2 ^ (376 - atCRK w) + arcM w * atCRR DA w * 2 ^ (min (atCRt w) 138 - 3) :=
          Nat.le_add_left _ _
      _ = atCRV DA w := hVd.symm
      _ < 2 ^ 381 := hV
      _ ≤ 2 ^ (32 * 12) := Nat.pow_le_pow_right (by norm_num) (by norm_num))
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (S := 376 - atCRK w) (by omega) 12 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), he.mono (by ext_tac)⟩) fun P0 vs25 e25 hP0 => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hP0
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP0.mono hv, hMRP12.mono (by ext_tac)⟩) fun V vs26 e26 hV' => ?_
  refine Spec.ret fun vs hv => ⟨hK.mono (by ext_tac), (hV'.mono hv).take 12 (by norm_num) ?_ |>.eq ?_⟩
  · rw [← hVd]; exact lt_trans hV (by norm_num)
  · exact hVd.symm

end Mathri.Asinh
