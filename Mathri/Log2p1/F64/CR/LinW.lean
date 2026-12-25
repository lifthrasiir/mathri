/-
`(a, neg)` of the main accurate path of the correctly rounded binary64 `log2p1` as a straight-line
word program (`gWT`), proved to compute `Mathri.Log2p1.lpAW`.

From log2's reduction of `X` (`K = k + 2048`, `j`, `Z`) and the word of `T`: `P = Z·Rn[j]`,
`Tq = ⌊m·Rn[j]·2^s/2^97⌋` with `m` the significand of `T` (`0` when `E_T + 1155 < K`) and
`s = E_T + 1155 - K` (`2^s` from `gPow2`), `E = P·2^32 ± Tq - 2^128 + 2^124` (exact: `|w|·2^128 ≤
2^120`), `neg` from limb 3 of `E`, and `a = |E - 2^124|`.
-/
module

public import Mathri.IR.LinLong
public import Mathri.Log2p1.F64.CR.Acc

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.IR.Lin Mathri.Log2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(a, neg)` of `lpAW`, from the words of `K`, `j`, `Z` and of `T`; `a` in 4 limbs. -/
def gWT (c : ℕ × ℕ × ℕ) (Rn : List ℕ) (K j Z wT : ℕ) : Gen (List ℕ × ℕ) := do
  let b ⇐ Gen.noted "P = Z * Rn[j], the mantissa times the reciprocal, exactly."
    (Gen.emit (.shl j 1))
  let R ⇐ tabLimbs "" (limbTab Rn 2 256) b 0 2
  let z0 ⇐ Gen.emit (.and Z c.1)
  let z1 ⇐ Gen.emit (.shr Z 32)
  let P ⇐ mulLimbs c.1 [z0, z1] R
  let e0 ⇐ Gen.noted "\nTq = floor(m * Rn[j] * 2^s / 2^97), m the significand of T."
    (Gen.emit (.shr wT 52))
  let c11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let eT ⇐ Gen.emit (.and e0 c11)
  let c1155 ⇐ Gen.noted "s = E_T + 1155 - K; m = 0 if T is negligible (E_T + 1155 < K)."
    (Gen.emit (.const (ow 1155)))
  let e1 ⇐ Gen.emit (.add eT c1155)
  let s ⇐ gSubW c e1 K
  let lt ⇐ Gen.emit (.ltu e1 K)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52 - 1)))
  let m0 ⇐ Gen.emit (.and wT c52)
  let h52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let m1 ⇐ Gen.emit (.add m0 h52)
  let m ⇐ Gen.emit (.sel lt c.2.2 m1)
  let mlo ⇐ Gen.emit (.and m c.1)
  let mhi ⇐ Gen.emit (.shr m 32)
  let Q ⇐ mulLimbs c.1 [mlo, mhi] R
  let S ⇐ gPow2 c s 3
  let Tq ⇐ gMulShr c Q S 3 1 3
  let sT ⇐ Gen.noted "\nE = P*2^32 +- Tq - (2^128 - 2^124) = w*2^128 + 2^124, exact."
    (Gen.emit (.shr wT 63))
  let Tp ⇐ selLimbs sT (List.replicate 3 c.2.2) Tq
  let Tn ⇐ selLimbs sT Tq (List.replicate 3 c.2.2)
  let A1 ⇐ gAdd c (c.2.2 :: P) (Tp ++ [c.2.2, c.2.2])
  let C0 ⇐ constLimbs (2 ^ 128 - 2 ^ 124) 5
  let Am ⇐ gAdd c C0 (Tn ++ [c.2.2, c.2.2])
  let E ⇐ gSubSat c A1 Am
  let c28 ⇐ Gen.noted "w < 0 if E < 2^124 (top limb below 2^28)."
    (Gen.emit (.const (ow (2 ^ 28))))
  let neg ⇐ Gen.emit (.ltu (E.getD 3 0) c28)
  let C4 ⇐ Gen.noted "a = |E - 2^124|."
    (constLimbs (2 ^ 124) 6)
  let dp ⇐ gSubSat c E C4
  let dn ⇐ gSubSat c C4 E
  let aa ⇐ gAdd c dp dn
  return (aa.take 4, neg)

/-- Two words as two limbs. -/
private theorem lv_two {vs : List (BitVec 64)} {i0 i1 V : ℕ} (hV : V < 2 ^ 64)
    (h0 : Has vs i0 (ow (V % 2 ^ 32))) (h1 : Has vs i1 (ow (V / 2 ^ 32))) : LV vs [i0, i1] 2 V := by
  have hl := (LV.single h0 (Nat.mod_lt _ (by norm_num))).append
    (LV.single h1 (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega))
  exact hl.eq (by omega)

private theorem wt_core {X Y : ℕ} (hY : 2 ^ 124 ≤ Y)
    (h : (if X < Y then Y - X else X - Y) ≤ 2 ^ 120) :
    X - (Y - 2 ^ 124) - 2 ^ 124 + (2 ^ 124 - (X - (Y - 2 ^ 124))) =
        (if X < Y then Y - X else X - Y) ∧
      ((X - (Y - 2 ^ 124)) / 2 ^ (32 * 3) % 2 ^ 32 < 2 ^ 28 ↔ X < Y) := by
  have hX : Y ≤ X + 2 ^ 120 := by split_ifs at h <;> omega
  have hE : X - (Y - 2 ^ 124) = X + 2 ^ 124 - Y := by omega
  rw [hE]
  have h1 : (X + 2 ^ 124 - Y) / 2 ^ (32 * 3) < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    split_ifs at h <;> omega
  rw [Nat.mod_eq_of_lt h1, Nat.div_lt_iff_lt_mul (by positivity)]
  refine ⟨?_, ?_⟩
  · split_ifs <;> omega
  · constructor <;> intro h2 <;> omega

/-- The value of `a` and `neg`. -/
private theorem wt_val {PV TV : ℕ} (sT : Bool) (ha : (lpW64 PV TV sT).1 ≤ 2 ^ 120) :
    (2 ^ 32 * PV + (if sT then 0 else TV) - (2 ^ 128 - 2 ^ 124 + (if sT then TV else 0)) - 2 ^ 124 +
        (2 ^ 124 - (2 ^ 32 * PV + (if sT then 0 else TV) -
          (2 ^ 128 - 2 ^ 124 + (if sT then TV else 0))))) = (lpW64 PV TV sT).1 ∧
      ((2 ^ 32 * PV + (if sT then 0 else TV) - (2 ^ 128 - 2 ^ 124 + (if sT then TV else 0))) /
        2 ^ (32 * 3) % 2 ^ 32 < 2 ^ 28 ↔ (lpW64 PV TV sT).2 = true) := by
  have e : 2 ^ 128 - 2 ^ 124 + (if sT then TV else 0) = (2 ^ 128 + (if sT then TV else 0)) - 2 ^ 124 := by
    omega
  have e2 : 2 ^ 32 * PV + (if sT then 0 else TV) = PV * 2 ^ 32 + (if sT then 0 else TV) := by ring
  rw [e, e2]
  have hl : lpW64 PV TV sT = if PV * 2 ^ 32 + (if sT then 0 else TV) < 2 ^ 128 + (if sT then TV else 0)
      then (2 ^ 128 + (if sT then TV else 0) - (PV * 2 ^ 32 + (if sT then 0 else TV)), true)
      else (PV * 2 ^ 32 + (if sT then 0 else TV) - (2 ^ 128 + (if sT then TV else 0)), false) := rfl
  rw [hl] at ha ⊢
  generalize PV * 2 ^ 32 + (if sT then 0 else TV) = X at ha ⊢
  generalize hY : 2 ^ 128 + (if sT then TV else 0) = Y at ha ⊢
  have hY' : 2 ^ 124 ≤ Y := by rw [← hY]; omega
  have ha' : (if X < Y then Y - X else X - Y) ≤ 2 ^ 120 := by split_ifs at ha ⊢ <;> simpa using ha
  obtain ⟨c1, c2⟩ := wt_core hY' ha'
  refine ⟨?_, ?_⟩
  · rw [c1]; split_ifs <;> rfl
  · rw [c2]; split_ifs <;> simp_all

/-- **`(a, neg)` as a word program.** -/
theorem gWT_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Rn : List ℕ} {K j Z wT Kv J Zv WT : ℕ}
    (hJ : J < 128) (hZv : Zv < 2 ^ 54) (hRn : Rn.getD J 0 < 2 ^ 45) (hK : Kv < 2 ^ 13)
    (hWT : WT < 2 ^ 64) (hE : WT / 2 ^ 52 % 2048 + 1155 < Kv + 79)
    (ha : (lpW64 (Zv * Rn.getD J 0) (lpTq (Rn.getD J 0) Kv WT) (decide (WT / 2 ^ 63 = 1))).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gWT c Rn K j Z wT)
      (fun vs => Cst vs c ∧ Has vs K (ow Kv) ∧ Has vs j (ow J) ∧ Has vs Z (ow Zv) ∧ Has vs wT (ow WT))
      (fun o vs => LV vs o.1 4 (lpW64 (Zv * Rn.getD J 0) (lpTq (Rn.getD J 0) Kv WT)
          (decide (WT / 2 ^ 63 = 1))).1 ∧
        Has vs o.2 (ow (if (lpW64 (Zv * Rn.getD J 0) (lpTq (Rn.getD J 0) Kv WT)
          (decide (WT / 2 ^ 63 = 1))).2 then 1 else 0))) := by
  unfold gWT
  refine Spec.start fun vs0 ⟨hc, hKw, hj, hZ, hw⟩ => ?_
  refine Spec.emit_step (w := ow (J * 2 ^ 1))
    (fun vs hv => by rw [sem_shl (hj.mono (by ext_tac)), ow_shl]) fun b vs1 e1 hb => ?_
  have vb : (ow (J * 2 ^ 1)).toNat = 2 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab Rn 2 256) (base := b) (b := ow (J * 2 ^ 1))
    (limbTab_lt Rn 2 256) 0 2 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun R vs2 e2 ⟨hR1, hR2, hR3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (le_refl _), Nat.mod_eq_of_lt (by omega)] at hR3
  set RJ := Rn.getD J 0 with hRJ
  have hR : LV vs2 R 2 RJ := ⟨hR1, hR2, hR3⟩
  refine Spec.emit_step (w := ow (Zv % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hZ.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun z0 vs3 e3 hz0 => ?_
  refine Spec.emit_step (w := ow (Zv / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hZ.mono (by ext_tac)), ow_shr (by omega)]) fun z1 vs4 e4 hz1 => ?_
  have hzz : LV vs4 [z0, z1] 2 Zv := lv_two (by omega) (hz0.mono (by ext_tac)) hz1
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hzz.mono hv, hR.mono (by ext_tac)⟩)
    fun P vs5 e5 hP => ?_
  -- `Tq`
  refine Spec.emit_step (w := ow (WT / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hWT]) fun e0 vs6 e6 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c11 vs7 e7 hc11 => ?_
  refine Spec.emit_step (w := ow (WT / 2 ^ 52 % 2 ^ 11))
    (fun vs hv => by
      rw [sem_and (he0.mono (by ext_tac)) (hc11.mono hv), ow_and (by omega) (by norm_num)])
    fun eT vs8 e8 heT => ?_
  set ET := WT / 2 ^ 52 % 2 ^ 11 with hETd
  have hET : ET = WT / 2 ^ 52 % 2048 := rfl
  refine Spec.emit_step (w := ow 1155) (fun _ _ => rfl) fun c1155 vs9 e9 hc1155 => ?_
  refine Spec.emit_step (w := ow (ET + 1155))
    (fun vs hv => by rw [sem_add (heT.mono (by ext_tac)) (hc1155.mono hv), ow_add])
    fun e1 vs10 e10 he1 => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := ET + 1155) (B := Kv) (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), he1.mono hv, hKw.mono (by ext_tac)⟩)
    fun s vs11 e11 hs => ?_
  refine Spec.emit_step (w := ow (if ET + 1155 < Kv then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (he1.mono (by ext_tac)) (hKw.mono (by ext_tac)), ow_ltu (by omega) (by omega)])
    fun lt vs12 e12 hlt => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun c52 vs13 e13 hc52 => ?_
  refine Spec.emit_step (w := ow (WT % 2 ^ 52))
    (fun vs hv => by
      rw [sem_and (hw.mono (by ext_tac)) (hc52.mono hv), ow_and hWT (by norm_num)])
    fun m0 vs14 e14 hm0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun h52 vs15 e15 hh52 => ?_
  refine Spec.emit_step (w := ow (WT % 2 ^ 52 + 2 ^ 52))
    (fun vs hv => by rw [sem_add (hm0.mono (by ext_tac)) (hh52.mono hv), ow_add])
    fun m1 vs16 e16 hm1 => ?_
  set MT := if ET + 1155 < Kv then 0 else WT % 2 ^ 52 + 2 ^ 52 with hMT
  have hMT53 : MT < 2 ^ 53 := by rw [hMT]; split_ifs <;> omega
  refine Spec.emit_step (w := ow MT)
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (hm1.mono hv),
        ow_sel (by split_ifs <;> norm_num), hMT]
      split_ifs <;> simp_all)
    fun m vs17 e17 hm => ?_
  refine Spec.emit_step (w := ow (MT % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hm.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 (by omega)])
    fun mlo vs18 e18 hmlo => ?_
  refine Spec.emit_step (w := ow (MT / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hm.mono (by ext_tac)), ow_shr (by omega)]) fun mhi vs19 e19 hmhi => ?_
  have hmm : LV vs19 [mlo, mhi] 2 MT := lv_two (by omega) (hmlo.mono (by ext_tac)) hmhi
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hmm.mono hv, hR.mono (by ext_tac)⟩)
    fun Q vs20 e20 hQ => ?_
  set SV := ET + 1155 - Kv with hSV
  have hS79 : SV < 79 := by omega
  refine Spec.gen_step (gPow2_spec ρ₀ (c := c) (s := s) (S := SV) (by omega) 3 (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono (by ext_tac)⟩)
    fun S vs21 e21 hS => ?_
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at hS
  have hQb : MT * RJ * 2 ^ SV / 2 ^ (32 * 3 + 1) < 2 ^ (32 * 3) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc MT * RJ * 2 ^ SV < 2 ^ 53 * 2 ^ 45 * 2 ^ 79 := by
          refine Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le hMT53 hRn.le (by norm_num))
            (Nat.pow_le_pow_right (by norm_num) hS79.le) (by positivity)
      _ ≤ _ := by norm_num
  refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := Q) (b := S) (by norm_num) 3 (by norm_num) 3 hQb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hQ.mono (by ext_tac), hS.mono hv⟩)
    fun Tq vs22 e22 hTq => ?_
  have hTqV : MT * RJ * 2 ^ SV / 2 ^ (32 * 3 + 1) = lpTq RJ Kv WT := by
    unfold lpTq
    rw [← hET, hMT, hSV]
    split_ifs with h
    · simp
    · rw [show 32 * 3 + 1 = 97 by norm_num]; congr 3; omega
  rw [hTqV] at hTq hQb
  set TV := lpTq RJ Kv WT with hTV
  -- the sign of `T`
  refine Spec.emit_step (w := ow (WT / 2 ^ 63))
    (fun vs hv => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hWT]) fun sT vs23 e23 hsT => ?_
  set sb := decide (WT / 2 ^ 63 = 1) with hsb
  have hsel : ∀ {α : Type} (x y : α), (if 0 < (ow (WT / 2 ^ 63)).toNat then x else y) =
      if sb then x else y := by
    intro α x y
    have h0 : 0 < WT / 2 ^ 63 ↔ WT / 2 ^ 63 = 1 := by omega
    rw [ow_toNat (by omega), hsb]
    by_cases h : WT / 2 ^ 63 = 1
    · rw [ite_eq_left (h0.2 h), decide_eq_true h, ite_eq_left rfl]
    · rw [ite_eq_right (fun h' => h (h0.1 h')), decide_eq_false h, ite_eq_right Bool.false_ne_true]
  have hz3 : LV vs23 (List.replicate 3 c.2.2) 3 0 := LV.zeros (hc.2.2.mono (by ext_tac)) 3
  refine Spec.gen_step (gSel_spec ρ₀ (s := sT) (w := ow (WT / 2 ^ 63)))
    (fun vs hv => ⟨hsT.mono hv, hz3.mono hv, hTq.mono (by ext_tac)⟩)
    fun Tp vs24 e24 hTp => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := sT) (w := ow (WT / 2 ^ 63)))
    (fun vs hv => ⟨hsT.mono (by ext_tac), hTq.mono (by ext_tac), hz3.mono (by ext_tac)⟩)
    fun Tn vs25 e25 hTn => ?_
  rw [hsel] at hTp hTn
  have hzr : ∀ vs, Ext vs0 vs → Has vs c.2.2 0 := fun vs hv => hc.2.2.mono hv
  have hzP : LV vs25 (c.2.2 :: P) 5 (2 ^ 32 * (Zv * RJ)) :=
    ((LV.single (x := 0) (hzr _ (by ext_tac)) (by norm_num)).append (hP.mono (by ext_tac))).eq
      (Nat.zero_add _)
  have hTp5 : LV vs25 (Tp ++ [c.2.2, c.2.2]) 5 (if sb then 0 else TV) :=
    (hTp.mono e25).pad (hzr _ (by ext_tac)) 2
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hzP.mono hv, hTp5.mono hv⟩)
    fun A1 vs26 e26 hA1 => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 128 - 2 ^ 124) (n := 5) (by norm_num))
    (fun _ _ => trivial) fun C0 vs27 e27 hC0 => ?_
  have hTn5 : LV vs27 (Tn ++ [c.2.2, c.2.2]) 5 (if sb then TV else 0) :=
    (hTn.mono (by ext_tac)).pad (hzr _ (by ext_tac)) 2
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hC0.mono hv, hTn5.mono hv⟩)
    fun Am vs28 e28 hAm => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hA1.mono (by ext_tac), hAm.mono hv⟩)
    fun E vs29 e29 hE' => ?_
  set EV := 2 ^ 32 * (Zv * RJ) + (if sb then 0 else TV) - (2 ^ 128 - 2 ^ 124 + (if sb then TV else 0))
    with hEV
  refine Spec.emit_step (w := ow (2 ^ 28)) (fun _ _ => rfl) fun c28 vs30 e30 hc28 => ?_
  have hE3 := (hE'.mono (by ext_tac : Ext vs29 vs30)).limb (k := 3) (by norm_num)
  have hEb : EV / 2 ^ (32 * 3) % 2 ^ 32 < 2 ^ 64 := by omega
  refine Spec.emit_step (w := ow (if EV / 2 ^ (32 * 3) % 2 ^ 32 < 2 ^ 28 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hE3.mono hv) (hc28.mono hv), ow_ltu hEb (by norm_num)])
    fun neg vs31 e31 hneg => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 124) (n := 6) (by norm_num))
    (fun _ _ => trivial) fun C4 vs32 e32 hC4 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE'.mono (by ext_tac), hC4.mono hv⟩)
    fun dp vs33 e33 hdp => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hC4.mono (by ext_tac), hE'.mono (by ext_tac)⟩)
    fun dn vs34 e34 hdn => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hdp.mono (by ext_tac), hdn.mono hv⟩)
    fun aa vs35 e35 haa => ?_
  refine Spec.ret fun vs hv => ?_
  obtain ⟨v1, v2⟩ := wt_val (PV := Zv * RJ) (TV := TV) sb ha
  rw [← hEV] at v1 v2
  have hn' : (if EV / 2 ^ (32 * 3) % 2 ^ 32 < 2 ^ 28 then 1 else 0) =
      (if (lpW64 (Zv * RJ) TV sb).2 then 1 else 0) := by
    by_cases h : (lpW64 (Zv * RJ) TV sb).2 = true
    · rw [ite_eq_left (v2.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (v2.1 h')), ite_eq_right h]
  refine ⟨((haa.mono hv).take 4 (by norm_num) ?_).eq v1, ?_⟩
  · rw [v1]; exact lt_of_le_of_lt ha (by norm_num)
  · rw [← hn']; exact hneg.mono (by ext_tac)

end Mathri.Log2p1
