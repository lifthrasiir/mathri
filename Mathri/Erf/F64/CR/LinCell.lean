/-
The cell path of `erf_cr`'s accurate path (`Mathri.Erf.eaCell`) as a straight-line word program
(`gCell`), from the word of `x`, `1/16 ≤ |x| < 95/16`.

The coefficients of all cells sit in one table of 32-bit limbs, 19 coefficients of 4 limbs per
cell (`eaFlat`, `eaTab`). Horner's scheme (`gHorC`) runs on 4 limbs, modulo `2^128`. Then `Y` is
doubled until `Y ≥ 2^125` (at most three times), so that the decision (`gDec`) is at `2^72`
whatever `q`.
-/
module

public import Mathri.Erf.F64.CR.LinDec
import Mathri.Erf.F64.CR.AccCell

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The table -/

/-- The coefficients of the cells `0 … 94`, 19 per cell (padded with zeros). -/
def eaFlat (D : EA64Data) : List ℕ :=
  (List.range 95).flatMap fun i => ((eaCo D i) ++ List.replicate 19 0).take 19

/-- The table of the limbs of `eaFlat`. -/
def eaTab (D : EA64Data) : List (BitVec 64) := limbTab (eaFlat D) 4 8192

private theorem flat_len {f : ℕ → List ℕ} {L : ℕ} (hf : ∀ i, (f i).length = L) :
    ∀ n, ((List.range n).flatMap f).length = L * n
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append, flat_len hf n]
      simp [hf, Nat.mul_succ]

private theorem flat_getD {f : ℕ → List ℕ} {L : ℕ} (hf : ∀ i, (f i).length = L) :
    ∀ n i k, i < n → k < L → ((List.range n).flatMap f).getD (L * i + k) 0 = (f i).getD k 0
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, k, hi, hk => by
      rw [List.range_succ, List.flatMap_append]
      by_cases h : i < n
      · rw [List.getD_append _ _ _ _ (by rw [flat_len hf]; nlinarith), flat_getD hf n i k h hk]
      · have e : i = n := by omega
        subst e
        rw [List.getD_append_right _ _ _ _ (by rw [flat_len hf]; omega), flat_len hf,
          Nat.add_sub_cancel_left]
        simp

theorem eaCo_lt (D : EA64Data) (i k : ℕ) : (eaCo D i).getD k 0 < 2 ^ 128 := by
  unfold eaCo
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (D.A.getD i [])[k]? with
  | none => simp
  | some a =>
      simp only [Option.map_some, Option.getD_some]
      have h1 := Int.emod_nonneg a (by norm_num : (2 : ℤ) ^ 128 ≠ 0)
      have h2 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2 ^ 128)
      omega

theorem eaFlat_getD (D : EA64Data) {i k : ℕ} (hi : i < 95) (hk : k < 19)
    (hl : (D.A.getD i []).length = 19) : (eaFlat D).getD (19 * i + k) 0 = (eaCo D i).getD k 0 := by
  unfold eaFlat
  rw [flat_getD (L := 19) (fun j => by simp) 95 i k hi hk]
  have hl' : (eaCo D i).length = 19 := by unfold eaCo; rw [List.length_map]; exact hl
  rw [List.take_left' hl']

/-- The limbs of the coefficient `k` of the cell `i`. -/
theorem eaTab_val (D : EA64Data) {i k : ℕ} (hi : i < 95) (hk : k < 19)
    (hl : (D.A.getD i []).length = 19) : wsVal (eaTab D) (76 * i + 4 * k) 4 = (eaCo D i).getD k 0 := by
  unfold eaTab
  rw [show 76 * i + 4 * k = 4 * (19 * i + k) by ring,
    limbTab_val (eaFlat D) (n := 1805) (by omega) (by norm_num), eaFlat_getD D hi hk hl,
    Nat.mod_eq_of_lt (eaCo_lt D i k)]

/-! ## Horner's scheme -/

/-- The coefficients read from `B + o`, `B + o + 4`, … -/
def tl (ws : List (BitVec 64)) (B : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | o, m + 1 => wsVal ws (B + o) 4 :: tl ws B (o + 4) m

theorem tl_eq (ws : List (BitVec 64)) (B : ℕ) :
    ∀ (m o : ℕ) (L : List ℕ), L.length = m → (∀ j < m, wsVal ws (B + o + 4 * j) 4 = L.getD j 0) →
      tl ws B o m = L
  | 0, _, L, hl, _ => by rw [List.length_eq_zero_iff.1 hl]; rfl
  | m + 1, o, L, hl, h => by
      obtain ⟨a, L', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      have h0 := h 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, List.getD_cons_zero] at h0
      rw [tl, h0, tl_eq ws B m (o + 4) L' (by simpa using hl) fun j hj => ?_]
      have := h (j + 1) (by omega)
      rw [List.getD_cons_succ] at this
      rw [← this]; congr 1; ring

theorem eaHor_cons {Zt a : ℕ} {L : List ℕ} (hL : L ≠ []) :
    eaHor Zt (a :: L) = (a + Zt * eaHor Zt L / 2 ^ 68 +
      (if 2 ^ 127 ≤ eaHor Zt L then (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0)) % 2 ^ 128 := by
  cases L with
  | nil => exact absurd rfl hL
  | cons b L => rfl

/-- Horner's scheme from the coefficient at `base + o`, on `m + 1` coefficients. -/
def gHorC (c : ℕ × ℕ × ℕ) (ws : List (BitVec 64)) (base : ℕ) (z NZ Z4 : List ℕ) :
    ℕ → ℕ → Gen (List ℕ)
  | o, 0 => tabLimbs "" ws base o 4
  | o, m + 1 => do
      let H ⇐ gHorC c ws base z NZ Z4 (o + 4) m
      let P ⇐ gMulShr c z H 2 4 4
      let t ⇐ Gen.emit (.shr (H.getD 3 0) 31)
      let Ns ⇐ selLimbs t NZ Z4
      let a ⇐ tabLimbs "" ws base o 4
      let S1 ⇐ gAdd c a P
      let S2 ⇐ gAdd c (S1.take 4) Ns
      return S2.take 4

/-- `n` limbs of a value modulo `2^(32n)`. -/
theorem lv_takeMod {vs : List (BitVec 64)} {l : List ℕ} {n v : ℕ} (h : LV vs l n v) (m : ℕ)
    (hm : m ≤ n) : LV vs (l.take m) m (v % 2 ^ (32 * m)) :=
  ⟨Limbs.take h.1 m, by simp [h.2.1, hm], by rw [lval_take h.1, h.2.2]⟩

theorem gHorC_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {ws : List (BitVec 64)}
    (hws : ∀ w ∈ ws, w.toNat < 2 ^ 32) (hlen : ws.length ≤ 2 ^ 32) {base : ℕ} {B : BitVec 64}
    {z NZ Z4 : List ℕ} {Zt : ℕ} :
    ∀ (m o : ℕ), B.toNat + o + 4 * (m + 1) ≤ ws.length →
      Spec ρ₀ (gHorC c ws base z NZ Z4 o m)
        (fun vs => Cst vs c ∧ Has vs base B ∧ LV vs z 2 Zt ∧
          LV vs NZ 4 ((2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128) ∧ LV vs Z4 4 0)
        (fun H vs => LV vs H 4 (eaHor Zt (tl ws B.toNat o (m + 1))))
  | 0, o, hb => by
      unfold gHorC
      refine Spec.conseq (tabLimbs_spec ρ₀ hws o 4 (by omega) hlen) (fun _ h => h.2.1)
        fun H vs ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [h3]; rfl⟩
  | m + 1, o, hb => by
      unfold gHorC
      refine Spec.start fun vs0 ⟨hc, hB, hz, hNZ, hZ4⟩ => ?_
      refine Spec.gen_step (gHorC_spec ρ₀ hws hlen m (o + 4) (by omega))
        (fun vs hv => ⟨hc.mono hv, hB.mono hv, hz.mono hv, hNZ.mono hv, hZ4.mono hv⟩)
        fun H vs1 e1 hH => ?_
      set h := eaHor Zt (tl ws B.toNat (o + 4) (m + 1)) with hhd
      have hh := hH.lt
      have hZt := hz.lt
      refine Spec.gen_step (gMulShr_spec ρ₀ (c := c) (a := z) (b := H) (va := Zt) (vb := h)
          (by norm_num) 2 (by norm_num) 4 ?_)
        (fun vs hv => ⟨hc.mono (by ext_tac), hz.mono (by ext_tac), hH.mono hv⟩)
        fun P vs2 e2 hP => ?_
      · rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc Zt * h < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_le hZt hh.le (by positivity)
          _ ≤ _ := by norm_num
      have h3 := hH.limb (k := 3) (by norm_num)
      refine Spec.emit_step (w := ow (h / 2 ^ (32 * 3) % 2 ^ 32 / 2 ^ 31))
        (fun vs hv => by rw [sem_shr (h3.mono (by ext_tac)), ow_shr (by omega)])
        fun t vs3 e3 ht => ?_
      refine Spec.gen_step (gSel_spec ρ₀ (s := t) (n := 4))
        (fun vs hv => ⟨ht.mono hv, hNZ.mono (by ext_tac), hZ4.mono (by ext_tac)⟩)
        fun Ns vs4 e4 hNs => ?_
      refine Spec.gen_step (tabLimbs_spec ρ₀ hws o 4 (by omega) hlen) (fun vs hv => hB.mono (by ext_tac))
        fun a vs5 e5 ⟨ha1, ha2, ha3⟩ => ?_
      have ha : LV vs5 a 4 (wsVal ws (B.toNat + o) 4) := ⟨ha1, ha2, ha3⟩
      refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 4))
        (fun vs hv => ⟨hc.mono (by ext_tac), ha.mono hv, hP.mono (by ext_tac)⟩)
        fun S1 vs6 e6 hS1 => ?_
      refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 4))
        (fun vs hv => ⟨hc.mono (by ext_tac), (lv_takeMod hS1 4 (by omega)).mono hv, hNs.mono (by ext_tac)⟩)
        fun S2 vs7 e7 hS2 => ?_
      refine Spec.ret fun vs hv => ((lv_takeMod hS2 4 (by omega)).mono hv).eq ?_
      have hne : tl ws B.toNat (o + 4) (m + 1) ≠ [] := by simp [tl]
      rw [show tl ws B.toNat o (m + 1 + 1) = wsVal ws (B.toNat + o) 4 :: tl ws B.toNat (o + 4) (m + 1)
        from rfl, eaHor_cons hne, ← hhd]
      have hsel : (if 0 < (ow (h / 2 ^ (32 * 3) % 2 ^ 32 / 2 ^ 31)).toNat then
          (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0) =
          (if 2 ^ 127 ≤ h then (2 ^ 128 - Zt * 2 ^ 60) % 2 ^ 128 else 0) := by
        rw [ow_toNat (by omega)]
        by_cases hb : 2 ^ 127 ≤ h
        · rw [ite_eq_left hb, ite_eq_left (by omega)]
        · rw [ite_eq_right hb, ite_eq_right (by omega)]
      rw [hsel, show 32 * 2 + 4 = 68 by norm_num, show 32 * 4 = 128 by norm_num, Nat.mod_add_mod]

/-! ## The decision -/

/-- One doubling of `(Y, e, d)` when `Y < 2^125`. -/
def casc (r : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if r.1 < 2 ^ 125 then (2 * r.1, 2 * r.2.1, r.2.2 + 1) else r

theorem casc3 {y : ℕ} (hy : y < 2 ^ 128) :
    casc (casc (casc (y, 3, 0))) = (y * 2 ^ (3 - eaQ y), 3 * 2 ^ (3 - eaQ y), 3 - eaQ y) := by
  unfold casc eaQ
  by_cases h3 : 2 ^ 125 ≤ y
  · have h2 : 2 ^ 124 ≤ y := by omega
    have h1 : 2 ^ 123 ≤ y := by omega
    simp only [h1, h2, h3, ↓reduceIte, show ¬ y < 2 ^ 125 by omega]; norm_num
  by_cases h2 : 2 ^ 124 ≤ y
  · have h1 : 2 ^ 123 ≤ y := by omega
    simp only [h1, h2, h3, ↓reduceIte, show y < 2 ^ 125 by omega, show ¬ 2 * y < 2 ^ 125 by omega]
    norm_num; ring
  by_cases h1 : 2 ^ 123 ≤ y
  · simp only [h1, h2, h3, ↓reduceIte, show y < 2 ^ 125 by omega, show 2 * y < 2 ^ 125 by omega,
      show ¬ 2 * (2 * y) < 2 ^ 125 by omega]
    norm_num; ring
  · simp only [h1, h2, h3, ↓reduceIte, show y < 2 ^ 125 by omega, show 2 * y < 2 ^ 125 by omega,
      show 2 * (2 * y) < 2 ^ 125 by omega]
    norm_num; ring

/-- One step of the doubling. -/
def gCasc (c : ℕ × ℕ × ℕ) (Y : List ℕ) (e d : ℕ) : Gen (List ℕ × ℕ × ℕ) := do
  let c29 ⇐ Gen.emit (.const (ow (2 ^ 29)))
  let lt ⇐ Gen.emit (.ltu (Y.getD 3 0) c29)
  let D ⇐ gAdd c Y Y
  let Y' ⇐ selLimbs lt (D.take 4) Y
  let e2 ⇐ Gen.emit (.add e e)
  let e' ⇐ Gen.emit (.sel lt e2 e)
  let d1 ⇐ Gen.emit (.add d c.2.1)
  let d' ⇐ Gen.emit (.sel lt d1 d)
  return (Y', e', d')

theorem gCasc_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {Y : List ℕ} {e d y ev dv : ℕ} :
    Spec ρ₀ (gCasc c Y e d) (fun vs => Cst vs c ∧ LV vs Y 4 y ∧ Has vs e (ow ev) ∧ Has vs d (ow dv))
      (fun o vs => LV vs o.1 4 (casc (y, ev, dv)).1 ∧ Has vs o.2.1 (ow (casc (y, ev, dv)).2.1) ∧
        Has vs o.2.2 (ow (casc (y, ev, dv)).2.2)) := by
  unfold gCasc
  refine Spec.start fun vs0 ⟨hc, hY, hE, hD⟩ => ?_
  have hy := hY.lt
  have h3 := hY.limb (k := 3) (by norm_num)
  refine Spec.emit_step (w := ow (2 ^ 29)) (fun _ _ => rfl) fun c29 vs1 e1 hc29 => ?_
  refine Spec.emit_step (w := ow (if y < 2 ^ 125 then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (h3.mono (by ext_tac)) (hc29.mono hv), ow_ltu (by omega) (by norm_num)]
      congr 2; apply propext; omega)
    fun lt vs2 e2 hlt => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 4))
    (fun vs hv => ⟨hc.mono (by ext_tac), hY.mono (by ext_tac), hY.mono (by ext_tac)⟩)
    fun D vs3 e3 hD3 => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := lt) (n := 4))
    (fun vs hv => ⟨hlt.mono (by ext_tac), (lv_takeMod hD3 4 (by omega)).mono hv, hY.mono (by ext_tac)⟩)
    fun Y' vs4 e4 hY' => ?_
  refine Spec.emit_step (w := ow (2 * ev))
    (fun vs hv => by rw [sem_add (hE.mono (by ext_tac)) (hE.mono (by ext_tac)), ow_add, two_mul])
    fun e2 vs5 e5 he2 => ?_
  refine Spec.emit_step (w := ow (if y < 2 ^ 125 then 2 * ev else ev))
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (he2.mono hv) (hE.mono (by ext_tac)), ow_sel (by split_ifs <;> norm_num),
        ite_pos01]
      split_ifs <;> rfl)
    fun e' vs6 e6 he' => ?_
  refine Spec.emit_step (w := ow (dv + 1))
    (fun vs hv => by
      rw [sem_add (hD.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), show (1 : BitVec 64) = ow 1 from rfl,
        ow_add])
    fun d1 vs7 e7 hd1 => ?_
  refine Spec.emit_step (w := ow (if y < 2 ^ 125 then dv + 1 else dv))
    (fun vs hv => by
      rw [sem_sel (hlt.mono (by ext_tac)) (hd1.mono hv) (hD.mono (by ext_tac)), ow_sel (by split_ifs <;> norm_num),
        ite_pos01]
      split_ifs <;> rfl)
    fun d' vs8 e8 hd' => ?_
  refine Spec.ret fun vs hv => ⟨(hY'.mono (by ext_tac)).eq ?_, ?_, ?_⟩
  · rw [ow_sel (by split_ifs <;> norm_num), ite_pos01]
    unfold casc
    by_cases h : y < 2 ^ 125
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]
  · have := he'.mono (show Ext vs6 vs by ext_tac)
    unfold casc; by_cases h : y < 2 ^ 125 <;> simp only [h, ↓reduceIte] at this ⊢ <;> exact this
  · have := hd'.mono hv
    unfold casc; by_cases h : y < 2 ^ 125 <;> simp only [h, ↓reduceIte] at this ⊢ <;> exact this

/-- Two words as two limbs. -/
theorem lv_two {vs : List (BitVec 64)} {i0 i1 V : ℕ} (hV : V < 2 ^ 64)
    (h0 : Has vs i0 (ow (V % 2 ^ 32))) (h1 : Has vs i1 (ow (V / 2 ^ 32))) : LV vs [i0, i1] 2 V := by
  have hl := (LV.single h0 (Nat.mod_lt _ (by norm_num))).append
    (LV.single h1 (by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; omega))
  exact hl.eq (by omega)

/-- A word as four limbs. -/
theorem lv_word4 {vs : List (BitVec 64)} {i z V : ℕ} (hV : V < 2 ^ 32) (h : Has vs i (ow V))
    (hz : Has vs z 0) : LV vs [i, z, z, z] 4 V :=
  ((LV.single h hV).append (LV.zeros hz 3)).eq (by simp)

/-! ## The cell path -/

/-- **The cell path** from the word `wb` of `x`. -/
def gCell (ws : List (BitVec 64)) (wb : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted
      "Cell path, 1/16 <= |x| < 95/16, in integers: find the cell of |erf x| on the 54-bit grid"
      (gCst)
  let e0 ⇐ Gen.noted
      "E: the exponent field; M: the mantissa with its implicit bit"
      (Gen.emit (.shr wb 52))
  let c11 ⇐ Gen.emit (.const (ow (2 ^ 11 - 1)))
  let E ⇐ Gen.emit (.and e0 c11)
  let c52 ⇐ Gen.emit (.const (ow (2 ^ 52 - 1)))
  let m ⇐ Gen.emit (.and wb c52)
  let h52 ⇐ Gen.emit (.const (ow (2 ^ 52)))
  let M ⇐ Gen.emit (.add m h52)
  let k1071 ⇐ Gen.noted
      "\ni = floor(16*|x|), zt = frac(16*|x|)*2^64; base: the 19 coefficients (4 limbs each) of \
          i"
      (Gen.emit (.const (ow 1071)))
  let s1 ⇐ Gen.emit (.sub k1071 E)
  let i ⇐ Gen.emit (.shrv M s1)
  let k1007 ⇐ Gen.emit (.const (ow 1007))
  let s2 ⇐ Gen.emit (.sub E k1007)
  let zt ⇐ Gen.emit (.shlv M s2)
  let z0 ⇐ Gen.emit (.and zt c.1)
  let z1 ⇐ Gen.emit (.shr zt 32)
  let k76 ⇐ Gen.emit (.const (ow 76))
  let base ⇐ Gen.emit (.mul i k76)
  -- `(2^128 - Zt·2^60) mod 2^128`
  let C60 ⇐ Gen.noted
      "NZ = -zt*2^60 mod 2^128, the correction of Horner's scheme for a negative partial sum"
      (constLimbs (2 ^ 60) 2)
  let N ⇐ mulLimbs c.1 [z0, z1] C60
  let Z4 := List.replicate 4 c.2.2
  let NZ ⇐ subLimbs c.1 c.2.1 Z4 N
  let Y ⇐ Gen.noted
      "\nY = erf(|x|)*2^126, about: Horner's scheme on 4 limbs modulo 2^128"
      (gHorC c ws base [z0, z1] (NZ.take 4) Z4 0 18)
  -- `Y·2^(3 - q)`, `3·2^(3 - q)`, `3 - q`
  let e3 ⇐ Gen.noted
      "\nDouble Y and the error bound 3 until Y >= 2^125, at most three times (d counts them)"
      (Gen.emit (.const (ow 3)))
  let r1 ⇐ gCasc c Y e3 c.2.2
  let r2 ⇐ gCasc c r1.1 r1.2.1 r1.2.2
  let r3 ⇐ gCasc c r2.1 r2.2.1 r2.2.2
  let K0 ⇐ Gen.noted
      "\nIs Y farther than the error bound from every multiple of 2^72? K = 2^72 - 1 - e"
      (constLimbs (2 ^ 72 - 1) 4)
  let K ⇐ gSubSat c K0 [r3.2.1, c.2.2, c.2.2, c.2.2]
  let bd ⇐ gDec c r3.1 [r3.2.1, c.2.2, c.2.2, c.2.2] K 2 8
  let k1021 ⇐ Gen.noted
      "\nThe cell: exponent 1021 - d in bits 53 and up, plus floor(Y / 2^72); 0 if undecided"
      (Gen.emit (.const (ow 1021)))
  let q ⇐ Gen.emit (.sub k1021 r3.2.2)
  let qs ⇐ Gen.emit (.shl q 53)
  let n ⇐ Gen.emit (.add bd.1 qs)
  Gen.emit (.sel bd.2 c.2.2 n)

private theorem ow_mod64 (x : ℕ) : ow (x % 2 ^ 64) = ow x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod])

/-- `eaCell` from the doubled `Y`. -/
private theorem cell_out {y : ℕ} (hy : y < 2 ^ 128) :
    (if 0 < (ow (decD (y * 2 ^ (3 - eaQ y)) (2 ^ 72) (3 * 2 ^ (3 - eaQ y)))).toNat then 0 else
      y * 2 ^ (3 - eaQ y) / 2 ^ 72 + (1021 - (3 - eaQ y)) * 2 ^ 53) =
      (if eaDec y (69 + eaQ y) 3 then (1018 + eaQ y) * 2 ^ 53 + y / 2 ^ (69 + eaQ y) else 0) := by
  have hq : eaQ y ≤ 3 := by unfold eaQ; split_ifs <;> omega
  set t := 3 - eaQ y with ht
  have h72 : 72 = (69 + eaQ y) + t := by omega
  have hb : y * 2 ^ t / 2 ^ 72 = y / 2 ^ (69 + eaQ y) := by
    rw [h72, Nat.pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
  have hd := dec_floor (V := y * 2 ^ t) (s := 72) (e := 3 * 2 ^ t)
    (by have : 2 ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 3 * 2 ^ t + 1 ≤ 3 * 2 ^ 3 + 1 := by omega
          _ ≤ 2 ^ 72 := by norm_num)
  rw [h72, dec_shift, ← h72] at hd
  have hD : decD (y * 2 ^ t) (2 ^ 72) (3 * 2 ^ t) ≤ 2 := decD_le (by positivity) (by
    have : 2 ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 3 * 2 ^ t ≤ 3 * 2 ^ 3 := by omega
      _ < 2 ^ 72 := by norm_num)
  rw [ow_toNat (by omega), hd, hb, show 1021 - t = 1018 + eaQ y by omega]
  by_cases h0 : decD (y * 2 ^ t) (2 ^ 72) (3 * 2 ^ t) = 0
  · rw [h0]; simp; ring
  · have hp : 0 < decD (y * 2 ^ t) (2 ^ 72) (3 * 2 ^ t) := Nat.pos_of_ne_zero h0
    simp only [Nat.reducePow] at hp h0 ⊢
    simp [hp, h0]

/-- **The cell path as a word program.** -/
theorem gCell_spec (ρ₀ : Env Γ₀) {D : EA64Data}
    (hL : ∀ i, 1 ≤ i → i ≤ 94 → (D.A.getD i []).length = 19) {wb W : ℕ} (hW : W < 2 ^ 64)
    (h1 : 0x3fb0000000000000 ≤ W % 2 ^ 63) (h2 : W % 2 ^ 63 < 0x4017c00000000000) :
    Spec ρ₀ (gCell (eaTab D) wb) (fun vs => Has vs wb (ow W))
      (fun o vs => Has vs o (ow (eaCell D W))) := by
  obtain ⟨hi1, hi94, hZ, hE1, hE2, -⟩ := cell_nat h1 h2
  have hEw : W / 2 ^ 52 % 2 ^ 11 = eaE W := by unfold eaE; omega
  have hMw : W % 2 ^ 52 + 2 ^ 52 = eaM W := by
    unfold eaM; simp only [show eaE W ≠ 0 by omega, ↓reduceIte]
  have hM53 : eaM W < 2 ^ 53 := by omega
  have hI : eaI W = eaM W / 2 ^ (1071 - eaE W) := rfl
  have hZt : eaZ W = eaM W * 2 ^ (eaE W - 1007) % 2 ^ 64 := rfl
  have hY : eaY D W = eaHor (eaZ W) (eaCo D (eaI W)) := rfl
  generalize eaE W = E at hEw hE1 hE2 hI hZt
  generalize eaM W = M at hMw hM53 hI hZt
  generalize eaI W = I at hi1 hi94 hI hY
  generalize eaZ W = Zt at hZ hZt hY
  unfold gCell eaCell
  refine Spec.start fun vs0 hw => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.emit_step (w := ow (W / 2 ^ 52))
    (fun vs hv => by rw [sem_shr (hw.mono (by ext_tac)), ow_shr hW]) fun e0 vs2 e2 he0 => ?_
  refine Spec.emit_step (w := ow (2 ^ 11 - 1)) (fun _ _ => rfl) fun c11 vs3 e3 hc11 => ?_
  refine Spec.emit_step (w := ow E)
    (fun vs hv => by
      rw [sem_and (he0.mono (by ext_tac)) (hc11.mono hv), ow_and (by omega) (by norm_num), hEw])
    fun eE vs4 e4 hE => ?_
  refine Spec.emit_step (w := ow (2 ^ 52 - 1)) (fun _ _ => rfl) fun c52 vs5 e5 hc52 => ?_
  refine Spec.emit_step (w := ow (W % 2 ^ 52))
    (fun vs hv => by rw [sem_and (hw.mono (by ext_tac)) (hc52.mono hv), ow_and hW (by norm_num)])
    fun m vs6 e6 hm => ?_
  refine Spec.emit_step (w := ow (2 ^ 52)) (fun _ _ => rfl) fun h52 vs7 e7 hh52 => ?_
  refine Spec.emit_step (w := ow M)
    (fun vs hv => by rw [sem_add (hm.mono (by ext_tac)) (hh52.mono hv), ow_add, hMw])
    fun mM vs8 e8 hM => ?_
  refine Spec.emit_step (w := ow 1071) (fun _ _ => rfl) fun k1071 vs9 e9 hk1071 => ?_
  refine Spec.emit_step (w := ow (1071 - E))
    (fun vs hv => by
      rw [sem_sub (hk1071.mono (by ext_tac)) (hE.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun s1 vs10 e10 hs1 => ?_
  refine Spec.emit_step (w := ow I)
    (fun vs hv => by
      rw [sem_shrv (hM.mono (by ext_tac)) (hs1.mono hv), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shr (by omega), hI])
    fun iw vs11 e11 hiw => ?_
  refine Spec.emit_step (w := ow 1007) (fun _ _ => rfl) fun k1007 vs12 e12 hk1007 => ?_
  refine Spec.emit_step (w := ow (E - 1007))
    (fun vs hv => by
      rw [sem_sub (hE.mono (by ext_tac)) (hk1007.mono hv), ow_sub (by omega) (by omega)])
    fun s2 vs13 e13 hs2 => ?_
  refine Spec.emit_step (w := ow Zt)
    (fun vs hv => by
      rw [sem_shlv (hM.mono (by ext_tac)) (hs2.mono hv), ow_toNat (by omega),
        Nat.mod_eq_of_lt (by omega), ow_shl, hZt, ow_mod64])
    fun zt vs14 e14 hzt => ?_
  refine Spec.emit_step (w := ow (Zt % 2 ^ 32))
    (fun vs hv => by rw [sem_and (hzt.mono (by ext_tac)) (hc.1.mono (by ext_tac)), ow_and32 hZ])
    fun z0 vs15 e15 hz0 => ?_
  refine Spec.emit_step (w := ow (Zt / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (hzt.mono (by ext_tac)), ow_shr hZ]) fun z1 vs16 e16 hz1 => ?_
  have hz : LV vs16 [z0, z1] 2 Zt := lv_two hZ (hz0.mono (by ext_tac)) hz1
  refine Spec.emit_step (w := ow 76) (fun _ _ => rfl) fun k76 vs17 e17 hk76 => ?_
  refine Spec.emit_step (w := ow (I * 76))
    (fun vs hv => by rw [sem_mul (hiw.mono (by ext_tac)) (hk76.mono hv), ow_mul])
    fun base vs18 e18 hbase => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 60) (n := 2) (by norm_num)) (fun _ _ => trivial)
    fun C60 vs19 e19 hC60 => ?_
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hz.mono (by ext_tac), hC60.mono hv⟩)
    fun N vs20 e20 hN => ?_
  have hZ4 : LV vs20 (List.replicate 4 c.2.2) 4 0 := LV.zeros (hc.2.2.mono (by ext_tac)) 4
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) (List.replicate 4 c.2.2) N
      (by rw [hZ4.2.1, hN.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hZ4.1 hv,
      Limbs.mono hN.1 hv⟩)
    fun NZ vs21 e21 ⟨hn1, hn2, hn3⟩ => ?_
  rw [lval_mono hZ4.1 e21, hZ4.2.2, lval_mono hN.1 e21, hN.2.2, hZ4.2.1] at hn3
  have hNZ : LV vs21 NZ (4 + 1) (2 ^ 128 - Zt * 2 ^ 60) :=
    ⟨hn1, by rw [hn2, List.length_replicate], by omega⟩
  have hNZ4 := lv_takeMod hNZ 4 (by omega)
  have hTlen : (eaTab D).length = 8192 := limbTab_length _ _ _
  refine Spec.gen_step (gHorC_spec ρ₀ (ws := eaTab D) (limbTab_lt _ _ _) (by rw [hTlen]; norm_num)
      (B := ow (I * 76)) (Zt := Zt) 18 0 (by rw [hTlen, ow_toNat (by omega)]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hbase.mono (by ext_tac), hz.mono (by ext_tac),
      hNZ4.mono hv, hZ4.mono (by ext_tac)⟩)
    fun Y vs22 e22 hYl => ?_
  have htl : tl (eaTab D) (ow (I * 76)).toNat 0 (18 + 1) = eaCo D I := by
    have hl := hL I hi1 hi94
    refine tl_eq _ _ 19 0 _ (by unfold eaCo; rw [List.length_map, hl]) fun j hj => ?_
    rw [ow_toNat (by omega), Nat.add_zero, Nat.mul_comm I 76, eaTab_val D (by omega) hj hl]
  rw [htl, ← hY] at hYl
  set y := eaY D W with hyd
  have hy := hYl.lt
  refine Spec.emit_step (w := ow 3) (fun _ _ => rfl) fun e3 vs23 e23 he3 => ?_
  refine Spec.gen_step (gCasc_spec ρ₀ (c := c) (y := y) (ev := 3) (dv := 0))
    (fun vs hv => ⟨hc.mono (by ext_tac), hYl.mono (by ext_tac), he3.mono hv,
      (hc.2.2.mono (by ext_tac) : Has vs c.2.2 (ow 0))⟩)
    fun r1 vs24 e24 ⟨hr1, hr1e, hr1d⟩ => ?_
  refine Spec.gen_step (gCasc_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hr1.mono hv, hr1e.mono hv, hr1d.mono hv⟩)
    fun r2 vs25 e25 ⟨hr2, hr2e, hr2d⟩ => ?_
  refine Spec.gen_step (gCasc_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hr2.mono hv, hr2e.mono hv, hr2d.mono hv⟩)
    fun r3 vs26 e26 ⟨hr3, hr3e, hr3d⟩ => ?_
  rw [casc3 hy] at hr3 hr3e hr3d
  dsimp only at hr3 hr3e hr3d
  have hq : eaQ y ≤ 3 := by unfold eaQ; split_ifs <;> omega
  have het : 3 * 2 ^ (3 - eaQ y) ≤ 24 := by
    have : 2 ^ (3 - eaQ y) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hE4 : LV vs26 [r3.2.1, c.2.2, c.2.2, c.2.2] 4 (3 * 2 ^ (3 - eaQ y)) :=
    lv_word4 (by omega) hr3e (hc.2.2.mono (by ext_tac))
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 72 - 1) (n := 4) (by norm_num)) (fun _ _ => trivial)
    fun K0 vs27 e27 hK0 => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hK0.mono hv, hE4.mono (by ext_tac)⟩)
    fun K vs28 e28 hK => ?_
  have hr3v : y * 2 ^ (3 - eaQ y) < 2 ^ 128 := hr3.lt
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) (n := 4) (v := y * 2 ^ (3 - eaQ y))
      (e := 3 * 2 ^ (3 - eaQ y)) 2 (r := 8) (by norm_num) (by norm_num; omega)
      (by norm_num; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hr3.mono (by ext_tac), hE4.mono (by ext_tac),
      hK.mono hv⟩)
    fun bd vs29 e29 ⟨hb, hd⟩ => ?_
  rw [show 32 * 2 + 8 = 72 by norm_num] at hb hd
  refine Spec.emit_step (w := ow 1021) (fun _ _ => rfl) fun k1021 vs30 e30 hk1021 => ?_
  refine Spec.emit_step (w := ow (1021 - (3 - eaQ y)))
    (fun vs hv => by
      rw [sem_sub (hk1021.mono hv) (hr3d.mono (by ext_tac)), ow_sub (by omega) (by norm_num)])
    fun qw vs31 e31 hqw => ?_
  refine Spec.emit_step (w := ow ((1021 - (3 - eaQ y)) * 2 ^ 53))
    (fun vs hv => by rw [sem_shl (hqw.mono hv), ow_shl]) fun qs vs32 e32 hqs => ?_
  refine Spec.emit_step (w := ow (y * 2 ^ (3 - eaQ y) / 2 ^ 72 + (1021 - (3 - eaQ y)) * 2 ^ 53))
    (fun vs hv => by rw [sem_add (hb.mono (by ext_tac)) (hqs.mono hv), ow_add]) fun n vs33 e33 hn => ?_
  refine (Spec.emit (ρ₀ := ρ₀) (F := fun _ => True) (fun _ _ _ => trivial)).conseq
    (fun vs hv => ⟨?_, trivial⟩) (fun o vs h => h.1)
  rw [sem_sel (ρ₀ := ρ₀) (hd.mono (by ext_tac)) (hc.2.2.mono (by ext_tac)) (hn.mono hv),
    show (0 : BitVec 64) = ow 0 from rfl, ← cell_out hy]
  split_ifs <;> rfl

end Mathri.Erf
