/-
The kernel of the accurate path of the correctly rounded binary64 `log2` as a straight-line word
program (`gKer`), proved to compute `S1` and `S2` of `Mathri.Log2.l64AccKer`.

Horner's scheme (`gHorL`) runs on 4 limbs: both `c + a·H/2^128` and `c - a·H/2^128` are computed and
the sign of `w` picks one. It needs every partial sum below `2^128` (`l64HorLinOK`) and, for the
difference, `a·H/2^128 ≤ c`, which `l64HorOK` gives for `a ≤ 2^120`. `M = 2·a·H` is exact in 9 limbs,
`Λ[j]` is read from a table of 9 limbs an entry, and `S1`, `S2` are exact in 9 limbs.
-/
module

public import Mathri.Log2.F64.CR.LinRed
public import Mathri.Log2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.IR.Lin Mathri.Exp2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Bounds on the data -/

/-- Every suffix of the coefficients has its bound below `2^128`. -/
def l64HorLinOK : List ℕ → Bool
  | [] => true
  | c :: cs => decide (horB (c :: cs) < 2 ^ 128) && l64HorLinOK cs

/-- **What the word program needs of the data**: `Rn[j] < 2^64`, `Λ[j] < 2^260`, and the partial
sums of Horner's scheme below `2^128`. -/
def L64LinOK (D : L64AccData) : Bool :=
  (List.range 128).all (fun i => decide (D.Rn.getD i 0 < 2 ^ 64) && decide (D.Lam.getD i 0 < 2 ^ 260)) &&
    l64HorLinOK D.C

private theorem l64HorLinOK_cons {c : ℕ} {cs : List ℕ} :
    l64HorLinOK (c :: cs) = true ↔ horB (c :: cs) < 2 ^ 128 ∧ l64HorLinOK cs = true := by
  simp [l64HorLinOK]

theorem L64LinOK_spec {D : L64AccData} (h : L64LinOK D = true) :
    (∀ i < 128, D.Rn.getD i 0 < 2 ^ 64 ∧ D.Lam.getD i 0 < 2 ^ 260) ∧ l64HorLinOK D.C = true := by
  simp only [L64LinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h

theorem a64Mul_le256 {a : ℕ} (h : ℕ) (ha : a ≤ 2 ^ 120) : a64Mul a h ≤ h / 256 := by
  unfold a64Mul
  calc a * h / 2 ^ 128 ≤ 2 ^ 120 * h / 2 ^ 128 := Nat.div_le_div_right (Nat.mul_le_mul_right _ ha)
    _ = h / 256 := by
      rw [show (2 : ℕ) ^ 128 = 2 ^ 120 * 256 by norm_num, Nat.mul_div_mul_left _ _ (by positivity)]

theorem l64Hor_le {neg : Bool} {a : ℕ} (ha : a ≤ 2 ^ 120) :
    ∀ cs : List ℕ, l64HorOK cs = true → l64Hor neg a cs ≤ horB cs
  | [], _ => le_refl _
  | [_], _ => le_refl _
  | c :: c' :: cs, h => by
      simp only [l64HorOK, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := l64Hor_le (neg := neg) ha (c' :: cs) h.2
      have h2 := a64Mul_le256 (l64Hor neg a (c' :: cs)) ha
      have h3 := Nat.div_le_div_right (c := 256) ih
      simp only [l64Hor, horB]
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## Horner -/

/-- `l64Hor neg A cs` from the 4 limbs of `A` and the word of `neg`, the coefficients as constants. -/
def gHorL (mask one neg : ℕ) (a : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 4
  | [c] => constLimbs c 4
  | c :: c' :: cs => do
      let h ⇐ gHorL mask one neg a (c' :: cs)
      let m ⇐ gMul4 mask a h
      let k ⇐ constLimbs c 4
      let s ⇐ addRow mask none k m
      let t ⇐ subLimbs mask one k m
      selLimbs neg (s.take 4) (t.take 4)

/-- The value of one step of `gHorL`. -/
private theorem hor_step {nb : Bool} {c p Ls Lt : ℕ} (hc : c + p < 2 ^ (32 * 4) ∨ nb = false)
    (hp : nb = false → p ≤ c) (hs : Ls = c + p) (ht : Lt + p = c + 2 ^ (32 * 4)) (hc' : c < 2 ^ (32 * 4)) :
    (if nb = true then Ls % 2 ^ (32 * 4) else Lt % 2 ^ (32 * 4)) =
      if nb = true then c + p else c - p := by
  cases nb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := hp rfl
    rw [show Lt = (c - p) + 2 ^ (32 * 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [↓reduceIte]
    rcases hc with hc | hc
    · rw [hs, Nat.mod_eq_of_lt hc]
    · exact absurd hc (by decide)

theorem gHorL_spec (ρ₀ : Env Γ₀) {mask one neg : ℕ} {nb : Bool} (a : List ℕ) (ha4 : a.length = 4) :
    ∀ (cs : List ℕ), l64HorOK cs = true → l64HorLinOK cs = true →
      Spec ρ₀ (gHorL mask one neg a cs)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
          Limbs vs a ∧ lval vs a ≤ 2 ^ 120)
        (fun r vs => Limbs vs r ∧ r.length = 4 ∧ lval vs r = l64Hor nb (lval vs a) cs)
  | [], _, _ => by
      unfold gHorL
      refine Spec.conseq (constLimbs_spec ρ₀ 0 4) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], _, hl => by
      unfold gHorL
      have hc : c < 2 ^ 128 := by simp only [l64HorLinOK, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
      refine Spec.conseq (constLimbs_spec ρ₀ c 4) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, l64Hor, Nat.mod_eq_of_lt (a := c) (by norm_num; omega)]⟩
  | c :: c' :: cs, hd, hl => by
      unfold gHorL
      have hd' := hd
      simp only [l64HorOK, Bool.and_eq_true, decide_eq_true_eq] at hd'
      obtain ⟨hB, hd'⟩ := hd'
      obtain ⟨hb, hl'⟩ := l64HorLinOK_cons.1 hl
      refine Spec.start fun vs0 ⟨hm, hone, hneg, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHorL_spec ρ₀ (nb := nb) a ha4 (c' :: cs) hd' hl')
        (fun vs hv => ⟨hm.mono hv, hone.mono hv, hneg.mono hv, Limbs.mono hzl hv, by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      refine Spec.gen_step (gMul4_spec ρ₀ (mask := mask) a h ha4 hh2)
        (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hzl (by ext_tac), Limbs.mono hh1 hv⟩)
        fun m vs2 e2 ⟨hm1, hm2, hm3⟩ => ?_
      rw [lval_mono hzl (by ext_tac), lval_mono hh1 e2, hh3, lval_mono hzl e1] at hm3
      refine Spec.gen_step (constLimbs_spec ρ₀ c 4) (fun _ _ => trivial)
        fun k vs3 e3 ⟨hk1, hk2, hk3⟩ => ?_
      have hc : c < 2 ^ (32 * 4) := by simp only [horB] at hb; norm_num; omega
      rw [Nat.mod_eq_of_lt hc] at hk3
      refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) k m (by rw [hk2, hm2]))
        (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hk1 hv, Limbs.mono hm1 (by ext_tac)⟩)
        fun s vs4 e4 ⟨hs1, hs2, hs3⟩ => ?_
      rw [lval_mono hk1 e4, hk3, lval_mono hm1 (by ext_tac), hm3,
        show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs3
      refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) k m (by rw [hk2, hm2]))
        (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hk1 (by ext_tac),
          Limbs.mono hm1 (by ext_tac)⟩)
        fun t vs5 e5 ⟨ht1, ht2, ht3⟩ => ?_
      rw [lval_mono hk1 (by ext_tac), hk3, lval_mono hm1 (by ext_tac), hm3, hk2] at ht3
      refine Spec.last (selLimbs_spec ρ₀ (c := neg) (w := ow (if nb then 1 else 0)) (s.take 4) (t.take 4)
        (by simp [hs2, ht2, hk2]))
        (fun vs hv => ⟨hneg.mono (by ext_tac), Limbs.mono (Limbs.take hs1 4) (by ext_tac),
          Limbs.mono (Limbs.take ht1 4) hv⟩)
        fun r vs hv ⟨hr1, hr2, hr3⟩ => ?_
      refine ⟨hr1, by simp [hr2, hs2, hk2], ?_⟩
      set A := lval vs0 a with hA
      set H := l64Hor nb A (c' :: cs) with hH
      have hHb : H ≤ horB (c' :: cs) := l64Hor_le hzv _ hd'
      have hp := a64Mul_le256 H hzv
      rw [hr3, lval_mono (Limbs.take hs1 4) (by ext_tac), lval_take hs1,
        lval_mono (Limbs.take ht1 4) (by ext_tac), lval_take ht1,
        ow_sel (c := if nb then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
        lval_mono hzl (show Ext vs0 vs by ext_tac)]
      rw [hor_step (c := c) (p := a64Mul A H) (Lt := lval vs5 t)
        (by simp only [horB] at hb; norm_num; omega) (fun _ => by omega) hs3 ht3 hc]
      cases nb <;> rfl

/-! ## The kernel -/

theorem lval_rep {vs : List (BitVec 64)} {zr : ℕ} (h : (vs.getD zr 0).toNat = 0) :
    ∀ n, lval vs (List.replicate n zr) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, lval_cons, h, lval_rep h n]; rfl

theorem Limbs.rep {vs : List (BitVec 64)} {zr : ℕ} (h : Has vs zr 0) (n : ℕ) :
    Limbs vs (List.replicate n zr) := fun ix hix => by
  rw [List.eq_of_mem_replicate hix]; exact ⟨h.1, by rw [h.2]; decide⟩

private theorem bnd_M {A H : ℕ} (ha : A ≤ 2 ^ 120) (hH : H < 2 ^ 128) : 2 * (A * H) < 2 ^ 249 := by
  have h1 : A * H ≤ 2 ^ 120 * H := Nat.mul_le_mul_right _ ha
  have h2 : 2 ^ 120 * H < 2 ^ 120 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left hH (by positivity)
  calc 2 * (A * H) < 2 * (2 ^ 120 * 2 ^ 128) := by omega
    _ = 2 ^ 249 := by norm_num

theorem bnd_sum {L K M : ℕ} (hL : L < 2 ^ 260) (hK : K < 2 ^ 13) (hM : M < 2 ^ 249) :
    L + K * 2 ^ 256 + M < 2 ^ (32 * 9) := by
  have : K * 2 ^ 256 < 2 ^ 13 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_right hK (by positivity)
  calc L + K * 2 ^ 256 + M < 2 ^ 260 + 2 ^ 13 * 2 ^ 256 + 2 ^ 249 := by omega
    _ ≤ 2 ^ (32 * 9) := by norm_num

theorem bnd_S2 {M : ℕ} (hM : M < 2 ^ 249) : 2049 * 2 ^ 256 + M < 2 ^ (32 * 9) := by
  calc 2049 * 2 ^ 256 + M < 2049 * 2 ^ 256 + 2 ^ 249 := by omega
    _ ≤ 2 ^ (32 * 9) := by norm_num

/-- `S1` and `S2` of `l64AccKer` from the words of `k + 2048`, `j` and `Z`, each in 9 limbs. -/
def gKer (D : L64AccData) (Kw j Z : ℕ) : Gen (List ℕ × List ℕ × ℕ × ℕ) := do
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let one ⇐ Gen.emit (.const 1)
  let w ⇐ gW mask one D.Rn j Z
  let H ⇐ Gen.noted "\nHorner's scheme: H = log2(1 + w) / w *"
      <| Gen.noted "2^127, both signs computed, then selected."
      (gHorL mask one w.2 w.1 D.C)
  let aq ⇐ Gen.noted "M = 2 * a * H = |log2(1 + w)| * 2^256."
      (mulLimbs mask w.1 H)
  let M ⇐ addRow mask none aq aq
  let c9 ⇐ Gen.noted "\nlog2(x) = (S1 - S2) / 2^256, with Lam[j] = (1 - log2(R[j])) * 2^256:"
      <| Gen.noted "S1 = K * 2^256 + Lam[j], plus M if w >= 0; S2 = 2049 * 2^256, plus M"
      <| Gen.noted "if w < 0."
      (Gen.emit (.const (ow 9)))
  let b ⇐ Gen.emit (.mul j c9)
  let L ⇐ tabLimbs "" (limbTab D.Lam 9 2048) b 0 9
  let zr ⇐ Gen.emit (.const 0)
  let X ⇐ addRow mask none L (List.replicate 8 zr ++ [Kw])
  let Mp ⇐ selLimbs w.2 (List.replicate 9 zr) (M.take 9)
  let Mn ⇐ selLimbs w.2 (M.take 9) (List.replicate 9 zr)
  let S1 ⇐ addRow mask none (X.take 9) Mp
  let C ⇐ constLimbs (2049 * 2 ^ 256) 9
  let S2 ⇐ addRow mask none C Mn
  return (S1.take 9, S2.take 9, mask, one)

/-- `S1` and `S2` of `l64AccKer`, from the outputs of the reduction. -/
def l64S (D : L64AccData) (K j Zv : ℕ) : ℕ × ℕ :=
  let aw := l64W (Zv * D.Rn.getD j 0)
  let M := 2 * (aw.1 * l64Hor aw.2 aw.1 D.C)
  (K * 2 ^ 256 + D.Lam.getD j 0 + (if aw.2 then 0 else M), 2049 * 2 ^ 256 + (if aw.2 then M else 0))

theorem l64AccKer_S (D : L64AccData) (W : ℕ) :
    l64AccKer D W = l64S D (l64AccRed W).1 (l64AccRed W).2.1 (l64AccRed W).2.2 := rfl

/-- **The kernel as a word program.** -/
theorem gKer_spec (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {Kw j Z Kv J Zv : ℕ} (hK : Kv < 2 ^ 13) (hJ : J < 128) (hZv : Zv < 2 ^ 54)
    (ha : (l64W (Zv * D.Rn.getD J 0)).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gKer D Kw j Z) (fun vs => Has vs Kw (ow Kv) ∧ Has vs j (ow J) ∧ Has vs Z (ow Zv))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 9 ∧ lval vs o.1 = (l64S D Kv J Zv).1 ∧
        Limbs vs o.2.1 ∧ o.2.1.length = 9 ∧ lval vs o.2.1 = (l64S D Kv J Zv).2 ∧
        Has vs o.2.2.1 0xffffffff ∧ Has vs o.2.2.2 1) := by
  obtain ⟨hT, hHL⟩ := L64LinOK_spec hD
  obtain ⟨hRn, hLam⟩ := hT J hJ
  unfold gKer
  refine Spec.start fun vs0 ⟨hKw, hj, hZ⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs2 e2 hone => ?_
  refine Spec.gen_step (gW_spec ρ₀ (mask := mask) (one := one) (Rn := D.Rn) hJ hZv hRn ha)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono hv, hj.mono (by ext_tac), hZ.mono (by ext_tac)⟩)
    fun w vs3 e3 ⟨ha1, ha2, ha3, hneg⟩ => ?_
  set aw := l64W (Zv * D.Rn.getD J 0) with haw
  refine Spec.gen_step (gHorL_spec ρ₀ (mask := mask) (one := one) (neg := w.2) (nb := aw.2) w.1 ha2 D.C hH hHL)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hneg.mono hv, Limbs.mono ha1 hv,
      by rw [lval_mono ha1 hv, ha3]; exact ha⟩)
    fun H vs4 e4 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono ha1 e4, ha3] at hH3
  set HV := l64Hor aw.2 aw.1 D.C with hHV
  have hHb : HV < 2 ^ 128 := by
    have := lval_lt hH1; rw [hH2, hH3] at this; exact this
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) w.1 H (by rw [ha2, hH2]; norm_num))
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono ha1 (by ext_tac), Limbs.mono hH1 hv⟩)
    fun aq vs5 e5 ⟨haq1, haq2, haq3⟩ => ?_
  rw [lval_mono ha1 (by ext_tac), ha3, lval_mono hH1 e5, hH3] at haq3
  rw [ha2, hH2] at haq2
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) aq aq rfl)
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono haq1 hv, Limbs.mono haq1 hv⟩)
    fun M vs6 e6 ⟨hM1, hM2, hM3⟩ => ?_
  rw [lval_mono haq1 e6, haq3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hM3
  rw [haq2] at hM2
  set MV := 2 * (aw.1 * HV) with hMV
  have hMV' : lval vs6 M = MV := by rw [hM3, hMV]; ring
  have hMlt' : MV < 2 ^ 249 := bnd_M ha hHb
  have hMlt : MV < 2 ^ (32 * 9) := lt_of_lt_of_le hMlt' (by norm_num)
  refine Spec.emit_step (w := ow 9) (fun _ _ => rfl) fun c9 vs7 e7 hc9 => ?_
  refine Spec.emit_step (w := ow (J * 9))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc9.mono (by ext_tac)), ow_mul])
    fun b vs8 e8 hb => ?_
  have vb : (ow (J * 9)).toNat = 9 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.Lam 9 2048) (base := b) (b := ow (J * 9))
    (limbTab_lt D.Lam 9 2048) 0 9 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun L vs9 e9 ⟨hL1, hL2, hL3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (by norm_num), Nat.mod_eq_of_lt (lt_of_lt_of_le hLam (by norm_num))] at hL3
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs10 e10 hzr => ?_
  have hz0 : ∀ vs, Ext vs10 vs → (vs.getD zr 0).toNat = 0 := fun vs hv => by rw [(hzr.mono hv).2]; rfl
  have hKl : Limbs vs10 (List.replicate 8 zr ++ [Kw]) :=
    Limbs.append (Limbs.rep hzr 8) (Limbs.of_has (hKw.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; omega))
  have vK : lval vs10 (List.replicate 8 zr ++ [Kw]) = Kv * 2 ^ 256 := by
    rw [lval_append, lval_rep (hz0 _ (Ext.refl _)), lval_single, (hKw.mono (by ext_tac)).2, ow_toNat (by omega)]
    simp; ring
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) L (List.replicate 8 zr ++ [Kw])
      (by simp [hL2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hL1 (by ext_tac), Limbs.mono hKl hv⟩)
    fun X vs11 e11 ⟨hX1, hX2, hX3⟩ => ?_
  rw [lval_mono hL1 (by ext_tac), hL3, lval_mono hKl e11, vK, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.add_zero] at hX3
  have hXlt : D.Lam.getD J 0 + Kv * 2 ^ 256 < 2 ^ (32 * 9) := by
    have := bnd_sum hLam hK (M := 0) (by norm_num); rwa [Nat.add_zero] at this
  have hzr9 : Limbs vs11 (List.replicate 9 zr) := Limbs.rep (hzr.mono (by ext_tac)) 9
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := w.2) (w := ow (if aw.2 then 1 else 0)) (List.replicate 9 zr)
      (M.take 9) (by simp [hM2]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), hzr9.mono hv, Limbs.mono (Limbs.take hM1 9) (by ext_tac)⟩)
    fun Mp vs12 e12 ⟨hMp1, hMp2, hMp3⟩ => ?_
  rw [ow_sel (c := if aw.2 then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep (hz0 _ (by ext_tac)), lval_mono (Limbs.take hM1 9) (by ext_tac), lval_take hM1, hMV',
    Nat.mod_eq_of_lt hMlt] at hMp3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := w.2) (w := ow (if aw.2 then 1 else 0)) (M.take 9)
      (List.replicate 9 zr) (by simp [hM2]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), Limbs.mono (Limbs.take hM1 9) (by ext_tac), hzr9.mono (by ext_tac)⟩)
    fun Mn vs13 e13 ⟨hMn1, hMn2, hMn3⟩ => ?_
  rw [ow_sel (c := if aw.2 then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep (hz0 _ (by ext_tac)), lval_mono (Limbs.take hM1 9) (by ext_tac), lval_take hM1, hMV',
    Nat.mod_eq_of_lt hMlt] at hMn3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) (X.take 9) Mp
      (by simp [hX2, hL2, hMp2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono (Limbs.take hX1 9) (by ext_tac),
      Limbs.mono hMp1 (by ext_tac)⟩)
    fun S1 vs14 e14 ⟨hS11, hS12, hS13⟩ => ?_
  rw [lval_mono (Limbs.take hX1 9) (by ext_tac), lval_take hX1, hX3, Nat.mod_eq_of_lt hXlt,
    lval_mono hMp1 (by ext_tac), hMp3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hS13
  refine Spec.gen_step (constLimbs_spec ρ₀ (2049 * 2 ^ 256) 9) (fun _ _ => trivial)
    fun C vs15 e15 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hC3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) C Mn (by rw [hC2, hMn2]; simp [hM2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hC1 hv, Limbs.mono hMn1 (by ext_tac)⟩)
    fun S2 vs16 e16 ⟨hS21, hS22, hS23⟩ => ?_
  rw [lval_mono hC1 e16, hC3, lval_mono hMn1 (by ext_tac), hMn3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.add_zero] at hS23
  refine Spec.ret fun vs hv => ?_
  have hS1lt : lval vs14 S1 < 2 ^ (32 * 9) := by
    rw [hS13]; split_ifs
    · exact bnd_sum hLam hK (M := 0) (by norm_num)
    · exact bnd_sum hLam hK hMlt'
  have hS2lt : lval vs16 S2 < 2 ^ (32 * 9) := by
    rw [hS23]; split_ifs
    · exact bnd_S2 hMlt'
    · exact bnd_S2 (M := 0) (by norm_num)
  refine ⟨Limbs.mono (Limbs.take hS11 9) (by ext_tac), by simp [hS12, hX2, hL2], ?_,
    Limbs.mono (Limbs.take hS21 9) hv, by simp [hS22, hC2], ?_, hmask.mono (by ext_tac), hone.mono (by ext_tac)⟩
  · rw [lval_mono (Limbs.take hS11 9) (by ext_tac), lval_take hS11, Nat.mod_eq_of_lt hS1lt, hS13]
    simp only [l64S, ← haw, ← hHV, ← hMV]
    split_ifs <;> ring
  · rw [lval_mono (Limbs.take hS21 9) hv, lval_take hS21, Nat.mod_eq_of_lt hS2lt, hS23]
    simp only [l64S, ← haw, ← hHV, ← hMV]

end Mathri.Log2
