/-
The kernel of the accurate path of the binary64 `asinh_cr` as a straight-line word program
(`gAsKer`): from the words of `K`, `q`, `j` and the 15 limbs of `P = (1 + w)·2^424`, the 9 limbs of
`S1` and `S2` of `asLogV`.

`|P - 2^424|` and the sign of `w` come from the two differences; `wf = ⌊|P - 2^424|/2^232⌋` in 6 limbs,
`log2`'s Horner scheme (`Mathri.Log2.gHorL`) on its top 4 limbs, and `M = 2·⌊wf·H/2^64⌋` in 9 limbs.
The rest is `log2`'s kernel (`Mathri.Log2.gKer`) with `K + q + 1024` for its exponent.
-/
module

public import Mathri.Asinh.F64.CR.LinRed

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.IR.Lin Mathri.Atan
open Mathri.Log2 (L64AccData L64LinOK L64LinOK_spec l64HorOK l64Hor gHorL gHorL_spec lval_rep
  bnd_sum bnd_S2)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `S1` and `S2` of `asLogV` from `K`, `q`, `j` and `P`. -/
def asS (D : L64AccData) (K Q J P : ℕ) : ℕ × ℕ :=
  let neg := decide (P < 2 ^ 424)
  let M := asM D (asWf P) neg
  ((K + Q + 1024) * 2 ^ 256 + D.Lam.getD J 0 + (if neg then 0 else M),
    2049 * 2 ^ 256 + (if neg then M else 0))

theorem asLogV_eq (D : L64AccData) (K V : ℕ) : asLogV D K V = asS D K (asQ V) (asJ V) (asP D V) := rfl

/-- The sign and the magnitude of `S1 - S2` in `n` limbs. -/
private theorem fin_Tn {N S1 S2 a b : ℕ} (h1 : S1 < N) (h2 : S2 < N)
    (ha : a + S2 = S1 + N) (hb : b + S1 = S2 + N) :
    (a / N % 2 ^ 32 < 1 ↔ S1 < S2) ∧
      (if S1 < S2 then b % N else a % N) = if S1 < S2 then S2 - S1 else S1 - S2 := by
  have hN : 0 < N := by omega
  by_cases h : S1 < S2
  · have ha' : a / N = 0 := Nat.div_eq_of_lt (by omega)
    refine ⟨by rw [ha']; simp [h], ?_⟩
    simp only [h, ↓reduceIte]
    rw [show b = (S2 - S1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have ha' : a / N = 1 := by
      rw [show a = (S1 - S2) + N * 1 by omega, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (by omega)]
    refine ⟨by rw [ha']; simp [h], ?_⟩
    simp only [h, ↓reduceIte]
    rw [show a = (S1 - S2) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The sign word, `|P - 2^424|` (15 limbs) and `wf` (6 limbs) from the 15 limbs of `P`. -/
def gAsWf (c : ℕ × ℕ × ℕ) (P : List ℕ) : Gen (ℕ × List ℕ) := do
  let C ⇐ Gen.noted "w = P/2^424 - 1: the sign s (1 if w < 0) and wf = floor(|w|*2^192).\nBoth \
      differences are computed, and the non-borrowing one is kept"
      (constLimbs (2 ^ 424) 15)
  let dPC ⇐ subLimbs c.1 c.2.1 P C
  let dCP ⇐ subLimbs c.1 c.2.1 C P
  let s ⇐ Gen.emit (.ltu (dPC.getD 15 0) c.2.1)
  let Dabs ⇐ selLimbs s (dCP.take 15) (dPC.take 15)
  let wf ⇐ gShr c Dabs 7 8 6
  return (s, wf)

private theorem gAsWf_spec (ρ₀ : Env Γ₀) {c : ℕ × ℕ × ℕ} {P : List ℕ} {Pv : ℕ} (hwf : asWf Pv ≤ 2 ^ 184) :
    Spec ρ₀ (gAsWf c P) (fun vs => Cst vs c ∧ LV vs P 15 Pv)
      (fun o vs => Has vs o.1 (ow (if decide (Pv < 2 ^ 424) then 1 else 0)) ∧ LV vs o.2 6 (asWf Pv)) := by
  unfold gAsWf
  refine Spec.start fun vs0 ⟨hc, hP⟩ => ?_
  have hPlt := hP.lt
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 ^ 424) (n := 15) (by norm_num)) (fun _ _ => trivial)
    fun C vs1 e1 hC => ?_
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) P C (by rw [hP.2.1, hC.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hP.1 (by ext_tac),
      Limbs.mono hC.1 hv⟩)
    fun dPC vs2 e2 ⟨ha1, ha2, ha3⟩ => ?_
  rw [lval_mono hP.1 (by ext_tac), hP.2.2, lval_mono hC.1 e2, hC.2.2, hP.2.1] at ha3
  rw [hP.2.1] at ha2
  refine Spec.gen_step (subLimbs_spec ρ₀ (mask := c.1) (one := c.2.1) C P (by rw [hP.2.1, hC.2.1]))
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hC.1 (by ext_tac),
      Limbs.mono hP.1 (by ext_tac)⟩)
    fun dCP vs3 e3 ⟨hb1, hb2, hb3⟩ => ?_
  rw [lval_mono hP.1 (by ext_tac), hP.2.2, lval_mono hC.1 (by ext_tac), hC.2.2, hC.2.1] at hb3
  rw [hC.2.1] at hb2
  obtain ⟨hsgn, hTv⟩ := fin_Tn hPlt (by norm_num : 2 ^ 424 < 2 ^ (32 * 15)) ha3 hb3
  have hA15 := Mathri.IR.Lin.limbs_has ha1 (k := 15) (by omega)
  have vA15 : (vs2.getD (dPC.getD 15 0) 0).toNat = lval vs2 dPC / 2 ^ (32 * 15) % 2 ^ 32 :=
    Mathri.IR.Lin.lval_limb ha1 (by omega)
  refine Spec.emit_step (w := ow (if decide (Pv < 2 ^ 424) then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hA15.mono (by ext_tac)) (hc.2.1.mono (by ext_tac)), vA15,
        show (1 : BitVec 64).toNat = 1 from rfl]
      by_cases h : Pv < 2 ^ 424
      · rw [ite_t (hsgn.2 h), decide_eq_true h]; rfl
      · rw [ite_f (fun h' => h (hsgn.1 h')), decide_eq_false h]; rfl)
    fun s vs4 e4 hs => ?_
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := s) (w := ow (if decide (Pv < 2 ^ 424) then 1 else 0))
      (dCP.take 15) (dPC.take 15) (by simp [ha2, hb2]))
    (fun vs hv => ⟨hs.mono hv, Limbs.mono (Limbs.take hb1 15) (by ext_tac),
      Limbs.mono (Limbs.take ha1 15) (by ext_tac)⟩)
    fun Dabs vs5 e5 ⟨hD1, hD2, hD3⟩ => ?_
  rw [ow_sel (c := if decide (Pv < 2 ^ 424) then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_mono (Limbs.take hb1 15) (by ext_tac), lval_take hb1, lval_mono (Limbs.take ha1 15) (by ext_tac),
    lval_take ha1] at hD3
  simp only [decide_eq_true_eq] at hD3
  rw [hTv] at hD3
  simp only [List.length_take, hb2] at hD2
  norm_num only at hD2
  have hDL : LV vs5 Dabs 15 (if Pv < 2 ^ 424 then 2 ^ 424 - Pv else Pv - 2 ^ 424) := ⟨hD1, hD2, hD3⟩
  have hwfe : (if Pv < 2 ^ 424 then 2 ^ 424 - Pv else Pv - 2 ^ 424) / 2 ^ (32 * 7 + 8) = asWf Pv := by
    unfold asWf; split_ifs <;> rfl
  refine Spec.gen_step (gShr_spec' ρ₀ (c := c) 7 (by norm_num) 6 (by rw [hwfe]; omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hDL.mono hv⟩) fun wf vs6 e6 hwf' => ?_
  rw [hwfe] at hwf'
  exact Spec.ret fun vs hv => ⟨hs.mono (by ext_tac), hwf'.mono hv⟩

/-- `S1` and `S2` from the words of `K`, `q`, `j` and the 15 limbs of `P`. -/
def gAsKer (D : L64AccData) (c : ℕ × ℕ × ℕ) (K q j : ℕ) (P : List ℕ) : Gen (List ℕ × List ℕ) := do
  let sw ⇐ gAsWf c P
  let H ⇐ Gen.noted "\nlog2(1 + w) = w*q(w): Horner scheme for q on |w|, then M = \
      2*floor(wf*H/2^64),\nabout |log2(1 + w)|*2^256"
      (gHorL c.1 c.2.1 sw.1 (sw.2.drop 2) D.C)
  let MH ⇐ mulLimbs c.1 sw.2 H
  let M ⇐ addRow c.1 none (MH.drop 2) (MH.drop 2)
  let c1024 ⇐ Gen.noted "\nExponent part K + q + 1024 and the table term Lam[j] of this interval"
      (Gen.emit (.const (ow 1024)))
  let kq ⇐ Gen.emit (.add K q)
  let Kw ⇐ Gen.emit (.add kq c1024)
  let c9 ⇐ Gen.emit (.const (ow 9))
  let b ⇐ Gen.emit (.mul j c9)
  let L ⇐ tabLimbs "" (limbTab D.Lam 9 2048) b 0 9
  let X ⇐ addRow c.1 none L (List.replicate 8 c.2.2 ++ [Kw])
  let Mp ⇐ Gen.noted "\nS1 - S2 is the logarithm: M goes to S1 for w >= 0 and to S2 for w < 0, so \
      both\nstay nonnegative; S2 also has the offset 2049*2^256"
      (selLimbs sw.1 (List.replicate 9 c.2.2) M)
  let Mn ⇐ selLimbs sw.1 M (List.replicate 9 c.2.2)
  let S1 ⇐ addRow c.1 none (X.take 9) Mp
  let C ⇐ constLimbs (2049 * 2 ^ 256) 9
  let S2 ⇐ addRow c.1 none C Mn
  return (S1.take 9, S2.take 9)

private theorem asM_lt {wf H : ℕ} (hwf : wf ≤ 2 ^ 184) (hH : H < 2 ^ 128) :
    2 * (wf * H / 2 ^ 64) < 2 ^ 249 := by
  have h1 : wf * H < 2 ^ 184 * 2 ^ 128 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hwf)
    (Nat.mul_lt_mul_of_pos_left hH (by positivity))
  have h2 : wf * H / 2 ^ 64 < 2 ^ 248 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; norm_num at h1 ⊢; omega
  omega

theorem gAsKer_spec (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true) (hH : l64HorOK D.C = true)
    {c : ℕ × ℕ × ℕ} {K q j : ℕ} {P : List ℕ} {Kv Q J Pv : ℕ} (hKQ : Kv + Q + 1024 < 2 ^ 13)
    (hJ : J < 128) (hwf : asWf Pv ≤ 2 ^ 184) :
    Spec ρ₀ (gAsKer D c K q j P)
      (fun vs => Cst vs c ∧ Has vs K (ow Kv) ∧ Has vs q (ow Q) ∧ Has vs j (ow J) ∧ LV vs P 15 Pv)
      (fun o vs => LV vs o.1 9 (asS D Kv Q J Pv).1 ∧ LV vs o.2 9 (asS D Kv Q J Pv).2) := by
  obtain ⟨hT, hHL⟩ := L64LinOK_spec hD
  have hLam := (hT J hJ).2
  unfold gAsKer
  refine Spec.start fun vs0 ⟨hc, hK, hq, hj, hP⟩ => ?_
  refine Spec.gen_step (gAsWf_spec ρ₀ (c := c) hwf) (fun vs hv => ⟨hc.mono hv, hP.mono hv⟩)
    fun sw vs1 e1 ⟨hs, hW⟩ => ?_
  set nb := decide (Pv < 2 ^ 424) with hnb
  have ha : LV vs1 (sw.2.drop 2) 4 (asWf Pv / 2 ^ 64) :=
    ⟨Limbs.drop hW.1 2, by simp [hW.2.1], by rw [lval_drop hW.1, hW.2.2]⟩
  have ha120 : asWf Pv / 2 ^ 64 ≤ 2 ^ 120 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; norm_num at hwf ⊢; omega
  refine Spec.gen_step (gHorL_spec ρ₀ (mask := c.1) (one := c.2.1) (neg := sw.1) (nb := nb) (sw.2.drop 2)
      ha.2.1 D.C hH hHL)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), hs.mono hv, Limbs.mono ha.1 hv,
      by rw [lval_mono ha.1 hv, ha.2.2]; exact ha120⟩)
    fun H vs2 e2 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono ha.1 e2, ha.2.2] at hH3
  set HV := l64Hor nb (asWf Pv / 2 ^ 64) D.C with hHV
  have hHL' : LV vs2 H 4 HV := ⟨hH1, hH2, hH3⟩
  have hHb := hHL'.lt
  refine Spec.gen_step (gMulLV_spec ρ₀ (c := c) (by norm_num))
    (fun vs hv => ⟨hc.mono (by ext_tac), hW.mono (by ext_tac), hHL'.mono hv⟩) fun MH vs3 e3 hMH => ?_
  have hMd : LV vs3 (MH.drop 2) 8 (asWf Pv * HV / 2 ^ 64) :=
    ⟨Limbs.drop hMH.1 2, by simp [hMH.2.1], by rw [lval_drop hMH.1, hMH.2.2]⟩
  refine Spec.gen_step (addRow_spec ρ₀ (mask := c.1) none (C := 0) (by decide) (MH.drop 2) (MH.drop 2) rfl)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), rfl, Limbs.mono hMd.1 hv, Limbs.mono hMd.1 hv⟩)
    fun M vs4 e4 ⟨hM1, hM2, hM3⟩ => ?_
  rw [lval_mono hMd.1 e4, hMd.2.2, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hM3
  rw [hMd.2.1] at hM2
  set MV := asM D (asWf Pv) nb with hMV
  have hMV' : lval vs4 M = MV := by rw [hM3, hMV, asM, ← hHV]; ring
  have hMlt' : MV < 2 ^ 249 := asM_lt hwf hHb
  have hML : LV vs4 M 9 MV := ⟨hM1, hM2, hMV'⟩
  refine Spec.emit_step (w := ow 1024) (fun _ _ => rfl) fun c1024 vs5 e5 hc1024 => ?_
  refine Spec.emit_step (w := ow (Kv + Q))
    (fun vs hv => by rw [sem_add (hK.mono (by ext_tac)) (hq.mono (by ext_tac)), ow_add]) fun kq vs6 e6 hkq => ?_
  refine Spec.emit_step (w := ow (Kv + Q + 1024))
    (fun vs hv => by rw [sem_add (hkq.mono hv) (hc1024.mono (by ext_tac)), ow_add]) fun Kw vs7 e7 hKw => ?_
  refine Spec.emit_step (w := ow 9) (fun _ _ => rfl) fun c9 vs8 e8 hc9 => ?_
  refine Spec.emit_step (w := ow (J * 9))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc9.mono (by ext_tac)), ow_mul])
    fun b vs9 e9 hb => ?_
  have vb : (ow (J * 9)).toNat = 9 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.Lam 9 2048) (base := b) (b := ow (J * 9))
    (limbTab_lt D.Lam 9 2048) 0 9 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun L vs10 e10 ⟨hL1, hL2, hL3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hLam (by norm_num))] at hL3
  have hzr := hc.2.2.mono (show Ext vs0 vs10 by ext_tac)
  have hKl : LV vs10 (List.replicate 8 c.2.2 ++ [Kw]) 9 ((Kv + Q + 1024) * 2 ^ 256) := by
    have h1 := LV.single (hKw.mono (by ext_tac : Ext vs7 vs10)) (by omega)
    have := (LV.zeros hzr 8).append h1
    exact this.eq (by ring)
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 9))
    (fun vs hv => ⟨hc.mono (by ext_tac), (LV.mono (v := D.Lam.getD J 0) ⟨hL1, hL2, hL3⟩ hv), hKl.mono hv⟩)
    fun X vs11 e11 hX => ?_
  have hXlt : D.Lam.getD J 0 + (Kv + Q + 1024) * 2 ^ 256 < 2 ^ (32 * 9) := by
    have := bnd_sum hLam hKQ (M := 0) (by norm_num); rwa [Nat.add_zero] at this
  have hX9 := (hX.take 9 (by norm_num) hXlt)
  refine Spec.gen_step (gSel_spec ρ₀ (s := sw.1) (w := ow (if nb then 1 else 0)) (n := 9))
    (fun vs hv => ⟨hs.mono (by ext_tac), (LV.zeros hzr 9).mono (by ext_tac), hML.mono (by ext_tac)⟩)
    fun Mp vs12 e12 hMp => ?_
  rw [ow_sel (c := if nb then 1 else 0) (by split_ifs <;> norm_num), ite_pos01] at hMp
  refine Spec.gen_step (gSel_spec ρ₀ (s := sw.1) (w := ow (if nb then 1 else 0)) (n := 9))
    (fun vs hv => ⟨hs.mono (by ext_tac), hML.mono (by ext_tac), (LV.zeros hzr 9).mono (by ext_tac)⟩)
    fun Mn vs13 e13 hMn => ?_
  rw [ow_sel (c := if nb then 1 else 0) (by split_ifs <;> norm_num), ite_pos01] at hMn
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 9))
    (fun vs hv => ⟨hc.mono (by ext_tac), hX9.mono (by ext_tac), hMp.mono (by ext_tac)⟩) fun S1 vs14 e14 hS1 => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2049 * 2 ^ 256) (n := 9) (by norm_num)) (fun _ _ => trivial)
    fun C vs15 e15 hC => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c) (n := 9))
    (fun vs hv => ⟨hc.mono (by ext_tac), hC.mono hv, hMn.mono (by ext_tac)⟩) fun S2 vs16 e16 hS2 => ?_
  refine Spec.ret fun vs hv => ⟨?_, ?_⟩
  · refine ((hS1.mono (by ext_tac)).take 9 (by norm_num) ?_).eq ?_
    · split_ifs
      · exact bnd_sum hLam hKQ (M := 0) (by norm_num) |>.trans_eq' (by ring)
      · exact (bnd_sum hLam hKQ hMlt').trans_eq' (by ring)
    · simp only [asS, ← hnb, ← hMV]; split_ifs <;> ring
  · refine ((hS2.mono hv).take 9 (by norm_num) ?_).eq ?_
    · split_ifs
      · exact bnd_S2 hMlt'
      · exact bnd_S2 (M := 0) (by norm_num)
    · simp only [asS, ← hnb, ← hMV]

end Mathri.Asinh
