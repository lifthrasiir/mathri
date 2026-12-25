/-
The logarithm of the accurate path of the correctly rounded binary64 `pow` as a straight-line word
program (`gPLog`), proved to compute `S1` and `S2` of `Mathri.Pow.paLog`.

It runs on the reduction and `w` of the binary64 `log2` (`Mathri.Log2.gRed`, `Mathri.Log2.gW`).
Horner's scheme (`gHorN`) runs on 10 limbs: `a·H/2^128` is the full product of the 4 limbs of `a`
and the 10 of `H`, less its 4 low limbs, and both `c + a·H/2^128` and `c - a·H/2^128` are computed,
the sign of `w` picking one. It needs every partial sum below `2^320` (`paHorLinOK`).
`M = ⌊a·q/2^96⌋` is the full product less its 3 low limbs, `Λ[j]` is read from a table of 11 limbs
an entry, and `S1`, `S2` are exact in 11 limbs.
-/
module

public import Mathri.Pow.F64.CR.AccCheck
public import Mathri.Log2.F64.CR.LinKernel

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin Mathri.Exp2 Mathri.Log2

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## What the word program needs of the data -/

/-- Every suffix of the coefficients has its bound below `2^320`. -/
def paHorLinOK : List ℕ → Bool
  | [] => true
  | c :: cs => decide (horB (c :: cs) < 2 ^ 320) && paHorLinOK cs

private theorem paHorLinOK_cons {c : ℕ} {cs : List ℕ} :
    paHorLinOK (c :: cs) = true ↔ horB (c :: cs) < 2 ^ 320 ∧ paHorLinOK cs = true := by
  simp [paHorLinOK]

/-! ## Horner -/

/-- `l64Hor neg A cs` in 10 limbs, from the 4 limbs of `A` and the word of `neg`. -/
def gHorN (mask one neg : ℕ) (a : List ℕ) : List ℕ → Gen (List ℕ)
  | [] => constLimbs 0 10
  | [c] => constLimbs c 10
  | c :: c' :: cs => do
      let h ⇐ gHorN mask one neg a (c' :: cs)
      let m ⇐ mulLimbs mask a h
      let k ⇐ constLimbs c 10
      let s ⇐ addRow mask none k (m.drop 4)
      let t ⇐ subLimbs mask one k (m.drop 4)
      selLimbs neg (s.take 10) (t.take 10)

/-- The value of one step of `gHorN`. -/
private theorem hor_step10 {nb : Bool} {c p Ls Lt : ℕ} (hc : c + p < 2 ^ (32 * 10) ∨ nb = false)
    (hp : nb = false → p ≤ c) (hs : Ls = c + p) (ht : Lt + p = c + 2 ^ (32 * 10)) (hc' : c < 2 ^ (32 * 10)) :
    (if nb = true then Ls % 2 ^ (32 * 10) else Lt % 2 ^ (32 * 10)) =
      if nb = true then c + p else c - p := by
  cases nb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := hp rfl
    rw [show Lt = (c - p) + 2 ^ (32 * 10) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [↓reduceIte]
    rcases hc with hc | hc
    · rw [hs, Nat.mod_eq_of_lt hc]
    · exact absurd hc (by decide)

theorem gHorN_spec (ρ₀ : Env Γ₀) {mask one neg : ℕ} {nb : Bool} (a : List ℕ) (ha4 : a.length = 4) :
    ∀ (cs : List ℕ), l64HorOK cs = true → paHorLinOK cs = true →
      Spec ρ₀ (gHorN mask one neg a cs)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
          Limbs vs a ∧ lval vs a ≤ 2 ^ 120)
        (fun r vs => Limbs vs r ∧ r.length = 10 ∧ lval vs r = l64Hor nb (lval vs a) cs)
  | [], _, _ => by
      unfold gHorN
      refine Spec.conseq (constLimbs_spec ρ₀ 0 10) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3]; rfl⟩
  | [c], _, hl => by
      unfold gHorN
      have hc : c < 2 ^ 320 := by simp only [paHorLinOK, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
      refine Spec.conseq (constLimbs_spec ρ₀ c 10) (fun _ _ => trivial) fun r vs ⟨h1, h2, h3⟩ => ?_
      exact ⟨h1, h2, by rw [h3, l64Hor, Nat.mod_eq_of_lt (a := c) (by norm_num; omega)]⟩
  | c :: c' :: cs, hd, hl => by
      unfold gHorN
      have hd' := hd
      simp only [l64HorOK, Bool.and_eq_true, decide_eq_true_eq] at hd'
      obtain ⟨hB, hd'⟩ := hd'
      obtain ⟨hb, hl'⟩ := paHorLinOK_cons.1 hl
      refine Spec.start fun vs0 ⟨hm, hone, hneg, hzl, hzv⟩ => ?_
      refine Spec.gen_step (gHorN_spec ρ₀ (nb := nb) a ha4 (c' :: cs) hd' hl')
        (fun vs hv => ⟨hm.mono hv, hone.mono hv, hneg.mono hv, Limbs.mono hzl hv, by rwa [lval_mono hzl hv]⟩)
        fun h vs1 e1 ⟨hh1, hh2, hh3⟩ => ?_
      refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) a h (by rw [ha4, hh2]; norm_num))
        (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hzl (by ext_tac), Limbs.mono hh1 hv⟩)
        fun m vs2 e2 ⟨hm1, hm2, hm3⟩ => ?_
      rw [lval_mono hzl (by ext_tac), lval_mono hh1 e2, hh3, lval_mono hzl e1] at hm3
      rw [ha4, hh2] at hm2
      have hpl : Limbs vs2 (m.drop 4) := Limbs.drop hm1 4
      have hpv : lval vs2 (m.drop 4) = a64Mul (lval vs0 a) (l64Hor nb (lval vs0 a) (c' :: cs)) := by
        rw [lval_drop hm1, hm3]; rfl
      have hpn : (m.drop 4).length = 10 := by simp [hm2]
      refine Spec.gen_step (constLimbs_spec ρ₀ c 10) (fun _ _ => trivial)
        fun k vs3 e3 ⟨hk1, hk2, hk3⟩ => ?_
      have hc : c < 2 ^ (32 * 10) := by simp only [horB] at hb; norm_num; omega
      rw [Nat.mod_eq_of_lt hc] at hk3
      refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) k (m.drop 4)
          (by rw [hk2, hpn]))
        (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hk1 hv, Limbs.mono hpl (by ext_tac)⟩)
        fun s vs4 e4 ⟨hs1, hs2, hs3⟩ => ?_
      rw [lval_mono hk1 e4, hk3, lval_mono hpl (by ext_tac), hpv,
        show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hs3
      refine Spec.gen_step (subLimbs_spec ρ₀ (mask := mask) (one := one) k (m.drop 4) (by rw [hk2, hpn]))
        (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hk1 (by ext_tac),
          Limbs.mono hpl (by ext_tac)⟩)
        fun t vs5 e5 ⟨ht1, ht2, ht3⟩ => ?_
      rw [lval_mono hk1 (by ext_tac), hk3, lval_mono hpl (by ext_tac), hpv, hk2] at ht3
      refine Spec.last (selLimbs_spec ρ₀ (c := neg) (w := ow (if nb then 1 else 0)) (s.take 10) (t.take 10)
        (by simp [hs2, ht2, hk2]))
        (fun vs hv => ⟨hneg.mono (by ext_tac), Limbs.mono (Limbs.take hs1 10) (by ext_tac),
          Limbs.mono (Limbs.take ht1 10) hv⟩)
        fun r vs hv ⟨hr1, hr2, hr3⟩ => ?_
      refine ⟨hr1, by simp [hr2, hs2, hk2], ?_⟩
      set A := lval vs0 a with hA
      set H := l64Hor nb A (c' :: cs) with hH
      have hHb : H ≤ horB (c' :: cs) := l64Hor_le hzv _ hd'
      have hp := a64Mul_le256 H hzv
      rw [hr3, lval_mono (Limbs.take hs1 10) (by ext_tac), lval_take hs1,
        lval_mono (Limbs.take ht1 10) (by ext_tac), lval_take ht1,
        ow_sel (c := if nb then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
        lval_mono hzl (show Ext vs0 vs by ext_tac)]
      rw [hor_step10 (c := c) (p := a64Mul A H) (Lt := lval vs5 t)
        (by simp only [horB] at hb; norm_num; omega) (fun _ => by omega) hs3 ht3 hc]
      cases nb <;> rfl

/-! ## The logarithm -/

/-- `S1` and `S2` of `paLog`, from the outputs of the reduction. -/
def paS (D : PAccData) (K j Zv : ℕ) : ℕ × ℕ :=
  let aw := l64W (Zv * D.Rn.getD j 0)
  let M := aw.1 * l64Hor aw.2 aw.1 D.C / 2 ^ 96
  (K * 2 ^ 320 + D.Lam.getD j 0 + (if aw.2 then 0 else M), 2049 * 2 ^ 320 + (if aw.2 then M else 0))

theorem paLog_S (D : PAccData) (W : ℕ) :
    paLog D W = paS D (l64AccRed W).1 (l64AccRed W).2.1 (l64AccRed W).2.2 := rfl

private theorem lval_rep' {vs : List (BitVec 64)} {zr : ℕ} (h : (vs.getD zr 0).toNat = 0) :
    ∀ n, lval vs (List.replicate n zr) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, lval_cons, h, lval_rep' h n]; rfl

private theorem bnd_Mp {A H : ℕ} (ha : A ≤ 2 ^ 120) (hH : H < 2 ^ 320) : A * H / 2 ^ 96 < 2 ^ 344 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc A * H ≤ 2 ^ 120 * H := Nat.mul_le_mul_right _ ha
    _ < 2 ^ 120 * 2 ^ 320 := Nat.mul_lt_mul_of_pos_left hH (by positivity)
    _ = 2 ^ 344 * 2 ^ 96 := by norm_num

private theorem bnd_sumP {L K M : ℕ} (hL : L < 2 ^ 340) (hK : K < 2 ^ 13) (hM : M < 2 ^ 344) :
    L + K * 2 ^ 320 + M < 2 ^ (32 * 11) := by
  have : K * 2 ^ 320 < 2 ^ 13 * 2 ^ 320 := Nat.mul_lt_mul_of_pos_right hK (by positivity)
  calc L + K * 2 ^ 320 + M < 2 ^ 340 + 2 ^ 13 * 2 ^ 320 + 2 ^ 344 :=
        Nat.add_lt_add (Nat.add_lt_add hL this) hM
    _ ≤ 2 ^ (32 * 11) := by norm_num

private theorem bnd_S2P {M : ℕ} (hM : M < 2 ^ 344) : 2049 * 2 ^ 320 + M < 2 ^ (32 * 11) := by
  calc 2049 * 2 ^ 320 + M < 2049 * 2 ^ 320 + 2 ^ 344 := Nat.add_lt_add_left hM _
    _ ≤ 2 ^ (32 * 11) := by norm_num

/-- `S1` and `S2` of `paLog` from the words of `k + 2048`, `j` and `Z`, each in 11 limbs, with
`hor mask one neg a` a program of Horner's scheme on `D.C` (`gHorN`, or one that calls a C function
per step). -/
def gPLogG (hor : ℕ → ℕ → ℕ → List ℕ → Gen (List ℕ)) (D : PAccData) (Kw j Z : ℕ) :
    Gen (List ℕ × List ℕ × ℕ × ℕ) := do
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let one ⇐ Gen.emit (.const 1)
  let w ⇐ Gen.noted "\nReduced argument: w = z R[j] - 1; w.1 holds |w| * 2^128," <|
      Gen.noted "w.2 is 1 where w < 0" <|
      gW mask one D.Rn j Z
  let H ⇐ Gen.noted "\nSeries: H ~ (log2(1 + w) / w) * 2^288, by Horner's scheme on 10 limbs;" <|
      Gen.noted "the sign of w selects add or subtract at each step" <|
      hor mask one w.2 w.1
  let aq ⇐ Gen.noted "M = |log2(1 + w)| * 2^320: the product |w| H without its 3 low limbs" <|
      mulLimbs mask w.1 H
  let c11 ⇐ Gen.noted "\nTable: L = (1 - log2(R[j])) * 2^320, 11 limbs per entry" <|
      Gen.emit (.const (ow 11))
  let b ⇐ Gen.emit (.mul j c11)
  let L ⇐ tabLimbs "" (limbTab D.Lam 11 2048) b 0 11
  let zr ⇐ Gen.noted "X = (k + 2048) * 2^320 + L" <| Gen.emit (.const 0)
  let X ⇐ addRow mask none L (List.replicate 10 zr ++ [Kw])
  let Mp ⇐ Gen.noted "M goes to S1 where w >= 0 and to S2 where w < 0, so both stay nonnegative" <|
      selLimbs w.2 (List.replicate 11 zr) (aq.drop 3)
  let Mn ⇐ selLimbs w.2 (aq.drop 3) (List.replicate 11 zr)
  let S1 ⇐ addRow mask none (X.take 11) Mp
  let C ⇐ Gen.noted "S1 - S2 = (k + 2048 - 2049) * 2^320 + L +- M = log2(x) * 2^320" <|
      constLimbs (2049 * 2 ^ 320) 11
  let S2 ⇐ addRow mask none C Mn
  return (S1.take 11, S2.take 11, mask, one)

/-- **The logarithm as a word program**, for any program of Horner's scheme. -/
theorem gPLogG_spec (ρ₀ : Env Γ₀) {hor : ℕ → ℕ → ℕ → List ℕ → Gen (List ℕ)} {D : PAccData}
    (hhor : ∀ (mask one neg : ℕ) (nb : Bool) (a : List ℕ), a.length = 4 →
      Spec ρ₀ (hor mask one neg a)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Has vs neg (ow (if nb then 1 else 0)) ∧
          Limbs vs a ∧ lval vs a ≤ 2 ^ 120)
        (fun r vs => Limbs vs r ∧ r.length = 10 ∧ lval vs r = l64Hor nb (lval vs a) D.C))
    (hRn : ∀ i < 128, D.Rn.getD i 0 < 2 ^ 64) (hLam : ∀ i < 128, D.Lam.getD i 0 < 2 ^ 340)
    {Kw j Z Kv J Zv : ℕ} (hK : Kv < 2 ^ 13) (hJ : J < 128) (hZv : Zv < 2 ^ 54)
    (ha : (l64W (Zv * D.Rn.getD J 0)).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gPLogG hor D Kw j Z) (fun vs => Has vs Kw (ow Kv) ∧ Has vs j (ow J) ∧ Has vs Z (ow Zv))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 11 ∧ lval vs o.1 = (paS D Kv J Zv).1 ∧
        Limbs vs o.2.1 ∧ o.2.1.length = 11 ∧ lval vs o.2.1 = (paS D Kv J Zv).2 ∧
        Has vs o.2.2.1 0xffffffff ∧ Has vs o.2.2.2 1) := by
  have hLamJ := hLam J hJ
  unfold gPLogG
  refine Spec.start fun vs0 ⟨hKw, hj, hZ⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs2 e2 hone => ?_
  refine Spec.gen_step (gW_spec ρ₀ (mask := mask) (one := one) (Rn := D.Rn) hJ hZv (hRn J hJ) ha)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono hv, hj.mono (by ext_tac), hZ.mono (by ext_tac)⟩)
    fun w vs3 e3 ⟨ha1, ha2, ha3, hneg⟩ => ?_
  set aw := l64W (Zv * D.Rn.getD J 0) with haw
  refine Spec.gen_step (hhor mask one w.2 aw.2 w.1 ha2)
    (fun vs hv => ⟨hmask.mono (by ext_tac), hone.mono (by ext_tac), hneg.mono hv, Limbs.mono ha1 hv,
      by rw [lval_mono ha1 hv, ha3]; exact ha⟩)
    fun H vs4 e4 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono ha1 e4, ha3] at hH3
  set HV := l64Hor aw.2 aw.1 D.C with hHV
  have hHb : HV < 2 ^ 320 := by
    have := lval_lt hH1; rw [hH2, hH3] at this; exact this
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) w.1 H (by rw [ha2, hH2]; norm_num))
    (fun vs hv => ⟨hmask.mono (by ext_tac), Limbs.mono ha1 (by ext_tac), Limbs.mono hH1 hv⟩)
    fun aq vs5 e5 ⟨haq1, haq2, haq3⟩ => ?_
  rw [lval_mono ha1 (by ext_tac), ha3, lval_mono hH1 e5, hH3] at haq3
  rw [ha2, hH2] at haq2
  set MV := aw.1 * HV / 2 ^ 96 with hMV
  have hMl : Limbs vs5 (aq.drop 3) := Limbs.drop haq1 3
  have hMv : lval vs5 (aq.drop 3) = MV := by rw [lval_drop haq1, haq3]
  have hMn : (aq.drop 3).length = 11 := by simp [haq2]
  have hMlt' : MV < 2 ^ 344 := bnd_Mp ha hHb
  have hMlt : MV < 2 ^ (32 * 11) := lt_of_lt_of_le hMlt' (by norm_num)
  refine Spec.emit_step (w := ow 11) (fun _ _ => rfl) fun c11 vs7 e7 hc11 => ?_
  refine Spec.emit_step (w := ow (J * 11))
    (fun vs hv => by rw [sem_mul (hj.mono (by ext_tac)) (hc11.mono (by ext_tac)), ow_mul])
    fun b vs8 e8 hb => ?_
  have vb : (ow (J * 11)).toNat = 11 * J := by rw [ow_toNat (by omega)]; ring
  refine Spec.gen_step (tabLimbs_spec ρ₀ (ws := limbTab D.Lam 11 2048) (base := b) (b := ow (J * 11))
    (limbTab_lt D.Lam 11 2048) 0 11 (by rw [vb, limbTab_length]; omega) (by rw [limbTab_length]; norm_num))
    (fun vs hv => hb.mono hv) fun L vs9 e9 ⟨hL1, hL2, hL3⟩ => ?_
  rw [vb, Nat.add_zero, limbTab_val _ hJ (by norm_num),
    Nat.mod_eq_of_lt (lt_of_lt_of_le hLamJ (by norm_num))] at hL3
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs10 e10 hzr => ?_
  have hz0 : ∀ vs, Ext vs10 vs → (vs.getD zr 0).toNat = 0 := fun vs hv => by rw [(hzr.mono hv).2]; rfl
  have hKl : Limbs vs10 (List.replicate 10 zr ++ [Kw]) :=
    Limbs.append (Limbs.rep hzr 10) (Limbs.of_has (hKw.mono (by ext_tac)) (by rw [ow_toNat (by omega)]; omega))
  have vK : lval vs10 (List.replicate 10 zr ++ [Kw]) = Kv * 2 ^ 320 := by
    rw [lval_append, lval_rep' (hz0 _ (Ext.refl _)), lval_single, (hKw.mono (by ext_tac)).2, ow_toNat (by omega)]
    simp; ring
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) L (List.replicate 10 zr ++ [Kw])
      (by simp [hL2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hL1 (by ext_tac), Limbs.mono hKl hv⟩)
    fun X vs11 e11 ⟨hX1, hX2, hX3⟩ => ?_
  rw [lval_mono hL1 (by ext_tac), hL3, lval_mono hKl e11, vK, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.add_zero] at hX3
  have hXlt : D.Lam.getD J 0 + Kv * 2 ^ 320 < 2 ^ (32 * 11) := by
    have := bnd_sumP hLamJ hK (M := 0) (by positivity)
    rw [Nat.add_zero] at this; exact this
  have hzr11 : Limbs vs11 (List.replicate 11 zr) := Limbs.rep (hzr.mono (by ext_tac)) 11
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := w.2) (w := ow (if aw.2 then 1 else 0)) (List.replicate 11 zr)
      (aq.drop 3) (by simp [hMn]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), hzr11.mono hv, Limbs.mono hMl (by ext_tac)⟩)
    fun Mp vs12 e12 ⟨hMp1, hMp2, hMp3⟩ => ?_
  rw [ow_sel (c := if aw.2 then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep' (hz0 _ (by ext_tac)), lval_mono hMl (by ext_tac), hMv] at hMp3
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := w.2) (w := ow (if aw.2 then 1 else 0)) (aq.drop 3)
      (List.replicate 11 zr) (by simp [hMn]))
    (fun vs hv => ⟨hneg.mono (by ext_tac), Limbs.mono hMl (by ext_tac), hzr11.mono (by ext_tac)⟩)
    fun Mn vs13 e13 ⟨hMn1, hMn2, hMn3⟩ => ?_
  rw [ow_sel (c := if aw.2 then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep' (hz0 _ (by ext_tac)), lval_mono hMl (by ext_tac), hMv] at hMn3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) (X.take 11) Mp
      (by simp [hX2, hL2, hMp2]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono (Limbs.take hX1 11) (by ext_tac),
      Limbs.mono hMp1 (by ext_tac)⟩)
    fun S1 vs14 e14 ⟨hS11, hS12, hS13⟩ => ?_
  rw [lval_mono (Limbs.take hX1 11) (by ext_tac), lval_take hX1, hX3, Nat.mod_eq_of_lt hXlt,
    lval_mono hMp1 (by ext_tac), hMp3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hS13
  refine Spec.gen_step (constLimbs_spec ρ₀ (2049 * 2 ^ 320) 11) (fun _ _ => trivial)
    fun C vs15 e15 ⟨hC1, hC2, hC3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hC3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C := 0) (by decide) C Mn (by rw [hC2, hMn2]; simp [hMn]))
    (fun vs hv => ⟨hmask.mono (by ext_tac), rfl, Limbs.mono hC1 hv, Limbs.mono hMn1 (by ext_tac)⟩)
    fun S2 vs16 e16 ⟨hS21, hS22, hS23⟩ => ?_
  rw [lval_mono hC1 e16, hC3, lval_mono hMn1 (by ext_tac), hMn3, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.add_zero] at hS23
  refine Spec.ret fun vs hv => ?_
  have hS1lt : lval vs14 S1 < 2 ^ (32 * 11) := by
    rw [hS13]; split_ifs
    · exact bnd_sumP hLamJ hK (M := 0) (by positivity)
    · exact bnd_sumP hLamJ hK hMlt'
  have hS2lt : lval vs16 S2 < 2 ^ (32 * 11) := by
    rw [hS23]; split_ifs
    · exact bnd_S2P hMlt'
    · exact bnd_S2P (M := 0) (by positivity)
  refine ⟨Limbs.mono (Limbs.take hS11 11) (by ext_tac), by simp [hS12, hX2, hL2], ?_,
    Limbs.mono (Limbs.take hS21 11) hv, by simp [hS22, hC2], ?_, hmask.mono (by ext_tac), hone.mono (by ext_tac)⟩
  · rw [lval_mono (Limbs.take hS11 11) (by ext_tac), lval_take hS11, Nat.mod_eq_of_lt hS1lt, hS13]
    simp only [paS, ← haw, ← hHV, ← hMV]
    split_ifs <;> ring
  · rw [lval_mono (Limbs.take hS21 11) hv, lval_take hS21, Nat.mod_eq_of_lt hS2lt, hS23]
    simp only [paS, ← haw, ← hHV, ← hMV]

/-- `S1` and `S2` of `paLog` from the words of `k + 2048`, `j` and `Z`, each in 11 limbs. -/
def gPLog (D : PAccData) (Kw j Z : ℕ) : Gen (List ℕ × List ℕ × ℕ × ℕ) :=
  gPLogG (fun mask one neg a => gHorN mask one neg a D.C) D Kw j Z

/-- **The logarithm as a word program.** -/
theorem gPLog_spec (ρ₀ : Env Γ₀) {D : PAccData} (hRn : ∀ i < 128, D.Rn.getD i 0 < 2 ^ 64)
    (hLam : ∀ i < 128, D.Lam.getD i 0 < 2 ^ 340) (hH : l64HorOK D.C = true) (hHL : paHorLinOK D.C = true)
    {Kw j Z Kv J Zv : ℕ} (hK : Kv < 2 ^ 13) (hJ : J < 128) (hZv : Zv < 2 ^ 54)
    (ha : (l64W (Zv * D.Rn.getD J 0)).1 ≤ 2 ^ 120) :
    Spec ρ₀ (gPLog D Kw j Z) (fun vs => Has vs Kw (ow Kv) ∧ Has vs j (ow J) ∧ Has vs Z (ow Zv))
      (fun o vs => Limbs vs o.1 ∧ o.1.length = 11 ∧ lval vs o.1 = (paS D Kv J Zv).1 ∧
        Limbs vs o.2.1 ∧ o.2.1.length = 11 ∧ lval vs o.2.1 = (paS D Kv J Zv).2 ∧
        Has vs o.2.2.1 0xffffffff ∧ Has vs o.2.2.2 1) :=
  gPLogG_spec ρ₀ (fun _ _ _ _ a ha4 => gHorN_spec ρ₀ a ha4 D.C hH hHL) hRn hLam hK hJ hZv ha

end Mathri.Pow
