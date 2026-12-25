/-
The accurate path of `compoundnf_cr` as straight-line word programs, on the steps of the
correctly rounded binary64 `pow` (`Mathri.Pow.gPLog`, `gPT`, `gPExp`) and the binary32 output
`Mathri.Compoundn.gCmOut`:

* arm (a), `gCmA`: from the word `W` of `X = 1 + x` as `log2` passes it, `Y = |n|` and `E`, the
  reduction and logarithm of `pow`, then `Toff`, `R` and the words `cmFromT2 D (paT D W Y E)`;
* arm (b), `gCmB`: from `a = |x|·2^128` in two words, the sign of `x`, `Y` and `E`:
  `M = ⌊a·H/2^96⌋` with `H` the series of `log2 (1 + w)` (`Mathri.Pow.gHorN`), `S1 = M` or
  `S2 = M` by the sign, then `Toff`, `R` and the words `cmFromT2 D (paToff S1 S2 Y E)`.

Each is a MathriIR expression on the words on top of its context (`cmAccAIR`, `cmAccBIR`).
-/
module

public import Mathri.Compoundn.F32.CR.LinOut
public import Mathri.Compoundn.F32.CR.AccIn
public import Mathri.Pow.F64.CR.LinAcc
public import Mathri.IR.LinInline

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow
open Mathri.Log2 (l64HorOK l64AccRed l64AccRed_bounds l64W l64Hor gRed gRed_spec)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

variable {Γ₀ : List Ty}

private theorem linOK_parts {D : PAccData} (h : paLinOK D = true) :
    (∀ i < 128, D.Rn.getD i 0 < 2 ^ 64 ∧ D.Lam.getD i 0 < 2 ^ 340) ∧ l64HorOK D.C = true ∧
      paHorLinOK D.C = true ∧ (∀ i < 64, D.A0.getD i 0 < 2 ^ 256 ∧ D.A1.getD i 0 < 2 ^ 256) ∧
      paHorELinOK D.E = true := by
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem paToff_lt' {S1 S2 Y E : ℕ} (h : paTAbs S1 S2 Y E < 2 ^ 267) :
    paToff S1 S2 Y E < 2 ^ 268 := by
  unfold paToff; split_ifs <;> omega

/-! ## Arm (a) -/

/-- Arm (a), from the words `xb` of `W`, `yb` of `Y` and `eb` of `E`. -/
def gCmA (D : PAccData) (xb yb eb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "\nAccurate path, arm (a), in integers: W is 1 + x as log2 takes it; reduce it."
    (gRed xb)
  let k ⇐ Gen.noted "log2(1 + x) by pow's accurate logarithm."
    (gPLog D r.1 r.2.1 r.2.2)
  let Tf ⇐
    Gen.noted "\nT: t = n*log2(1 + x) in fixed point, offset to keep it nonnegative (Y = |n|)."
    (gPT k.2.2.1 k.2.2.2 k.1 k.2.1 yb eb)
  let R ⇐ Gen.noted "\n2^t from the tables and series of pow's accurate exponential."
    (gPExp k.2.2.1 D Tf)
  let zr ⇐ Gen.emit (.const 0)
  gCmOut (k.2.2.1, k.2.2.2, zr) R (Tf.getD 8 0)

/-- **Arm (a) as a word program**, under `pow`'s `PPre`. -/
theorem gCmA_spec (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true)
    {xb yb eb Wn Yn En : ℕ} (hW : Wn < 2 ^ 64) (hY : Yn < 2 ^ 64) (hP : PPre D Wn Yn En) :
    Spec ρ₀ (gCmA D xb yb eb)
      (fun vs => Has vs xb (ow Wn) ∧ Has vs yb (ow Yn) ∧ Has vs eb (ow En))
      (fun o vs => Has vs o (ow (cmFromT2 D (paT D Wn Yn En)))) := by
  obtain ⟨hT, hH, hHL, hA, hE⟩ := linOK_parts hL
  obtain ⟨ha, hE12, hbe1, hbe2, hTlt⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds Wn
  unfold gCmA
  refine Spec.start fun vs0 ⟨hx, hy, he⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hW) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gPLog_spec ρ₀ (fun i hi => (hT i hi).1) (fun i hi => (hT i hi).2) hH hHL
      hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← paLog_S] at hk3 hk6
  refine Spec.gen_step (gPT_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (yb := yb) (eb := eb) hY hE12
      hk2 hk5 hbe1 hbe2)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, Limbs.mono hk4 hv,
      hy.mono (by ext_tac), he.mono (by ext_tac), by
      rw [lval_mono hk1 hv, lval_mono hk4 hv, hk3, hk6]; exact hTlt.le⟩)
    fun Tf vs3 e3 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hk1 e3, lval_mono hk4 e3, hk3, hk6, ← paT] at hT3
  set TO := paT D Wn Yn En with hTO
  have hTOlt : TO < 2 ^ 268 := paToff_lt' hTlt
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := k.2.2.1) (fun i hi => (hA i hi).1)
      (fun i hi => (hA i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hT1 hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e4, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  rw [hT3, Nat.mod_eq_of_lt (by omega : TO / 2 ^ (32 * 8) < 2 ^ 32)] at hie
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs5 e5 hzr => ?_
  refine Spec.last (gCmOut_spec ρ₀ (c := (k.2.2.1, k.2.2.2, zr)) (Rv := paExp D TO)
      (IE := TO / 2 ^ 256) (by rw [← hR3]; exact hR4) (by omega))
    (fun vs hv => ⟨⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hzr.mono hv⟩,
      ⟨Limbs.mono hR1 (by ext_tac), hR2, by rw [lval_mono hR1 (by ext_tac), hR3]⟩,
      hie.mono (by ext_tac)⟩)
    fun o vs _ ho => ?_
  exact ho

/-! ## Arm (b) -/

/-- Arm (b), from the words `a0`, `a1` of `a = a0 + 2^64·a1`, `nb` of the sign of `x`, `yb` of
`Y` and `eb` of `E`. -/
def gCmB (D : PAccData) (a0 a1 nb yb eb : ℕ) : Gen ℕ := do
  let mask ⇐
    Gen.noted
      "\nArm (b), tiny |x|: a = |x|*2^128, M = floor(a*H/2^96), H ~ log2(1 + w)/w."
    (Gen.emit (.const 0xffffffff))
  let one ⇐ Gen.emit (.const 1)
  let zr ⇐ Gen.emit (.const 0)
  let l0 ⇐ Gen.emit (.and a0 mask)
  let l1 ⇐ Gen.emit (.shr a0 32)
  let l2 ⇐ Gen.emit (.and a1 mask)
  let l3 ⇐ Gen.emit (.shr a1 32)
  let H ⇐ gHorN mask one nb [l0, l1, l2, l3] D.C
  let aq ⇐ mulLimbs mask [l0, l1, l2, l3] H
  let S1 ⇐
    Gen.noted
      "\nt = n*log2(1 + x) as a difference S1 - S2: M goes to the side given by the sign of x."
    (selLimbs nb (List.replicate 11 zr) (aq.drop 3))
  let S2 ⇐ selLimbs nb (aq.drop 3) (List.replicate 11 zr)
  let Tf ⇐ gPT mask one S1 S2 yb eb
  let R ⇐ Gen.noted "\n2^t, as in arm (a)."
    (gPExp mask D Tf)
  gCmOut (mask, one, zr) R (Tf.getD 8 0)

private theorem lval_rep0 {vs : List (BitVec 64)} {zr : ℕ} (h : (vs.getD zr 0).toNat = 0) :
    ∀ n, lval vs (List.replicate n zr) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, lval_cons, h, lval_rep0 h n]; rfl

/-- **Arm (b) as a word program.** -/
theorem gCmB_spec (ρ₀ : Env Γ₀) {D : PAccData} (hL : paLinOK D = true)
    {a0 a1 nb yb eb A0 A1 Yn En : ℕ} {wneg : Bool} (hA0 : A0 < 2 ^ 64) (hA1 : A1 < 2 ^ 56)
    (hA : A0 + 2 ^ 64 * A1 ≤ 2 ^ 120) (hY : Yn < 2 ^ 64) (hE12 : En < 2 ^ 12)
    (hbe1 : 953 ≤ En % 2048) (hbe2 : En % 2048 ≤ 1086)
    (hTlt : paTAbs (if wneg then 0 else cmM D (A0 + 2 ^ 64 * A1) wneg)
      (if wneg then cmM D (A0 + 2 ^ 64 * A1) wneg else 0) Yn En < 2 ^ 267) :
    Spec ρ₀ (gCmB D a0 a1 nb yb eb)
      (fun vs => Has vs a0 (ow A0) ∧ Has vs a1 (ow A1) ∧ Has vs nb (ow (if wneg then 1 else 0)) ∧
        Has vs yb (ow Yn) ∧ Has vs eb (ow En))
      (fun o vs => Has vs o (ow (cmFromT2 D (paToff
        (if wneg then 0 else cmM D (A0 + 2 ^ 64 * A1) wneg)
        (if wneg then cmM D (A0 + 2 ^ 64 * A1) wneg else 0) Yn En)))) := by
  obtain ⟨-, hH, hHL, hAt, hE⟩ := linOK_parts hL
  set AV := A0 + 2 ^ 64 * A1 with hAV
  unfold gCmB
  refine Spec.start fun vs0 ⟨ha0, ha1, hnb, hy, he⟩ => ?_
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hm => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs2 e2 hone => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs3 e3 hzr => ?_
  refine Spec.emit_step (w := ow (A0 % 2 ^ 32))
    (fun vs hv => by rw [sem_and (ha0.mono (by ext_tac)) (hm.mono (by ext_tac)), ow_and32 hA0])
    fun l0 vs4 e4 hl0 => ?_
  refine Spec.emit_step (w := ow (A0 / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (ha0.mono (by ext_tac)), ow_shr hA0]) fun l1 vs5 e5 hl1 => ?_
  refine Spec.emit_step (w := ow (A1 % 2 ^ 32))
    (fun vs hv => by
      rw [sem_and (ha1.mono (by ext_tac)) (hm.mono (by ext_tac)), ow_and32 (by omega)])
    fun l2 vs6 e6 hl2 => ?_
  refine Spec.emit_step (w := ow (A1 / 2 ^ 32))
    (fun vs hv => by rw [sem_shr (ha1.mono (by ext_tac)), ow_shr (by omega)])
    fun l3 vs7 e7 hl3 => ?_
  have hal : Limbs vs7 [l0, l1, l2, l3] :=
    Limbs.cons.2 ⟨⟨(hl0.mono (by ext_tac)).1, by
        rw [(hl0.mono (by ext_tac)).2, ow_toNat (by omega)]; omega⟩,
      Limbs.cons.2 ⟨⟨(hl1.mono (by ext_tac)).1, by
          rw [(hl1.mono (by ext_tac)).2, ow_toNat (by omega)]; omega⟩,
        Limbs.cons.2 ⟨⟨(hl2.mono (by ext_tac)).1, by
            rw [(hl2.mono (by ext_tac)).2, ow_toNat (by omega)]; omega⟩,
          Limbs.of_has hl3 (by rw [ow_toNat (by omega)]; omega)⟩⟩⟩
  have hav : lval vs7 [l0, l1, l2, l3] = AV := by
    rw [lval_cons, lval_cons, lval_cons, lval_single, (hl0.mono (by ext_tac)).2,
      (hl1.mono (by ext_tac)).2, (hl2.mono (by ext_tac)).2, hl3.2, ow_toNat (by omega),
      ow_toNat (by omega), ow_toNat (by omega), ow_toNat (by omega), hAV]
    omega
  refine Spec.gen_step (gHorN_spec ρ₀ (mask := mask) (one := one) (neg := nb) (nb := wneg)
      [l0, l1, l2, l3] rfl D.C hH hHL)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hnb.mono (by ext_tac),
      Limbs.mono hal hv, by rw [lval_mono hal hv, hav]; exact hA⟩)
    fun H vs8 e8 ⟨hH1, hH2, hH3⟩ => ?_
  rw [lval_mono hal e8, hav] at hH3
  refine Spec.gen_step (mulLimbs_spec ρ₀ (mask := mask) [l0, l1, l2, l3] H (by rw [hH2]; norm_num))
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hal (by ext_tac), Limbs.mono hH1 hv⟩)
    fun aq vs9 e9 ⟨haq1, haq2, haq3⟩ => ?_
  rw [lval_mono hal (by ext_tac), hav, lval_mono hH1 e9, hH3] at haq3
  rw [hH2] at haq2
  set MV := cmM D AV wneg with hMV
  have hMl : Limbs vs9 (aq.drop 3) := Limbs.drop haq1 3
  have hMv : lval vs9 (aq.drop 3) = MV := by rw [lval_drop haq1, haq3]; rfl
  have hMn : (aq.drop 3).length = 11 := by simp [haq2]
  have hzr9 : Limbs vs9 (List.replicate 11 zr) := Mathri.Log2.Limbs.rep (hzr.mono (by ext_tac)) 11
  have hz0 : ∀ vs, Ext vs3 vs → (vs.getD zr 0).toNat = 0 := fun vs hv => by
    rw [(hzr.mono hv).2]; rfl
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := nb) (w := ow (if wneg then 1 else 0))
      (List.replicate 11 zr) (aq.drop 3) (by simp [hMn]))
    (fun vs hv => ⟨hnb.mono (by ext_tac), hzr9.mono hv, Limbs.mono hMl hv⟩)
    fun S1 vs10 e10 ⟨hS11, hS12, hS13⟩ => ?_
  rw [ow_sel (c := if wneg then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep0 (hz0 _ (by ext_tac)), lval_mono hMl (by ext_tac), hMv] at hS13
  refine Spec.gen_step (selLimbs_spec ρ₀ (c := nb) (w := ow (if wneg then 1 else 0))
      (aq.drop 3) (List.replicate 11 zr) (by simp [hMn]))
    (fun vs hv => ⟨hnb.mono (by ext_tac), Limbs.mono hMl (by ext_tac), hzr9.mono (by ext_tac)⟩)
    fun S2 vs11 e11 ⟨hS21, hS22, hS23⟩ => ?_
  rw [ow_sel (c := if wneg then 1 else 0) (by split_ifs <;> norm_num), ite_pos01,
    lval_rep0 (hz0 _ (by ext_tac)), lval_mono hMl (by ext_tac), hMv] at hS23
  rw [List.length_replicate] at hS12
  rw [hMn] at hS22
  have hS1v : lval vs11 S1 = if wneg then 0 else MV := by
    rw [lval_mono hS11 e11, hS13]
  refine Spec.gen_step (gPT_spec ρ₀ (mask := mask) (one := one) (yb := yb) (eb := eb) hY hE12
      hS12 hS22 hbe1 hbe2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hS11 (by ext_tac),
      Limbs.mono hS21 hv, hy.mono (by ext_tac), he.mono (by ext_tac), by
      rw [lval_mono hS11 (by ext_tac), lval_mono hS21 hv, hS13, hS23]; exact hTlt.le⟩)
    fun Tf vs12 e12 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hS11 (by ext_tac), lval_mono hS21 e12, hS13, hS23] at hT3
  set TO := paToff (if wneg then 0 else MV) (if wneg then MV else 0) Yn En with hTO
  have hTOlt : TO < 2 ^ 268 := paToff_lt' hTlt
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := mask) (fun i hi => (hAt i hi).1)
      (fun i hi => (hAt i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hT1 hv⟩)
    fun R vs13 e13 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e13, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  rw [hT3, Nat.mod_eq_of_lt (by omega : TO / 2 ^ (32 * 8) < 2 ^ 32)] at hie
  refine Spec.last (gCmOut_spec ρ₀ (c := (mask, one, zr)) (Rv := paExp D TO)
      (IE := TO / 2 ^ 256) (by rw [← hR3]; exact hR4) (by omega))
    (fun vs hv => ⟨⟨hm.mono (by ext_tac), hone.mono (by ext_tac), hzr.mono (by ext_tac)⟩,
      ⟨Limbs.mono hR1 hv, hR2, by rw [lval_mono hR1 hv, hR3]⟩, hie.mono (by ext_tac)⟩)
    fun o vs _ ho => ?_
  exact ho

/-! ## MathriIR -/

/-- Arm (a) on the input words `inp 0` (`W`), `inp 1` (`Y`) and `inp 2` (`E`). -/
def gCmAX (D : PAccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let yb ⇐ Gen.emit (.inp 1)
  let eb ⇐ Gen.emit (.inp 2)
  gCmA D xb yb eb

/-- Arm (a) as MathriIR, on the three words on top of the context. -/
def cmAccAIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gCmAX D 0).1 (gCmAX D 0).2

/-- **Arm (a) in MathriIR**: on the words `W`, `Y`, `E` on top of the context, under `PPre`. -/
theorem cmAccAIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData}
    (hL : paLinOK D = true) {Γ : List Ty} (ρ : Env Γ) {wx wY wE : BitVec 64}
    (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wY) (h2 : ρ.word 2 = wE)
    (hP : PPre D wx.toNat wY.toNat wE.toNat) :
    (cmAccAIR D Γ).evalP pool ρ = ow (cmFromT2 D (paT D wx.toNat wY.toNat wE.toNat)) := by
  have hS : Spec ρ (gCmAX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (cmFromT2 D (paT D wx.toNat wY.toNat wE.toNat)))) := by
    unfold gCmAX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wY) (fun _ _ => by rw [← h1]; rfl) fun yb vs2 e2 hyb => ?_
    refine Spec.emit_step (w := wE) (fun _ _ => by rw [← h2]; rfl) fun eb vs3 e3 heb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gCmA_spec ρ hL wx.isLt wY.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac), by
        rw [ow']; exact hyb.mono (by ext_tac), by rw [ow']; exact heb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gCmAX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold cmAccAIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2
    (· = ow (cmFromT2 D (paT D wx.toNat wY.toNat wE.toNat))) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

/-- Arm (b) on the input words `inp 0`, `inp 1` (`a`), `inp 2` (the sign), `inp 3` (`Y`) and
`inp 4` (`E`). -/
def gCmBX (D : PAccData) : Gen ℕ := do
  let a0 ⇐ Gen.emit (.inp 0)
  let a1 ⇐ Gen.emit (.inp 1)
  let nb ⇐ Gen.emit (.inp 2)
  let yb ⇐ Gen.emit (.inp 3)
  let eb ⇐ Gen.emit (.inp 4)
  gCmB D a0 a1 nb yb eb

/-- Arm (b) as MathriIR, on the five words on top of the context. -/
def cmAccBIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gCmBX D 0).1 (gCmBX D 0).2

/-- **Arm (b) in MathriIR**: on the words `a0`, `a1`, the sign, `Y`, `E` on top of the context. -/
theorem cmAccBIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : PAccData}
    (hL : paLinOK D = true) {Γ : List Ty} (ρ : Env Γ) {w0 w1 wY wE : BitVec 64} {wneg : Bool}
    (h0 : ρ.word 0 = w0) (h1 : ρ.word 1 = w1) (h2 : ρ.word 2 = ow (if wneg then 1 else 0))
    (h3 : ρ.word 3 = wY) (h4 : ρ.word 4 = wE) (hA1 : w1.toNat < 2 ^ 56)
    (hA : w0.toNat + 2 ^ 64 * w1.toNat ≤ 2 ^ 120) (hE12 : wE.toNat < 2 ^ 12)
    (hbe1 : 953 ≤ wE.toNat % 2048) (hbe2 : wE.toNat % 2048 ≤ 1086)
    (hTlt : paTAbs (if wneg then 0 else cmM D (w0.toNat + 2 ^ 64 * w1.toNat) wneg)
      (if wneg then cmM D (w0.toNat + 2 ^ 64 * w1.toNat) wneg else 0) wY.toNat wE.toNat <
        2 ^ 267) :
    (cmAccBIR D Γ).evalP pool ρ = ow (cmFromT2 D (paToff
      (if wneg then 0 else cmM D (w0.toNat + 2 ^ 64 * w1.toNat) wneg)
      (if wneg then cmM D (w0.toNat + 2 ^ 64 * w1.toNat) wneg else 0) wY.toNat wE.toNat)) := by
  set V := cmFromT2 D (paToff
      (if wneg then 0 else cmM D (w0.toNat + 2 ^ 64 * w1.toNat) wneg)
      (if wneg then cmM D (w0.toNat + 2 ^ 64 * w1.toNat) wneg else 0) wY.toNat wE.toNat) with hV
  have hS : Spec ρ (gCmBX D) (fun vs => vs = []) (fun o vs => Has vs o (ow V)) := by
    unfold gCmBX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := w0) (fun _ _ => by rw [← h0]; rfl) fun a0 vs1 e1 ha0 => ?_
    refine Spec.emit_step (w := w1) (fun _ _ => by rw [← h1]; rfl) fun a1 vs2 e2 ha1 => ?_
    refine Spec.emit_step (w := ow (if wneg then 1 else 0)) (fun _ _ => by rw [← h2]; rfl)
      fun nb vs3 e3 hnb => ?_
    refine Spec.emit_step (w := wY) (fun _ _ => by rw [← h3]; rfl) fun yb vs4 e4 hyb => ?_
    refine Spec.emit_step (w := wE) (fun _ _ => by rw [← h4]; rfl) fun eb vs5 e5 heb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gCmB_spec ρ hL w0.isLt hA1 hA wY.isLt hE12 hbe1 hbe2 hTlt)
      (fun vs hv => ⟨by rw [ow']; exact ha0.mono (by ext_tac), by
        rw [ow']; exact ha1.mono (by ext_tac), hnb.mono (by ext_tac), by
        rw [ow']; exact hyb.mono (by ext_tac), by rw [ow']; exact heb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gCmBX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold cmAccBIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow V) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

end Mathri.Compoundn
