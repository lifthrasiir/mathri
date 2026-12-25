/-
The accurate paths of `compoundn_cr` and `compoundn_in` as straight-line word programs (`gCn`,
`gCnIn`) on the words `x`, `X`, `T`, `qw` and `n`, and their MathriIR (`cnAccIR`, `cnAccInIR`),
printed as `compoundn_accurate_word` and `compoundn_accurate_in_word`: `gCnLog`, then `pow`'s
`gPT` (on `Y = |n|`, `E = 1075` or `3123`), `gPExp`, and `gPOutU` (`gPOutIn`).
-/
module

public import Mathri.Compoundn.F64.CR.LinLog
public import Mathri.Compoundn.F64.CR.Acc
public import Mathri.Pow.F64.CR.LinOutU
public import Mathri.Pow.F64.IN.LinOut
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.Rootn (rtN)

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `|n|` and `E` from the word `n`. -/
def gCnYE (nb : ℕ) : Gen (ℕ × ℕ) := do
  let zr ⇐ Gen.noted "Y = |n| as an unsigned word; E = 1075, or 3123 = 1075 + 2048 for n < 0."
      (Gen.emit (.const 0))
  let cH ⇐ Gen.emit (.const 0x7fffffffffffffff)
  let ng ⇐ Gen.emit (.ltu cH nb)
  let mn ⇐ Gen.emit (.sub zr nb)
  let N ⇐ Gen.emit (.sel ng mn nb)
  let c3123 ⇐ Gen.emit (.const (ow 3123))
  let c1075 ⇐ Gen.emit (.const (ow 1075))
  let E ⇐ Gen.emit (.sel ng c3123 c1075)
  return (N, E)

/-- The accurate path of `compoundn_cr`. -/
def gCn (D : PAccData) (xb Xb Tb qb nb : ℕ) : Gen ℕ := do
  let k ⇐ gCnLog D xb Xb Tb qb
  let ye ⇐ gCnYE nb
  let Tf ⇐ Gen.noted "\nT = 2048 + n*log2(1 + x), scaled by 2^256, as pow forms it."
      (gPT k.2.2.1 k.2.2.2 k.1 k.2.1 ye.1 ye.2)
  let R ⇐ Gen.noted "\nR: the fraction of 2^T; its integer part is the top limb of T."
      (gPExp k.2.2.1 D Tf)
  gPOutU k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

/-- The accurate path of `compoundn_in`. -/
def gCnIn (D : PAccData) (xb Xb Tb qb nb : ℕ) : Gen ℕ := do
  let k ⇐ gCnLog D xb Xb Tb qb
  let ye ⇐ gCnYE nb
  let Tf ⇐ Gen.noted "\nT = 2048 + n*log2(1 + x), scaled by 2^256, as pow forms it."
      (gPT k.2.2.1 k.2.2.2 k.1 k.2.1 ye.1 ye.2)
  let R ⇐ Gen.noted "\nR: the fraction of 2^T; its integer part is the top limb of T."
      (gPExp k.2.2.1 D Tf)
  gPOutIn k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

/-! ## The specifications -/

private theorem cnYE_spec (ρ₀ : Env Γ₀) {nb nv : ℕ} (hn : nv < 2 ^ 64) (hn0 : nv ≠ 0) :
    Spec ρ₀ (gCnYE nb) (fun vs => Has vs nb (ow nv))
      (fun o vs => Has vs o.1 (ow (rtN nv)) ∧ Has vs o.2 (ow (cnE nv))) := by
  unfold gCnYE
  refine Spec.start fun vs0 h => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs1 e1 hzr => ?_
  refine Spec.emit_step (w := 0x7fffffffffffffff) (fun _ _ => rfl) fun cH vs2 e2 hcH => ?_
  refine Spec.emit_step (w := ow (if 2 ^ 63 ≤ nv then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hcH.mono hv) (h.mono (by ext_tac)), ow_toNat hn,
        show (0x7fffffffffffffff : BitVec 64).toNat = 2 ^ 63 - 1 from rfl]
      by_cases hc : 2 ^ 63 ≤ nv
      · rw [ite_eq_left (show 2 ^ 63 - 1 < nv by omega), ite_eq_left hc]; rfl
      · rw [ite_eq_right (show ¬ 2 ^ 63 - 1 < nv by omega), ite_eq_right hc]; rfl)
    fun ng vs3 e3 hng => ?_
  refine Spec.emit_step (w := ow (2 ^ 64 - nv))
    (fun vs hv => by
      rw [sem_sub (hzr.mono (by ext_tac)) (h.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_sub, ow_toNat hn, ow_toNat (by omega),
        show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt (by omega)])
    fun mn vs4 e4 hmn => ?_
  refine Spec.emit_step (w := ow (rtN nv))
    (fun vs hv => by
      rw [sem_sel (hng.mono (by ext_tac)) (hmn.mono hv) (h.mono (by ext_tac)),
        ow_sel (by split_ifs <;> norm_num), ite_pos01]
      unfold Mathri.Rootn.rtN
      split_ifs <;> rfl)
    fun N vs5 e5 hN => ?_
  refine Spec.emit_step (w := ow 3123) (fun _ _ => rfl) fun c1 vs6 e6 h1 => ?_
  refine Spec.emit_step (w := ow 1075) (fun _ _ => rfl) fun c2 vs7 e7 h2 => ?_
  refine Spec.emit_step (w := ow (cnE nv))
    (fun vs hv => by
      rw [sem_sel (hng.mono (by ext_tac)) (h1.mono (by ext_tac)) (h2.mono hv),
        ow_sel (by split_ifs <;> norm_num), ite_pos01]
      unfold cnE
      split_ifs <;> rfl)
    fun E vs8 e8 hE => ?_
  exact Spec.ret fun vs hv => ⟨hN.mono (by ext_tac), hE.mono hv⟩

/-- What `pow`'s steps need of `(S1, S2)`: `T < 2^267`. -/
private theorem cn_TAbs {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} {n : BitVec 64} (hp : CnPre x n) {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    paTAbs (cnLog D (ExecFloat.Binary.toNatBits x) Xw Tw qw).1
      (cnLog D (ExecFloat.Binary.toNatBits x) Xw Tw qw).2 (rtN n.toNat) (cnE n.toNat) <
        2 ^ 267 := by
  obtain ⟨hx, h1, h2, hn0, hnl⟩ := hp
  have hN : rtN n.toNat ≤ 2 ^ 63 := by
    have := n.isLt
    unfold Mathri.Rootn.rtN
    split_ifs <;> omega
  have hNL : (rtN n.toNat : ℝ) * |Real.logb 2 (1 + val x)| ≤ 1100 := by
    rw [Mathri.Rootn.rt_toInt hn0, abs_mul, abs_mul, Nat.abs_cast] at hnl
    have e : |(if 2 ^ 63 ≤ n.toNat then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rwa [e, one_mul] at hnl
  have hS := cnLog_err hI hDL hD hRn hx h1 h2 hw hN hNL
  have hT := (cnToff_err (nneg := decide (2 ^ 63 ≤ n.toNat)) hN hNL hS).2
  have eE : (if decide (2 ^ 63 ≤ n.toNat) then 3123 else 1075) = cnE n.toNat := by
    unfold cnE
    by_cases h : 2 ^ 63 ≤ n.toNat
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]
  rwa [eE] at hT

/-- The steps both accurate paths share: `R` and the exponent limb of `Toff`. -/
private theorem cnCore_spec (ρ₀ : Env Γ₀) {D : PAccData} (hD : PAccOK D) (hL : paLinOK D = true)
    {xb Xb Tb qb nb : ℕ} {x : Binary64} {Xw Tw qw : ℕ} {n : BitVec 64} (hp : CnPre x n)
    (hw : CnWords x Xw Tw qw) (hqw : qw < 2 ^ 64)
    (hP : (l64W ((l64AccRed Xw).2.2 * D.Rn.getD (l64AccRed Xw).2.1 0)).1 ≤ 2 ^ 120)
    (hT : paTAbs (cnLog D (ExecFloat.Binary.toNatBits x) Xw Tw qw).1
      (cnLog D (ExecFloat.Binary.toNatBits x) Xw Tw qw).2 (rtN n.toNat) (cnE n.toNat) < 2 ^ 267)
    (out : ℕ → ℕ → List ℕ → ℕ → Gen ℕ) (word : ℕ → ℕ → ℕ)
    (hout : ∀ {mask one ie IE : ℕ} {R : List ℕ}, R.length = 9 → IE < 2 ^ 12 →
      Spec ρ₀ (out mask one R ie)
        (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ lval vs R < 7 * 2 ^ 256 ∧
          Has vs ie (ow IE))
        (fun o vs => Has vs o (ow (word (lval vs R) IE)))) :
    Spec ρ₀ (do
        let k ⇐ gCnLog D xb Xb Tb qb
        let ye ⇐ gCnYE nb
        let Tf ⇐ Gen.noted "\nT = 2048 + n*log2(1 + x), scaled by 2^256, as pow forms it."
            (gPT k.2.2.1 k.2.2.2 k.1 k.2.1 ye.1 ye.2)
        let R ⇐ Gen.noted "\nR: the fraction of 2^T; its integer part is the top limb of T."
            (gPExp k.2.2.1 D Tf)
        out k.2.2.1 k.2.2.2 R (Tf.getD 8 0))
      (fun vs => Has vs xb (ow (ExecFloat.Binary.toNatBits x)) ∧ Has vs Xb (ow Xw) ∧
        Has vs Tb (ow Tw) ∧ Has vs qb (ow qw) ∧ Has vs nb (ow n.toNat))
      (fun o vs => Has vs o (ow (word
        (paExp D (cnT D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat))
        (cnT D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat / 2 ^ 256)))) := by
  have hL' := hL
  simp only [paLinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hL'
  have hA := hL'.1.2
  have hE := hL'.2
  have hx := hp.1
  have h1 := hp.2.1
  have h2 := hp.2.2.1
  have hn0 := hp.2.2.2.1
  have hn64 : n.toNat < 2 ^ 64 := n.isLt
  have hnn : n.toNat ≠ 0 := fun h => hn0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hNlt : rtN n.toNat < 2 ^ 64 := by
    unfold Mathri.Rootn.rtN
    split_ifs <;> omega
  have hEv : cnE n.toNat < 2 ^ 12 ∧ 953 ≤ cnE n.toNat % 2048 ∧ cnE n.toNat % 2048 ≤ 1086 := by
    unfold cnE; split_ifs <;> norm_num
  refine Spec.start fun vs0 ⟨hhx, hhX, hhT, hhq, hhn⟩ => ?_
  refine Spec.gen_step (gCnLog_spec ρ₀ (D := D) hD hL (x := x) rfl hx h1 h2 hw hqw hP)
    (fun vs hv => ⟨hhx.mono hv, hhX.mono hv, hhT.mono hv, hhq.mono hv⟩)
    fun k vs1 e1 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  refine Spec.gen_step (cnYE_spec ρ₀ hn64 hnn) (fun vs hv => hhn.mono (by ext_tac))
    fun ye vs2 e2 ⟨hy1, hy2⟩ => ?_
  refine Spec.gen_step (gPT_spec ρ₀ (mask := k.2.2.1) (one := k.2.2.2) (yb := ye.1) (eb := ye.2)
      hNlt hEv.1 hk2 hk5 hEv.2.1 hEv.2.2)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hk1 (by ext_tac),
      Limbs.mono hk4 (by ext_tac), hy1.mono hv, hy2.mono hv, by
      rw [lval_mono hk1 (show Ext vs1 vs by ext_tac), lval_mono hk4 (show Ext vs1 vs by ext_tac),
        hk3, hk6]
      exact hT.le⟩)
    fun Tf vs3 e3 ⟨hT1, hT2, hT3⟩ => ?_
  rw [lval_mono hk1 (show Ext vs1 vs3 by ext_tac), lval_mono hk4 (show Ext vs1 vs3 by ext_tac),
    hk3, hk6, ← cnT] at hT3
  set TO := cnT D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat with hTO
  have hTOlt : TO < 2 ^ 268 := by
    have key : ∀ a : ℕ, a < 2 ^ 267 → 2048 * 2 ^ 256 + a < 2 ^ 268 := fun a ha =>
      lt_of_lt_of_le (Nat.add_lt_add_left ha _) (by norm_num)
    rw [hTO]; unfold cnT paToff
    split_ifs
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
    · exact key _ hT
  refine Spec.gen_step (gPExp_spec ρ₀ (mask := k.2.2.1) (fun i hi => (hA i hi).1)
      (fun i hi => (hA i hi).2) hE hT2)
    (fun vs hv => ⟨hm.mono (by ext_tac), Limbs.mono hT1 hv⟩)
    fun R vs4 e4 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hT1 e4, hT3] at hR3
  have hie := limb_has hT1 (k := 8) (by omega)
  have hdiv : TO / 2 ^ (32 * 8) < 2 ^ 12 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num)), ← pow_add]
    exact lt_of_lt_of_le hTOlt (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  rw [hT3, Nat.mod_eq_of_lt (lt_of_lt_of_le hdiv
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)))] at hie
  refine Spec.last (hout (mask := k.2.2.1) (one := k.2.2.2) (IE := TO / 2 ^ 256) hR2 hdiv)
    (fun vs hv => ⟨hm.mono (by ext_tac), hone.mono (by ext_tac), Limbs.mono hR1 hv,
      by rw [lval_mono hR1 hv]; exact hR4, hie.mono (by ext_tac)⟩)
    fun o vs hv ho => ?_
  rw [lval_mono hR1 hv, hR3] at ho
  exact ho

/-- The inputs `inp 0` (`x`), `inp 1` (`X`), `inp 2` (`T`), `inp 3` (`qw`), `inp 4` (`n`). -/
def gCnX (D : PAccData) (inw : Bool) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let Xb ⇐ Gen.emit (.inp 1)
  let Tb ⇐ Gen.emit (.inp 2)
  let qb ⇐ Gen.emit (.inp 3)
  let nb ⇐ Gen.emit (.inp 4)
  if inw then gCnIn D xb Xb Tb qb nb else gCn D xb Xb Tb qb nb

/-- The accurate path of `compoundn_cr` as MathriIR, on the five words on top of the context. -/
def cnAccIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gCnX D false 0).1 (gCnX D false 0).2

/-- The accurate path of `compoundn_in` as MathriIR. -/
def cnAccInIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gCnX D true 0).1 (gCnX D true 0).2

/-- The two paths' MathriIR, from the specification of the word program. -/
private theorem cnIR_eval (pool : ℕ → Binary32) (D : PAccData) (inw : Bool) {Γ : List Ty}
    (ρ : Env Γ) {v : ℕ}
    (hS : Spec ρ (gCnX D inw) (fun vs => vs = []) (fun o vs => Has vs o (ow v))) :
    (Lin.compile (fun _ e => e) Γ (gCnX D inw 0).1 (gCnX D inw 0).2).evalP pool ρ = ow v := by
  generalize hG : gCnX D inw 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow v) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

private theorem cnX_spec {Γ : List Ty} (ρ : Env Γ) {D : PAccData} (inw : Bool)
    {x n wX wT wq : BitVec 64}
    {v : ℕ} (h0 : ρ.word 0 = x) (h1 : ρ.word 1 = wX) (h2 : ρ.word 2 = wT) (h3 : ρ.word 3 = wq)
    (h4 : ρ.word 4 = n)
    (hS : ∀ xb Xb Tb qb nb : ℕ, Spec ρ (if inw then gCnIn D xb Xb Tb qb nb
        else gCn D xb Xb Tb qb nb)
      (fun vs => Has vs xb (ow x.toNat) ∧ Has vs Xb (ow wX.toNat) ∧ Has vs Tb (ow wT.toNat) ∧
        Has vs qb (ow wq.toNat) ∧ Has vs nb (ow n.toNat))
      (fun o vs => Has vs o (ow v))) :
    Spec ρ (gCnX D inw) (fun vs => vs = []) (fun o vs => Has vs o (ow v)) := by
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w =>
    BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  unfold gCnX
  refine Spec.start fun vs0 _ => ?_
  refine Spec.emit_step (w := x) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
  refine Spec.emit_step (w := wX) (fun _ _ => by rw [← h1]; rfl) fun Xb vs2 e2 hXb => ?_
  refine Spec.emit_step (w := wT) (fun _ _ => by rw [← h2]; rfl) fun Tb vs3 e3 hTb => ?_
  refine Spec.emit_step (w := wq) (fun _ _ => by rw [← h3]; rfl) fun qb vs4 e4 hqb => ?_
  refine Spec.emit_step (w := n) (fun _ _ => by rw [← h4]; rfl) fun nb vs5 e5 hnb => ?_
  exact Spec.last (hS xb Xb Tb qb nb)
    (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac),
      by rw [ow']; exact hXb.mono (by ext_tac), by rw [ow']; exact hTb.mono (by ext_tac),
      by rw [ow']; exact hqb.mono (by ext_tac), by rw [ow']; exact hnb.mono hv⟩)
    fun _ _ _ h => h

/-- **The accurate path of `compoundn_cr` in MathriIR**: `cnAccW` on the five words. -/
theorem cnAccIR_eval (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hL : paLinOK D = true) (hD : PAccOK D)
    (hRn : D.Rn = DL.Rn)
    {Γ : List Ty} (ρ : Env Γ) {x : Binary64} {n wX wT wq : BitVec 64}
    (h0 : ρ.word 0 = word64 x) (h1 : ρ.word 1 = wX) (h2 : ρ.word 2 = wT) (h3 : ρ.word 3 = wq)
    (h4 : ρ.word 4 = n) (hp : CnPre x n) (hw : CnWords x wX.toNat wT.toNat wq.toNat)
    (hP : (l64W ((l64AccRed wX.toNat).2.2 * D.Rn.getD (l64AccRed wX.toNat).2.1 0)).1 ≤ 2 ^ 120) :
    (cnAccIR D Γ).evalP pool ρ =
      ow (cnAccW D (ExecFloat.Binary.toNatBits x) wX.toNat wT.toNat wq.toNat n.toNat) := by
  have hxw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  refine cnIR_eval pool D false ρ (cnX_spec ρ false h0 h1 h2 h3 h4 fun xb Xb Tb qb nb => ?_)
  rw [ite_eq_right Bool.false_ne_true, hxw]
  unfold gCn cnAccW
  exact cnCore_spec ρ hD hL hp hw wq.isLt hP (cn_TAbs hI hDL hD hRn hp hw) gPOutU paOutU
    (fun hR hIE => gPOutU_spec ρ hR hIE)

/-- **The accurate path of `compoundn_in` in MathriIR**: `cnAccInW` on the five words. -/
theorem cnAccInIR_eval (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hL : paLinOK D = true) (hD : PAccOK D)
    (hRn : D.Rn = DL.Rn)
    {Γ : List Ty} (ρ : Env Γ) {x : Binary64} {n wX wT wq : BitVec 64}
    (h0 : ρ.word 0 = word64 x) (h1 : ρ.word 1 = wX) (h2 : ρ.word 2 = wT) (h3 : ρ.word 3 = wq)
    (h4 : ρ.word 4 = n) (hp : CnPre x n) (hw : CnWords x wX.toNat wT.toNat wq.toNat)
    (hP : (l64W ((l64AccRed wX.toNat).2.2 * D.Rn.getD (l64AccRed wX.toNat).2.1 0)).1 ≤ 2 ^ 120) :
    (cnAccInIR D Γ).evalP pool ρ =
      ow (cnAccInW D (ExecFloat.Binary.toNatBits x) wX.toNat wT.toNat wq.toNat n.toNat) := by
  have hxw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  refine cnIR_eval pool D true ρ (cnX_spec ρ true h0 h1 h2 h3 h4 fun xb Xb Tb qb nb => ?_)
  rw [ite_eq_left rfl, hxw]
  unfold gCnIn cnAccInW
  exact cnCore_spec ρ hD hL hp hw wq.isLt hP (cn_TAbs hI hDL hD hRn hp hw) gPOutIn paOutIn
    (fun hR hIE => gPOutIn_spec ρ hR hIE)

end Mathri.Compoundn
