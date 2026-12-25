/-
Whether `(1 + x)^n` reaches `2^1024`, for the overflow flag of the directed modes of
`compoundn_cr`: the estimate of its accurate path (`gCnLog`, `gPT`, `gPExp`) as a word program
(`gOver`, `cnOverIR`), printed as `compoundn_over_word`. Its word is `1` (at least `2^1024`),
`0` (below) or `2` (within the estimate's error).
-/
module

public import Mathri.Compoundn.F64.CR.LinAcc
import all Mathri.Compoundn.F64.CR.LinAcc
import all Mathri.Pow.F64.CR.LinOut

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.IR.Lin Mathri.Pow Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.Rootn (rtN)

variable {Γ₀ : List Ty}

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word from the estimate `(2^256 + R)·2^(IE - 2304)`, within `64` of its last unit. -/
def gOverW (R IE : ℕ) : ℕ :=
  if IE < 3072 then (if 3071 ≤ IE ∧ 2 ^ 256 - 64 ≤ R then 2 else 0)
  else (if IE = 3072 ∧ R < 64 then 2 else 1)

/-- `gOverW` from the 9 limbs of `R` and the word of `IE`. -/
def gOver (mask one : ℕ) (R : List ℕ) (ie : ℕ) : Gen ℕ := do
  let Cp ⇐ Gen.noted "The result overflows when (2^256 + R)*2^(ie - 2304) >= 1 nearly. R is good to"
      (Gen.noted "64 units, so look at R + 64 and R - 64 (9 limbs)."
      (constLimbs (2 ^ 256 + 64) 9))
  let Cm ⇐ constLimbs (2 ^ 256 - 64) 9
  let Xp ⇐ addRow mask none R Cp
  let Xm ⇐ addRow mask none R Cm
  let zr ⇐ Gen.noted "\n0: no overflow, 1: overflow, 2: too close to tell (ie = 3071 with R next to"
      (Gen.noted "2^256, or ie = 3072 with R < 64)."
      (Gen.emit (.const 0)))
  let two ⇐ Gen.emit (.const (ow 2))
  let c3071 ⇐ Gen.emit (.const (ow 3071))
  let c3072 ⇐ Gen.emit (.const (ow 3072))
  let c3073 ⇐ Gen.emit (.const (ow 3073))
  let a ⇐ Gen.emit (.ltu ie c3072)
  let b ⇐ Gen.emit (.ltu ie c3073)
  let c ⇐ Gen.emit (.ltu ie c3071)
  let big ⇐ Gen.emit (.ltu one (Xp.getD 8 0))
  let h1 ⇐ Gen.emit (.sel (Xm.getD 8 0) one two)
  let hi ⇐ Gen.emit (.sel b h1 one)
  let l1 ⇐ Gen.emit (.sel big two zr)
  let lo ⇐ Gen.emit (.sel c zr l1)
  Gen.emit (.sel a lo hi)

theorem gOver_spec (ρ₀ : Env Γ₀) {mask one : ℕ} {R : List ℕ} {ie IE : ℕ} (hR9 : R.length = 9)
    (hIE : IE < 2 ^ 12) :
    Spec ρ₀ (gOver mask one R ie)
      (fun vs => Has vs mask 0xffffffff ∧ Has vs one 1 ∧ Limbs vs R ∧ lval vs R < 7 * 2 ^ 256 ∧
        Has vs ie (ow IE))
      (fun o vs => Has vs o (ow (gOverW (lval vs R) IE))) := by
  unfold gOver
  refine Spec.start fun vs0 ⟨hm, hone, hR, hRv, hie⟩ => ?_
  set RV := lval vs0 R with hRV
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 256 + 64) 9) (fun _ _ => trivial)
    fun Cp vs1 e1 ⟨hCp1, hCp2, hCp3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hCp3
  refine Spec.gen_step (constLimbs_spec ρ₀ (2 ^ 256 - 64) 9) (fun _ _ => trivial)
    fun Cm vs2 e2 ⟨hCm1, hCm2, hCm3⟩ => ?_
  rw [Nat.mod_eq_of_lt (by norm_num)] at hCm3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C :=
      0) (by decide) R Cp (by rw [hR9, hCp2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hR (by ext_tac),
        Limbs.mono hCp1 (by ext_tac)⟩)
    fun Xp vs3 e3 ⟨hXp1, hXp2, hXp3⟩ => ?_
  rw [lval_mono hR (by ext_tac), ← hRV, lval_mono hCp1 (by ext_tac), hCp3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hXp3
  refine Spec.gen_step (addRow_spec ρ₀ (mask := mask) none (C :=
      0) (by decide) R Cm (by rw [hR9, hCm2]))
    (fun vs hv => ⟨hm.mono (by ext_tac), rfl, Limbs.mono hR (by ext_tac),
        Limbs.mono hCm1 (by ext_tac)⟩)
    fun Xm vs4 e4 ⟨hXm1, hXm2, hXm3⟩ => ?_
  rw [lval_mono hR (by ext_tac), ← hRV, lval_mono hCm1 (by ext_tac), hCm3,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero] at hXm3
  set HP := (RV + (2 ^ 256 + 64)) / 2 ^ 256 with hHP
  set HM := (RV + (2 ^ 256 - 64)) / 2 ^ 256 with hHM
  have hHPl : HP < 2 ^ 32 := by
    rw [hHP, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hHMl : HM < 2 ^ 32 := by
    rw [hHM, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hp8 : Has vs4 (Xp.getD 8 0) (ow HP) := by
    have h := (limb_has hXp1 (k := 8) (by rw [hXp2, hR9]; norm_num)).mono e4
    rwa [hXp3, show 32 * 8 = 256 by rfl, ← hHP, Nat.mod_eq_of_lt hHPl] at h
  have hm8 : Has vs4 (Xm.getD 8 0) (ow HM) := by
    have h := limb_has hXm1 (k := 8) (by rw [hXm2, hR9]; norm_num)
    rwa [hXm3, show 32 * 8 = 256 by rfl, ← hHM, Nat.mod_eq_of_lt hHMl] at h
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs5 e5 hzr => ?_
  refine Spec.emit_step (w := ow 2) (fun _ _ => rfl) fun two vs6 e6 htwo => ?_
  refine Spec.emit_step (w := ow 3071) (fun _ _ => rfl) fun c1 vs7 e7 hc1 => ?_
  refine Spec.emit_step (w := ow 3072) (fun _ _ => rfl) fun c2 vs8 e8 hc2 => ?_
  refine Spec.emit_step (w := ow 3073) (fun _ _ => rfl) fun c3 vs9 e9 hc3 => ?_
  refine Spec.emit_step (w := ow (if IE < 3072 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hie.mono (by ext_tac)) (hc2.mono (by ext_tac)),
        ow_ltu (by omega) (by norm_num)])
    fun a vs10 e10 ha => ?_
  refine Spec.emit_step (w := ow (if IE < 3073 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hie.mono (by ext_tac)) (hc3.mono (by ext_tac)),
        ow_ltu (by omega) (by norm_num)])
    fun b vs11 e11 hb => ?_
  refine Spec.emit_step (w := ow (if IE < 3071 then 1 else 0))
    (fun vs hv => by rw [sem_ltu (hie.mono (by ext_tac)) (hc1.mono (by ext_tac)),
        ow_ltu (by omega) (by norm_num)])
    fun c vs12 e12 hc => ?_
  refine Spec.emit_step (w := ow (if 1 < HP then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hone.mono (by ext_tac)) (hp8.mono (by ext_tac)),
        ow_toNat (show HP < 2 ^ 64 by omega), show (1 : BitVec 64).toNat = 1 from rfl]
      split_ifs <;> rfl)
    fun big vs13 e13 hbig => ?_
  refine Spec.emit_step (w := ow (if 0 < HM then 1 else 2))
    (fun vs hv => by
      rw [sem_sel (hm8.mono (by ext_tac)) (hone.mono (by ext_tac)) (htwo.mono (by ext_tac)),
        ow_toNat (by omega)]
      split_ifs <;> rfl)
    fun h1 vs14 e14 hh1 => ?_
  refine Spec.emit_step (w := ow (if IE < 3073 then (if 0 < HM then 1 else 2) else 1))
    (fun vs hv => by
      rw [sem_sel (hb.mono (by ext_tac)) (hh1.mono hv) (hone.mono (by ext_tac)),
        ow_toNat (by split_ifs <;> norm_num)]
      split_ifs <;> first | rfl | omega)
    fun hi vs15 e15 hhi => ?_
  refine Spec.emit_step (w := ow (if 1 < HP then 2 else 0))
    (fun vs hv => by
      rw [sem_sel (hbig.mono (by ext_tac)) (htwo.mono (by ext_tac)) (hzr.mono (by ext_tac)),
        ow_toNat (by split_ifs <;> norm_num)]
      split_ifs <;> first | rfl | omega)
    fun l1 vs16 e16 hl1 => ?_
  refine Spec.emit_step (w := ow (if IE < 3071 then 0 else if 1 < HP then 2 else 0))
    (fun vs hv => by
      rw [sem_sel (hc.mono (by ext_tac)) (hzr.mono (by ext_tac)) (hl1.mono hv),
        ow_toNat (by split_ifs <;> norm_num)]
      split_ifs <;> first | rfl | omega)
    fun lo vs17 e17 hlo => ?_
  refine Spec.last (Spec.emit (F := fun _ => True) (fun _ _ _ => trivial) (i := .sel a lo hi)
      (w := ow (gOverW RV IE)))
    (fun vs hv => ⟨by
      rw [sem_sel (ha.mono (by ext_tac)) (hlo.mono hv) (hhi.mono (by ext_tac)),
        ow_toNat (by split_ifs <;> norm_num)]
      have e1 : 1 < HP ↔ 2 ^ 256 - 64 ≤ RV := by
        rw [hHP, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by positivity)]; omega
      have e2 : 0 < HM ↔ ¬ RV < 64 := by
        rw [hHM, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by positivity)]; omega
      unfold gOverW
      simp only [e1, e2]
      by_cases h3 : IE < 3072
      · rw [ite_eq_left h3, ite_eq_left h3,
          ite_eq_left (show (0 : ℕ) < 1 by norm_num)]
        by_cases h4 : IE < 3071
        · rw [ite_eq_left h4, ite_eq_right (show ¬ (3071 ≤ IE ∧ _) by omega)]
        · by_cases h5 : 2 ^ 256 - 64 ≤ RV
          · rw [ite_eq_right h4, ite_eq_left h5, ite_eq_left ⟨by omega, h5⟩]
          · rw [ite_eq_right h4, ite_eq_right h5, ite_eq_right (fun h => h5 h.2)]
      · rw [ite_eq_right h3, ite_eq_right h3,
          ite_eq_right (lt_irrefl 0)]
        by_cases h4 : IE < 3073
        · have h5 : IE = 3072 := by omega
          by_cases h6 : RV < 64
          · rw [ite_eq_left h4, ite_eq_right (not_not.2 h6), ite_eq_left ⟨h5, h6⟩]
          · rw [ite_eq_left h4, ite_eq_left h6, ite_eq_right (fun h => h6 h.2)]
        · rw [ite_eq_right h4, ite_eq_right (show ¬ (IE = 3072 ∧ _) by omega)], trivial⟩)
    fun o vs hv ⟨ho, _⟩ => ?_
  rw [lval_mono hR (by ext_tac), ← hRV]
  exact ho

/-- The inputs `inp 0` (`x`), `inp 1` (`X`), `inp 2` (`T`), `inp 3` (`qw`), `inp 4` (`n`). -/
def gCnOverX (D : PAccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let Xb ⇐ Gen.emit (.inp 1)
  let Tb ⇐ Gen.emit (.inp 2)
  let qb ⇐ Gen.emit (.inp 3)
  let nb ⇐ Gen.emit (.inp 4)
  let k ⇐ gCnLog D xb Xb Tb qb
  let ye ⇐ gCnYE nb
  let Tf ⇐ Gen.noted "\nT = 2048 + n*log2(1 + x), scaled by 2^256, as pow forms it."
      (gPT k.2.2.1 k.2.2.2 k.1 k.2.1 ye.1 ye.2)
  let R ⇐ Gen.noted "\nR: the fraction of 2^T; its integer part is the top limb of T."
      (gPExp k.2.2.1 D Tf)
  gOver k.2.2.1 k.2.2.2 R (Tf.getD 8 0)

/-- `compoundn_over_word` as MathriIR, on the five words on top of the context. -/
def cnOverIR (D : PAccData) (Γ : List Ty) : Exp Γ .u64 :=
  Lin.compile (fun _ e => e) Γ (gCnOverX D 0).1 (gCnOverX D 0).2

/-- **`compoundn_over_word`** is `gOverW` of the accurate path's estimate. -/
theorem cnOverIR_eval (pool : ℕ → Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hL : paLinOK D = true) (hD : PAccOK D)
    (hRn : D.Rn = DL.Rn)
    {Γ : List Ty} (ρ : Env Γ) {x : Binary64} {n wX wT wq : BitVec 64}
    (h0 : ρ.word 0 = word64 x) (h1 : ρ.word 1 = wX) (h2 : ρ.word 2 = wT) (h3 : ρ.word 3 = wq)
    (h4 : ρ.word 4 = n) (hp : CnPre x n) (hw : CnWords x wX.toNat wT.toNat wq.toNat)
    (hP : (l64W ((l64AccRed wX.toNat).2.2 * D.Rn.getD (l64AccRed wX.toNat).2.1 0)).1 ≤ 2 ^ 120) :
    let Toff := cnT D (ExecFloat.Binary.toNatBits x) wX.toNat wT.toNat wq.toNat n.toNat
    (cnOverIR D Γ).evalP pool ρ = ow (gOverW (paExp D Toff) (Toff / 2 ^ 256)) := by
  intro Toff
  have hxw : (word64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w =>
    BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  have hS : Spec ρ (gCnOverX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (gOverW (paExp D Toff) (Toff / 2 ^ 256)))) := by
    unfold gCnOverX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := word64 x) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wX) (fun _ _ => by rw [← h1]; rfl) fun Xb vs2 e2 hXb => ?_
    refine Spec.emit_step (w := wT) (fun _ _ => by rw [← h2]; rfl) fun Tb vs3 e3 hTb => ?_
    refine Spec.emit_step (w := wq) (fun _ _ => by rw [← h3]; rfl) fun qb vs4 e4 hqb => ?_
    refine Spec.emit_step (w := n) (fun _ _ => by rw [← h4]; rfl) fun nb vs5 e5 hnb => ?_
    refine Spec.last (cnCore_spec ρ hD hL (xb := xb) (Xb := Xb) (Tb := Tb) (qb := qb) (nb := nb)
        hp hw wq.isLt hP (cn_TAbs hI hDL hD hRn hp hw) gOver gOverW
        (fun hR hIE => gOver_spec ρ hR hIE))
      (fun vs hv => ⟨by rw [← hxw, ow']; exact hxb.mono (by ext_tac),
        by rw [ow']; exact hXb.mono (by ext_tac), by rw [ow']; exact hTb.mono (by ext_tac),
        by rw [ow']; exact hqb.mono (by ext_tac), by rw [ow']; exact hnb.mono hv⟩)
      fun _ _ _ h => h
  unfold cnOverIR
  generalize hG : gCnOverX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  refine Lin.compile_spec pool ρ (fun _ e => e) G.1 G.2 (· = ow _) fun Γ' ρ' e hrel => ?_
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]

end Mathri.Compoundn
