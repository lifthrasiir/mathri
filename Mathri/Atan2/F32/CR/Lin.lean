/-
The accurate path of the correctly rounded `atan2f` as one straight-line word program
(`gAtan2f`), on the binary64 words `wa`, `wb` of `0 < a ≤ b` and the bits `xneg`, `inv`:

    X = M_b·2^138,  Y = M_a·2^(E_a + 1023 - E_b - 885)      (Y/X = a/b, exactly)
    θ = arc_theta(X, Y) ≈ arctan(a/b)·F
    V = θ, PI2 - θ (x > 0) or PI2 + θ, 2·PI2 - θ (x < 0), by `inv`

and the binary32 word `arcOut32 V false` (`gArcOut32`), as `Mathri.Atan.gAcos` combines `θ`.
-/
import Mathri.Atan.F64.CR.LinAsin
import Mathri.Atan2.F32.CR.LinOut

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Log2 (ow ow_toNat ow_add)
open Mathri.Atan (ArcAccData ArcLinOK aF arcM arcE arcTheta LV Cst gCst gCst_spec gDec gDec_spec gA
  gA_spec gA_val gXB gXB_spec gTheta gTheta_spec gAdd gAdd_spec gSubSat gSubSat_spec gSel_spec
  gSubW gSubW_spec gConst_spec sel01 sel01' arcM_lt arcE_lt)

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `X = M_b·2^138`. -/
abbrev a2X (wb : ℕ) : ℕ := arcM wb * 2 ^ 138

/-- `Y = M_a·2^(E_a + 1023 - E_b - 885)`. -/
abbrev a2Y (wa wb : ℕ) : ℕ := arcM wa * 2 ^ (arcE wa + 1023 - arcE wb - 885)

/-- The value `V` that `atan2f` rounds. -/
def a2fV (D : ArcAccData) (wa wb : ℕ) (xneg inv : Bool) : ℕ :=
  let th := arcTheta D (a2X wb) (a2Y wa wb)
  if xneg then (if inv then D.PI2 + th else 2 * D.PI2 - th) else (if inv then D.PI2 - th else th)

/-- The word of the accurate path. -/
def a2fAcc (D : ArcAccData) (wa wb : ℕ) (xneg inv : Bool) : ℕ := arcOut32 (a2fV D wa wb xneg inv) false

/-- **What the word program needs**: `E_a ≤ E_b`, `Y ≤ X` and `V ∈ [2^130, 2^192)`. -/
def A2Pre (D : ArcAccData) (wa wb : ℕ) (xneg inv : Bool) : Prop :=
  arcE wa ≤ arcE wb ∧ a2Y wa wb ≤ a2X wb ∧ a2Y wa wb < 2 ^ 192 ∧
    2 ^ 130 ≤ a2fV D wa wb xneg inv ∧ a2fV D wa wb xneg inv < 2 ^ 192

/-! ## The program -/

/-- The accurate path of `atan2f`, from the words `xa`, `xb` of `wa`, `wb` and the words `xn`, `xi`
of `xneg`, `inv`. -/
def gAtan2f (D : ArcAccData) (xa xb xn xi : ℕ) : Gen ℕ := do
  let c ← gCst
  let da ← gDec c xa
  let db ← gDec c xb
  let c1023 ← Gen.emit (.const (ow 1023))
  let t ← Gen.emit (.add da.2.1 c1023)
  let s ← gSubW c t db.2.1
  let Y ← gA c s da.2.2.2.1
  let X ← gXB c db.2.2.1
  let th ← gTheta D X Y
  let P ← constLimbs D.PI2 7
  let P2 ← constLimbs (2 * D.PI2) 7
  let a ← gAdd c P th
  let b ← gSubSat c P2 th
  let d ← gSubSat c P th
  let ng ← selLimbs xi a (b ++ [c.2.2])
  let ps ← selLimbs xi (d ++ [c.2.2]) (th ++ [c.2.2])
  let V ← selLimbs xn ng ps
  gArcOut32 c (V.take 6) c.2.2

theorem a2X_bnd (wb : ℕ) : aF ≤ a2X wb ∧ a2X wb < 2 * aF := by
  have hM := arcM_lt wb
  have hM1 : 2 ^ 52 ≤ arcM wb := by unfold arcM; omega
  unfold a2X; constructor <;> norm_num [aF] <;> omega

/-- **The accurate path of `atan2f` as a word program.** -/
theorem gAtan2f_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xa xb xn xi wa wb : ℕ}
    {xneg inv : Bool} (ha : wa < 2 ^ 64) (hb : wb < 2 ^ 64) (hP : A2Pre D wa wb xneg inv) :
    Spec ρ₀ (gAtan2f D xa xb xn xi)
      (fun vs => Has vs xa (ow wa) ∧ Has vs xb (ow wb) ∧ Has vs xn (if xneg then 1 else 0) ∧
        Has vs xi (if inv then 1 else 0))
      (fun o vs => Has vs o (ow (a2fAcc D wa wb xneg inv))) := by
  obtain ⟨hEab, hYX, hY192, hV1, hV2⟩ := hP
  obtain ⟨hX1, hX2⟩ := a2X_bnd wb
  unfold gAtan2f
  refine Spec.start fun vs0 ⟨hxa, hxb, hxn, hxi⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) ha) (fun vs hv => ⟨hc.mono hv, hxa.mono (by ext_tac)⟩)
    fun da vs2 e2 hda => ?_
  obtain ⟨_, hEa, _, hma, _⟩ := hda
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hb)
    (fun vs hv => ⟨hc.mono (by ext_tac), hxb.mono (by ext_tac)⟩)
    fun db vs3 e3 hdb => ?_
  obtain ⟨_, hEb, hMb, _, _⟩ := hdb
  refine Spec.emit_step (w := ow 1023) (fun _ _ => rfl) fun c1023 vs4 e4 hc1023 => ?_
  have hEa1 := arcE_lt wa
  have hEb1 := arcE_lt wb
  refine Spec.emit_step (w := ow (arcE wa + 1023))
    (fun vs hv => by rw [sem_add (hEa.mono (by ext_tac)) (hc1023.mono hv), ow_add]) fun t vs5 e5 ht => ?_
  refine Spec.gen_step (gSubW_spec ρ₀ (c := c) (A := arcE wa + 1023) (B := arcE wb) (by omega) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), ht.mono hv, hEb.mono (by ext_tac)⟩) fun s vs6 e6 hs => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (Ev := arcE wa + 1023 - arcE wb) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hs.mono hv, hma.mono (by ext_tac)⟩) fun Y vs7 e7 hY => ?_
  have hM1 : 1 ≤ arcM wa := by unfold arcM; omega
  rw [gA_val hY192 hM1] at hY
  refine Spec.gen_step (gXB_spec ρ₀ (c := c) (arcM_lt wb))
    (fun vs hv => ⟨hc.mono (by ext_tac), hMb.mono (by ext_tac)⟩) fun X vs8 e8 hX => ?_
  refine Spec.gen_step (gTheta_spec ρ₀ hD hX1 hX2 hYX)
    (fun vs hv => ⟨hX.mono hv, hY.mono (by ext_tac)⟩) fun th vs9 e9 hth => ?_
  have hpi := Mathri.Atan.ArcLinOK.pi hD
  refine Spec.gen_step (gConst_spec ρ₀ (c := D.PI2) (n := 7) (lt_of_lt_of_le hpi (by norm_num)))
    (fun _ _ => trivial) fun P vs10 e10 hPI => ?_
  refine Spec.gen_step (gConst_spec ρ₀ (c := 2 * D.PI2) (n := 7) (by norm_num at hpi ⊢; omega))
    (fun _ _ => trivial) fun P2 vs11 e11 hP2 => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun a vs12 e12 ha' => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hP2.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun b vs13 e13 hb' => ?_
  refine Spec.gen_step (gSubSat_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hPI.mono (by ext_tac), hth.mono (by ext_tac)⟩) fun d vs14 e14 hd => ?_
  have hz := hc.2.2.mono (show Ext vs1 vs14 by ext_tac)
  refine Spec.gen_step (gSel_spec ρ₀ (s := xi))
    (fun vs hv => ⟨hxi.mono (by ext_tac), ha'.mono (by ext_tac), ((hb'.mono (by ext_tac)).pad hz 1).mono hv⟩)
    fun ng vs15 e15 hng => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := xi))
    (fun vs hv => ⟨hxi.mono (by ext_tac), (hd.pad hz 1).mono (by ext_tac),
      ((hth.mono (by ext_tac)).pad hz 1).mono (by ext_tac)⟩) fun ps vs16 e16 hps => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := xn))
    (fun vs hv => ⟨hxn.mono (by ext_tac), hng.mono (by ext_tac), hps.mono hv⟩) fun V vs17 e17 hV => ?_
  rw [sel01', sel01', sel01'] at hV
  rw [show (if xneg then (if inv then D.PI2 + arcTheta D (a2X wb) (a2Y wa wb)
      else 2 * D.PI2 - arcTheta D (a2X wb) (a2Y wa wb)) else (if inv then
      D.PI2 - arcTheta D (a2X wb) (a2Y wa wb) else arcTheta D (a2X wb) (a2Y wa wb))) =
      a2fV D wa wb xneg inv from rfl] at hV
  have hV6 := hV.take 6 (by norm_num) (lt_of_lt_of_le hV2 (by norm_num))
  refine Spec.last (gArcOut32_spec ρ₀ (c := c) false hV1 hV2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv, hc.2.2.mono (by ext_tac)⟩) fun o vs _ h => h

/-! ## MathriIR -/

/-- The accurate path of `atan2f` on the input words `inp 0`–`inp 3` (`wa`, `wb`, `xneg`, `inv`). -/
def gAtan2fX (D : ArcAccData) : Gen ℕ := do
  let xa ← Gen.emit (.inp 0)
  let xb ← Gen.emit (.inp 1)
  let xn ← Gen.emit (.inp 2)
  let xi ← Gen.emit (.inp 3)
  gAtan2f D xa xb xn xi

/-- The accurate path of `atan2f` as MathriIR, on the four words on top of the context. -/
def a2fAccIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .u32 :=
  compile (fun Γ' m => .trunc (ref Γ' m (gAtan2fX D 0).2)) Γ 0 (gAtan2fX D 0).1

theorem a2fAcc_lt {D : ArcAccData} {wa wb : ℕ} {xneg inv : Bool} (hP : A2Pre D wa wb xneg inv) :
    a2fAcc D wa wb xneg inv < 2 ^ 32 :=
  arcOut32_lt hP.2.2.2.1 hP.2.2.2.2 false

/-- **The accurate path of `atan2f` in MathriIR**: on the words `wa`, `wb` and the bits `xneg`,
`inv` on top of the context, under `A2Pre`, the word `a2fAcc`. -/
theorem a2fAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {wa wb : BitVec 64} {xneg inv : Bool} (h0 : ρ.word 0 = wa)
    (h1 : ρ.word 1 = wb) (h2 : ρ.word 2 = if xneg then 1 else 0) (h3 : ρ.word 3 = if inv then 1 else 0)
    (hP : A2Pre D wa.toNat wb.toNat xneg inv) :
    (a2fAccIR D Γ).evalP pool ρ = BitVec.ofNat 32 (a2fAcc D wa.toNat wb.toNat xneg inv) := by
  have hv := a2fAcc_lt hP
  have hS : Spec ρ (gAtan2fX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (a2fAcc D wa.toNat wb.toNat xneg inv))) := by
    unfold gAtan2fX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wa) (fun _ _ => by rw [← h0]; rfl) fun xa vs1 e1 hxa => ?_
    refine Spec.emit_step (w := wb) (fun _ _ => by rw [← h1]; rfl) fun xb vs2 e2 hxb => ?_
    refine Spec.emit_step (w := if xneg then 1 else 0) (fun _ _ => by rw [← h2]; rfl)
      fun xn vs3 e3 hxn => ?_
    refine Spec.emit_step (w := if inv then 1 else 0) (fun _ _ => by rw [← h3]; rfl)
      fun xi vs4 e4 hxi => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gAtan2f_spec ρ hD wa.isLt wb.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxa.mono (by ext_tac), by rw [ow']; exact hxb.mono (by ext_tac),
        hxn.mono (by ext_tac), hxi.mono hv⟩) fun _ _ _ h => h
  generalize hG : gAtan2fX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold a2fAccIR
  rw [hG]
  refine compile_spec pool ρ (fun Γ' m => .trunc (ref Γ' m G.2))
    (· = BitVec.ofNat 32 (a2fAcc D wa.toNat wb.toNat xneg inv)) G.1 Γ 0 ρ [] (rel_nil ρ)
    fun Γ' m' ρ' hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [ref_eval pool hrel, hrun, hhas.2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, ow_toNat (lt_of_lt_of_le hv (by norm_num)), BitVec.toNat_ofNat]

set_option compiler.extract_closed false in
/-- The accurate path of `atan2f` as the cold C function `atan2f_accurate`, on the words of `a`,
`b` and the bits `xneg`, `inv` (pushed last first, so that `wa` is `inp 0`). -/
def a2fAccCall (D : ArcAccData) {Γ : List Ty} (ea eb en ei : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.u64, .u64, .u64, .u64]) "atan2f_accurate" .cold (a2fAccIR D [.u64, .u64, .u64, .u64])
    (.tcons ei (.tcons en (.tcons eb (.tcons ea .tnil))))

theorem a2fAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) (ea eb en ei : Exp Γ .u64) {xneg inv : Bool}
    (h2 : en.evalP pool ρ = if xneg then 1 else 0) (h3 : ei.evalP pool ρ = if inv then 1 else 0)
    (hP : A2Pre D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) :
    (a2fAccCall D ea eb en ei).evalP pool ρ =
      BitVec.ofNat 32 (a2fAcc D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) := by
  unfold a2fAccCall
  simp only [Exp.evalP]
  refine a2fAccIR_eval pool hD _ ?_ ?_ ?_ ?_ hP
  · rfl
  · rfl
  · rw [← h2]; rfl
  · rw [← h3]; rfl

end Mathri.Atan2
