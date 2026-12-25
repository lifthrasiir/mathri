/-
The accurate path of the correctly rounded `atan2f` as one straight-line word program
(`gAtan2f`), on the binary64 words `wa`, `wb` of `0 < a ≤ b` and the bits `xneg`, `inv`:

    X = M_b·2^138,  Y = M_a·2^(E_a + 1023 - E_b - 885)      (Y/X = a/b, exactly)
    θ = arc_theta(X, Y) ≈ arctan(a/b)·F
    V = θ, PI2 - θ (x > 0) or PI2 + θ, 2·PI2 - θ (x < 0), by `inv`

and the binary32 word `arcOut32 V false` (`gArcOut32`), as `Mathri.Atan.gAcos` combines `θ`.
-/
module

import Mathri.IR.LinInline
public import Mathri.Atan.F64.CR.LinAsin
public import Mathri.Atan2.F32.CR.LinOut

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin FloatLib.Floats
open Mathri.Atan (ArcAccData ArcLinOK aF arcM arcE arcTheta gDec gDec_spec gA gA_spec gA_val gXB
  gXB_spec gTheta gTheta_spec sel01' arcM_lt arcE_lt)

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
of `xneg`, `inv`, with the output `out c V` on the limbs of `V`. -/
def gAtan2fG (out : ℕ × ℕ × ℕ → List ℕ → Gen ℕ) (D : ArcAccData) (xa xb xn xi : ℕ) : Gen ℕ := do
  let c ⇐ Gen.noted "Accurate path of atan2f: arctan(a/b) in fixed point, F = 2^190, then" <|
          Gen.noted "the quadrant; a = |the smaller|, b = |the larger|." gCst
  let da ⇐ Gen.noted "Decode a and b: exponents and significands." (gDec c xa)
  let db ⇐ gDec c xb
  let c1023 ⇐ Gen.noted "X = M_b*2^138 and Y = M_a*2^(E_a + 1023 - E_b - 885), so Y/X = a/b" <|
              Gen.noted "exactly." (Gen.emit (.const (ow 1023)))
  let t ⇐ Gen.emit (.add da.2.1 c1023)
  let s ⇐ gSubW c t db.2.1
  let Y ⇐ gA c s da.2.2.2.1
  let X ⇐ gXB c db.2.2.1
  let th ⇐ Gen.noted "th = arctan(Y/X) * F." (gTheta D X Y)
  let P ⇐ Gen.noted "\nQuadrant: the angle is th, pi/2 - th (x > 0, |y| > |x|), pi/2 + th or" <|
          Gen.noted "pi - th (x < 0). Compute the candidates (P: pi/2, P2: pi) and select by" <|
          Gen.noted "xi (inv) and xn (x < 0)." (constLimbs D.PI2 7)
  let P2 ⇐ constLimbs (2 * D.PI2) 7
  let a ⇐ gAdd c P th
  let b ⇐ gSubSat c P2 th
  let d ⇐ gSubSat c P th
  let ng ⇐ selLimbs xi a (b ++ [c.2.2])
  let ps ⇐ selLimbs xi (d ++ [c.2.2]) (th ++ [c.2.2])
  let V ⇐ selLimbs xn ng ps
  out c (V.take 6)

/-- The accurate path of `atan2f`: the word of `RN(V/2^190)`. -/
abbrev gAtan2f (D : ArcAccData) (xa xb xn xi : ℕ) : Gen ℕ :=
  gAtan2fG (fun c V => gArcOut32 c V c.2.2) D xa xb xn xi

theorem a2X_bnd (wb : ℕ) : aF ≤ a2X wb ∧ a2X wb < 2 * aF := by
  have hM := arcM_lt wb
  have hM1 : 2 ^ 52 ≤ arcM wb := by unfold arcM; omega
  unfold a2X; constructor <;> norm_num [aF] <;> omega

/-- **The accurate path of `atan2f` as a word program**, with an output `out` that computes
`G V` from the limbs of `V`. -/
private theorem gAtan2fG_spec (ρ₀ : Env Γ₀) {out : ℕ × ℕ × ℕ → List ℕ → Gen ℕ} {G : ℕ → ℕ}
    (hout : ∀ (c : ℕ × ℕ × ℕ) (V : List ℕ) (Vv : ℕ), 2 ^ 130 ≤ Vv → Vv < 2 ^ 192 →
      Spec ρ₀ (out c V) (fun vs => Cst vs c ∧ LV vs V 6 Vv) (fun o vs => Has vs o (ow (G Vv))))
    {D : ArcAccData} (hD : ArcLinOK D = true) {xa xb xn xi wa wb : ℕ}
    {xneg inv : Bool} (ha : wa < 2 ^ 64) (hb : wb < 2 ^ 64) (hP : A2Pre D wa wb xneg inv) :
    Spec ρ₀ (gAtan2fG out D xa xb xn xi)
      (fun vs => Has vs xa (ow wa) ∧ Has vs xb (ow wb) ∧ Has vs xn (if xneg then 1 else 0) ∧
        Has vs xi (if inv then 1 else 0))
      (fun o vs => Has vs o (ow (G (a2fV D wa wb xneg inv)))) := by
  obtain ⟨hEab, hYX, hY192, hV1, hV2⟩ := hP
  obtain ⟨hX1, hX2⟩ := a2X_bnd wb
  unfold gAtan2fG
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
  refine Spec.last (hout c _ _ hV1 hV2)
    (fun vs hv => ⟨hc.mono (by ext_tac), hV6.mono hv⟩) fun o vs _ h => h

/-- **The accurate path of `atan2f` as a word program.** -/
private theorem gAtan2f_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xa xb xn xi wa wb : ℕ}
    {xneg inv : Bool} (ha : wa < 2 ^ 64) (hb : wb < 2 ^ 64) (hP : A2Pre D wa wb xneg inv) :
    Spec ρ₀ (gAtan2f D xa xb xn xi)
      (fun vs => Has vs xa (ow wa) ∧ Has vs xb (ow wb) ∧ Has vs xn (if xneg then 1 else 0) ∧
        Has vs xi (if inv then 1 else 0))
      (fun o vs => Has vs o (ow (a2fAcc D wa wb xneg inv))) :=
  gAtan2fG_spec ρ₀ (G := fun V => arcOut32 V false)
    (fun c _ _ hlo hhi => Spec.conseq (gArcOut32_spec ρ₀ (c := c) false hlo hhi)
      (fun _ h => ⟨h.1, h.2, h.1.2.2⟩) (fun _ _ h => h)) hD ha hb hP

/-! ## MathriIR -/

variable (out : ℕ × ℕ × ℕ → List ℕ → Gen ℕ)

/-- The accurate path of `atan2f` with the output `out`, on the input words `inp 0`–`inp 3` (`wa`,
`wb`, `xneg`, `inv`). -/
def gAtan2fXG (D : ArcAccData) : Gen ℕ := do
  let xa ⇐ Gen.emit (.inp 0)
  let xb ⇐ Gen.emit (.inp 1)
  let xn ⇐ Gen.emit (.inp 2)
  let xi ⇐ Gen.emit (.inp 3)
  gAtan2fG out D xa xb xn xi

/-- The accurate path of `atan2f` with the output `out` as MathriIR, on the four words on top of
the context. -/
def a2fAccIRG (D : ArcAccData) (Γ : List Ty) : Exp Γ .u32 :=
  Lin.compile (fun _ e => .trunc e) Γ (gAtan2fXG out D 0).1 (gAtan2fXG out D 0).2

/-- The output of `atan2f_cr`: the word of `RN(V/2^190)`. -/
abbrev outRN : ℕ × ℕ × ℕ → List ℕ → Gen ℕ := fun c V => gArcOut32 c V c.2.2

/-- The accurate path of `atan2f` as MathriIR, on the four words on top of the context. -/
abbrev a2fAccIR (D : ArcAccData) (Γ : List Ty) : Exp Γ .u32 := a2fAccIRG outRN D Γ

theorem a2fAcc_lt {D : ArcAccData} {wa wb : ℕ} {xneg inv : Bool} (hP : A2Pre D wa wb xneg inv) :
    a2fAcc D wa wb xneg inv < 2 ^ 32 :=
  arcOut32_lt hP.2.2.2.1 hP.2.2.2.2 false

/-- **The accurate path of `atan2f` in MathriIR**, with an output `out` that computes `G V` (below
`2^32`) from the limbs of `V`: on the words `wa`, `wb` and the bits `xneg`, `inv` on top of the
context, under `A2Pre`, the word `G V`. -/
theorem a2fAccIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {G : ℕ → ℕ}
    (hout : ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (c : ℕ × ℕ × ℕ) (V : List ℕ) (Vv : ℕ), 2 ^ 130 ≤ Vv →
      Vv < 2 ^ 192 →
      Spec ρ₀ (out c V) (fun vs => Cst vs c ∧ LV vs V 6 Vv) (fun o vs => Has vs o (ow (G Vv))))
    (hG : ∀ Vv, 2 ^ 130 ≤ Vv → Vv < 2 ^ 192 → G Vv < 2 ^ 32)
    {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {wa wb : BitVec 64} {xneg inv : Bool} (h0 : ρ.word 0 = wa)
    (h1 : ρ.word 1 = wb) (h2 : ρ.word 2 = if xneg then 1 else 0) (h3 : ρ.word 3 = if inv then 1 else 0)
    (hP : A2Pre D wa.toNat wb.toNat xneg inv) :
    (a2fAccIRG out D Γ).evalP pool ρ = BitVec.ofNat 32 (G (a2fV D wa.toNat wb.toNat xneg inv)) := by
  have hv := hG _ hP.2.2.2.1 hP.2.2.2.2
  have hS : Spec ρ (gAtan2fXG out D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (G (a2fV D wa.toNat wb.toNat xneg inv)))) := by
    unfold gAtan2fXG
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wa) (fun _ _ => by rw [← h0]; rfl) fun xa vs1 e1 hxa => ?_
    refine Spec.emit_step (w := wb) (fun _ _ => by rw [← h1]; rfl) fun xb vs2 e2 hxb => ?_
    refine Spec.emit_step (w := if xneg then 1 else 0) (fun _ _ => by rw [← h2]; rfl)
      fun xn vs3 e3 hxn => ?_
    refine Spec.emit_step (w := if inv then 1 else 0) (fun _ _ => by rw [← h3]; rfl)
      fun xi vs4 e4 hxi => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gAtan2fG_spec ρ (hout ρ) hD wa.isLt wb.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxa.mono (by ext_tac), by rw [ow']; exact hxb.mono (by ext_tac),
        hxn.mono (by ext_tac), hxi.mono hv⟩) fun _ _ _ h => h
  generalize hGen : gAtan2fXG out D 0 = Gn
  have hS0 := hS [] rfl
  rw [List.length_nil, hGen] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold a2fAccIRG
  rw [hGen]
  refine Lin.compile_spec pool ρ (fun _ e => .trunc e) Gn.1 Gn.2
    (· = BitVec.ofNat 32 (G (a2fV D wa.toNat wb.toNat xneg inv)))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, ow_toNat (lt_of_lt_of_le hv (by norm_num)), BitVec.toNat_ofNat]

/-- **The accurate path of `atan2f` in MathriIR**: on the words `wa`, `wb` and the bits `xneg`,
`inv` on top of the context, under `A2Pre`, the word `a2fAcc`. -/
theorem a2fAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {wa wb : BitVec 64} {xneg inv : Bool} (h0 : ρ.word 0 = wa)
    (h1 : ρ.word 1 = wb) (h2 : ρ.word 2 = if xneg then 1 else 0) (h3 : ρ.word 3 = if inv then 1 else 0)
    (hP : A2Pre D wa.toNat wb.toNat xneg inv) :
    (a2fAccIR D Γ).evalP pool ρ = BitVec.ofNat 32 (a2fAcc D wa.toNat wb.toNat xneg inv) :=
  a2fAccIRG_eval outRN pool (G := fun V => arcOut32 V false)
    (fun ρ₀ c _ _ hlo hhi => Spec.conseq (gArcOut32_spec ρ₀ (c := c) false hlo hhi)
      (fun _ h => ⟨h.1, h.2, h.1.2.2⟩) (fun _ _ h => h))
    (fun _ hlo hhi => arcOut32_lt hlo hhi false) hD ρ h0 h1 h2 h3 hP

set_option compiler.extract_closed false in
/-- The accurate path of `atan2f` with the output `out` as the cold C function `name`, on the words
of `a`, `b` and the bits `xneg`, `inv` (pushed last first, so that `wa` is `inp 0`). -/
def a2fAccCallG (name : String) (D : ArcAccData) {Γ : List Ty} (ea eb en ei : Exp Γ .u64) :
    Exp Γ .u32 :=
  .call (ps := [.u64, .u64, .u64, .u64]) (params := ["inv", "xneg", "wb", "wa"])
    name .cold (a2fAccIRG out D [.u64, .u64, .u64, .u64])
    (.tcons ei (.tcons en (.tcons eb (.tcons ea .tnil))))

/-- The accurate path of `atan2f` as the cold C function `atan2f_accurate`. -/
abbrev a2fAccCall (D : ArcAccData) {Γ : List Ty} (ea eb en ei : Exp Γ .u64) : Exp Γ .u32 :=
  a2fAccCallG outRN "atan2f_accurate" D ea eb en ei

theorem a2fAccCallG_eval (pool : ℕ → FloatLib.Floats.Binary32) {G : ℕ → ℕ}
    (hout : ∀ {Γ₀ : List Ty} (ρ₀ : Env Γ₀) (c : ℕ × ℕ × ℕ) (V : List ℕ) (Vv : ℕ), 2 ^ 130 ≤ Vv →
      Vv < 2 ^ 192 →
      Spec ρ₀ (out c V) (fun vs => Cst vs c ∧ LV vs V 6 Vv) (fun o vs => Has vs o (ow (G Vv))))
    (hG : ∀ Vv, 2 ^ 130 ≤ Vv → Vv < 2 ^ 192 → G Vv < 2 ^ 32) (name : String)
    {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) (ea eb en ei : Exp Γ .u64) {xneg inv : Bool}
    (h2 : en.evalP pool ρ = if xneg then 1 else 0) (h3 : ei.evalP pool ρ = if inv then 1 else 0)
    (hP : A2Pre D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) :
    (a2fAccCallG out name D ea eb en ei).evalP pool ρ =
      BitVec.ofNat 32 (G (a2fV D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv)) := by
  unfold a2fAccCallG
  simp only [Exp.evalP]
  refine a2fAccIRG_eval out pool hout hG hD _ ?_ ?_ ?_ ?_ hP
  · rfl
  · rfl
  · rw [← h2]; rfl
  · rw [← h3]; rfl

private theorem a2fAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : ArcAccData} (hD : ArcLinOK D = true)
    {Γ : List Ty} (ρ : Env Γ) (ea eb en ei : Exp Γ .u64) {xneg inv : Bool}
    (h2 : en.evalP pool ρ = if xneg then 1 else 0) (h3 : ei.evalP pool ρ = if inv then 1 else 0)
    (hP : A2Pre D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) :
    (a2fAccCall D ea eb en ei).evalP pool ρ =
      BitVec.ofNat 32 (a2fAcc D (ea.evalP pool ρ).toNat (eb.evalP pool ρ).toNat xneg inv) :=
  a2fAccCallG_eval outRN pool (G := fun V => arcOut32 V false)
    (fun ρ₀ c _ _ hlo hhi => Spec.conseq (gArcOut32_spec ρ₀ (c := c) false hlo hhi)
      (fun _ h => ⟨h.1, h.2, h.1.2.2⟩) (fun _ _ h => h))
    (fun _ hlo hhi => arcOut32_lt hlo hhi false) _ hD ρ ea eb en ei h2 h3 hP

end Mathri.Atan2
