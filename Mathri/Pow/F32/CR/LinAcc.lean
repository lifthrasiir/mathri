/-
The accurate path of the correctly rounded `powf` as one straight-line word program (`gPowf`): from
the word `wx` of `x > 0` as a binary64 (as the binary64 `log2` passes it, `l64AccW`) and the word
`wy` of `y` as a binary64, the word `pfAcc DL DE wx wy`:

    the reduction and kernel of `log2` (`Mathri.Log2.gRed`, `gKer`): the 9 limbs of `S1`, `S2`;
    `T = |S1 - S2|` and the sign word of `S1 < S2` (`gDiff`);
    `Q`, `Y` (`gQ`, `gY`);
    the split and kernel of `exp2` (`Mathri.Exp2.gSplit`, `gKer`): the 6 limbs of `R`;
    the binary32 word (`gOut32`).

It is printed as the cold C function `powf_accurate` (`pfAccCall`).
-/
module

import Mathri.IR.LinInline
public import Mathri.Pow.F32.CR.LinOut
public import Mathri.Log2.F64.CR.LinAcc
public import Mathri.Exp2.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.IR.Lin
open Mathri.Log2 (L64AccData L64LinOK l64HorOK l64AccKer l64AccRed l64AccRed_bounds l64W
  l64AccKer_S gRed gRed_spec gDiff gDiff_spec)
open Mathri.Exp2 (A64Data A64LinOK a64KerY gSplit gSplit_spec)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `T = |S1 - S2|` from the log2 kernel. -/
def pfT (DL : L64AccData) (wx : ℕ) : ℕ :=
  if (l64AccKer DL wx).1 < (l64AccKer DL wx).2 then (l64AccKer DL wx).2 - (l64AccKer DL wx).1
  else (l64AccKer DL wx).1 - (l64AccKer DL wx).2

/-- What the word program needs: the log2 kernel's bound on `|w|`, `y`'s exponent in
`[851, 1171)`, and `Q < 2^139`. -/
def PfPre (DL : L64AccData) (wx wy : ℕ) : Prop :=
  (l64W ((l64AccRed wx).2.2 * DL.Rn.getD (l64AccRed wx).2.1 0)).1 ≤ 2 ^ 120 ∧
    851 ≤ wy % 2 ^ 63 / 2 ^ 52 ∧ wy % 2 ^ 63 / 2 ^ 52 < 1171 ∧ pfQ (pfT DL wx) wy < 2 ^ 139

/-- The accurate path, from the words `xb` of `wx` and `yb` of `wy`. -/
def gPowf (DL : L64AccData) (DE : A64Data) (xb yb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Accurate path of powf. First log2|x|, by the reduction of the binary64 log2."
    (gRed xb)
  let k ⇐ Gen.noted "Its kernel: two multiword numbers S1, S2 with (S1 - S2)/2^256 = log2|x|."
    (Mathri.Log2.gKer DL r.1 r.2.1 r.2.2)
  let d ⇐ Gen.noted "T = |S1 - S2|, and the sign of log2|x|."
    (gDiff k.2.2.1 k.2.2.2 k.1 k.2.1)
  let c ⇐ gCst
  let Q ⇐ Gen.noted "\nQ = floor(|y| * log2|x| * 2^128), the product t = y*log2|x|."
    (gQ c d.2 yb)
  let Y ⇐ Gen.noted "Y = (t + 2048) * 2^128, so that it is positive."
    (gY c d.1 yb Q)
  let o ⇐ Gen.noted "\nThen 2^t: split Y into the exponent and the fraction, as in exp2."
    (gSplit Y)
  let R ⇐ Gen.noted "The accurate kernel of exp2 on the fraction: 2^frac = 1 + R/2^128."
    (Mathri.Exp2.gKer DE o.1 o.2.1)
  gOut32 c R o.2.2

private theorem pfY_eq (DL : L64AccData) (wx wy : ℕ) :
    pfY DL wx wy = if decide ((l64AccKer DL wx).1 < (l64AccKer DL wx).2) = decide (2 ^ 63 ≤ wy) then
      2 ^ 139 + pfQ (pfT DL wx) wy else 2 ^ 139 - pfQ (pfT DL wx) wy := rfl

private theorem pfAcc_eq (DL : L64AccData) (DE : A64Data) (wx wy : ℕ) :
    pfAcc DL DE wx wy = pfOut (2 ^ 128 + Mathri.Exp2.a64R DE (pfY DL wx wy / 2 ^ 122 % 64)
      (pfY DL wx wy % 2 ^ 122)) (pfY DL wx wy / 2 ^ 128) := rfl

/-- **The accurate path as a word program.** -/
private theorem gPowf_spec {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {DE : A64Data} (hE : A64LinOK DE = true) {xb yb wx wy : ℕ}
    (hwx : wx < 2 ^ 64) (hwy : wy < 2 ^ 64) (hP : PfPre DL wx wy) :
    Spec ρ₀ (gPowf DL DE xb yb) (fun vs => Has vs xb (ow wx) ∧ Has vs yb (ow wy))
      (fun o vs => Has vs o (ow (pfAcc DL DE wx wy))) := by
  obtain ⟨ha, hE1, hE2, hQ⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds wx
  unfold gPowf
  refine Spec.start fun vs0 ⟨hx, hy⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hwx) (fun vs hv => hx.mono hv) fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (Mathri.Log2.gKer_spec ρ₀ hL hH hK hJ hZ ha)
    (fun vs hv => ⟨hr1.mono hv, hr2.mono hv, hr3.mono hv⟩)
    fun k vs2 e2 ⟨hk1, hk2, hk3, hk4, hk5, hk6, hm, hone⟩ => ?_
  rw [← l64AccKer_S] at hk3 hk6
  refine Spec.gen_step (gDiff_spec ρ₀ (S1v := (l64AccKer DL wx).1) (S2v := (l64AccKer DL wx).2) hk2 hk5)
    (fun vs hv => ⟨hm.mono hv, hone.mono hv, Limbs.mono hk1 hv, by rw [lval_mono hk1 hv, hk3],
      Limbs.mono hk4 hv, by rw [lval_mono hk4 hv, hk6]⟩)
    fun d vs3 e3 ⟨hs, hT1, hT2, hT3⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs4 e4 hc => ?_
  have hTv : LV vs4 d.2 9 (pfT DL wx) := ⟨Limbs.mono hT1 e4, hT2, by rw [lval_mono hT1 e4, hT3]; rfl⟩
  refine Spec.gen_step (gQ_spec ρ₀ (c := c) hwy hE1 hE2)
    (fun vs hv => ⟨hc.mono hv, hTv.mono hv, hy.mono (by ext_tac)⟩) fun Q vs5 e5 hQv => ?_
  rw [Nat.mod_eq_of_lt (by omega)] at hQv
  refine Spec.gen_step (gY_spec ρ₀ (c := c) (b := decide ((l64AccKer DL wx).1 < (l64AccKer DL wx).2))
      hwy (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), by simpa using hs.mono (by ext_tac), hy.mono (by ext_tac),
      hQv.mono hv⟩)
    fun Y vs6 e6 hY => ?_
  simp only [decide_eq_true_eq] at hY; rw [← pfY_eq] at hY
  set YV := pfY DL wx wy with hYV
  have hYlt : YV < 2 ^ 140 := by
    rw [hYV, pfY_eq]; split_ifs <;> omega
  refine Spec.gen_step (gSplit_spec ρ₀ Y hYlt.le) (fun vs hv => ⟨Limbs.mono hY.1 hv, hY.2.1,
      by rw [lval_mono hY.1 hv]; exact hY.2.2⟩)
    fun o vs7 e7 ⟨hU1, hU2, hU3, hi0, hie0⟩ => ?_
  refine Spec.gen_step (Mathri.Exp2.gKer_spec ρ₀ hE hU2 (Nat.mod_lt _ (by norm_num)))
    (fun vs hv => ⟨Limbs.mono hU1 hv, by rw [lval_mono hU1 hv, hU3]; exact Nat.mod_lt _ (by positivity),
      hi0.mono hv⟩)
    fun R vs8 e8 ⟨hR1, hR2, hR3, hR4⟩ => ?_
  rw [lval_mono hU1 e8, hU3] at hR3
  have hRv : LV vs8 R 6 (Mathri.Exp2.a64R DE (YV / 2 ^ 122 % 64) (YV % 2 ^ 122)) := ⟨hR1, hR2, hR3⟩
  refine Spec.last (gOut32_spec ρ₀ (c := c) (by rw [← hR3]; exact hR4)
      (IE := YV / 2 ^ 128) (by omega))
    (fun vs hv => ⟨hc.mono (by ext_tac), hRv.mono hv, hie0.mono (by ext_tac)⟩) fun o vs _ h => ?_
  rw [pfAcc_eq, ← hYV]; exact h

/-! ## MathriIR -/

/-- The accurate path on the input words `inp 0` (`wx`) and `inp 1` (`wy`). -/
def gPowfX (DL : L64AccData) (DE : A64Data) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let yb ⇐ Gen.emit (.inp 1)
  gPowf DL DE xb yb

/-- The accurate path of `powf` as MathriIR, on the two words on top of the context. -/
def pfAccIR (DL : L64AccData) (DE : A64Data) (Γ : List Ty) : Exp Γ .u32 :=
  Lin.compile (fun _ e => .trunc e) Γ (gPowfX DL DE 0).1 (gPowfX DL DE 0).2

private theorem pfAcc_lt (DL : L64AccData) (DE : A64Data) (wx wy : ℕ) : pfAcc DL DE wx wy < 2 ^ 32 := by
  have : pfAcc DL DE wx wy ≤ 0x7f800000 := by unfold pfAcc pfOut; exact min_le_right _ _
  omega

/-- **The accurate path of `powf` in MathriIR**: on the words `wx`, `wy` on top of the context,
under `PfPre`, the word `pfAcc`. -/
theorem pfAccIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {DE : A64Data} (hE : A64LinOK DE = true) {Γ : List Ty} (ρ : Env Γ)
    {wx wy : BitVec 64} (h0 : ρ.word 0 = wx) (h1 : ρ.word 1 = wy) (hP : PfPre DL wx.toNat wy.toNat) :
    (pfAccIR DL DE Γ).evalP pool ρ = BitVec.ofNat 32 (pfAcc DL DE wx.toNat wy.toNat) := by
  have hv := pfAcc_lt DL DE wx.toNat wy.toNat
  have hS : Spec ρ (gPowfX DL DE) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (pfAcc DL DE wx.toNat wy.toNat))) := by
    unfold gPowfX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wy) (fun _ _ => by rw [← h1]; rfl) fun yb vs2 e2 hyb => ?_
    have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
    exact Spec.last (gPowf_spec ρ hL hH hE wx.isLt wy.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac), by rw [ow']; exact hyb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gPowfX DL DE 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold pfAccIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => .trunc e) G.1 G.2
    (· = BitVec.ofNat 32 (pfAcc DL DE wx.toNat wy.toNat))
    fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, ow_toNat (lt_of_lt_of_le hv (by norm_num)), BitVec.toNat_ofNat]

set_option compiler.extract_closed false in
/-- The accurate path of `powf` as the cold C function `powf_accurate`, on the words of `x` and `y`
(pushed last first, so that `wx` is `inp 0`). -/
def pfAccCall (DL : L64AccData) (DE : A64Data) {Γ : List Ty} (ex ey : Exp Γ .u64) : Exp Γ .u32 :=
  .call (ps := [.u64, .u64]) (params := ["wy", "wx"]) "powf_accurate" .cold
    (pfAccIR DL DE [.u64, .u64])
    (.tcons ey (.tcons ex .tnil))

private theorem pfAccCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {DL : L64AccData} (hL : L64LinOK DL = true)
    (hH : l64HorOK DL.C = true) {DE : A64Data} (hE : A64LinOK DE = true) {Γ : List Ty} (ρ : Env Γ)
    (ex ey : Exp Γ .u64) (hP : PfPre DL (ex.evalP pool ρ).toNat (ey.evalP pool ρ).toNat) :
    (pfAccCall DL DE ex ey).evalP pool ρ =
      BitVec.ofNat 32 (pfAcc DL DE (ex.evalP pool ρ).toNat (ey.evalP pool ρ).toNat) := by
  unfold pfAccCall
  simp only [Exp.evalP]
  exact pfAccIR_eval pool hL hH hE _ rfl rfl hP

end Mathri.Pow
