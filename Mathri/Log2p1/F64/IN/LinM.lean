/-
The accurate paths of the binary64 `log2p1_in` in MathriIR:

* `gAccMZ`: `cr`'s main accurate path (`Mathri.Log2p1.gAccM`) with `log2_in`'s truncating output
  (`Mathri.Log2.gFinZ`), the word `lpAccMZ D wX wT`; `accMZIR` on the words of `X` and `T`;
* `accSZIR`: the small accurate path `gAccSZ` on the word of `x`.

`accSZF_spec`, `accMZF_spec`: as cold calls (on a context of their own) they give strict
truncations of `log2(1 + x)` (axiom `Mathri.TMD.log2p1_in_tmd`).
-/
module

public import Mathri.Log2p1.F64.CR.LinAccM
public import Mathri.Log2p1.F64.CR.LinAccS
public import Mathri.Log2p1.F64.IN.LinS
public import Mathri.Log2p1.F64.IN.AccM
public import Mathri.Log2.F64.IN.LinOut
public import Mathri.IR.LinInline
import Mathri.Log2.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.IR.Lin Mathri.Log2 Mathri.Exp2 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The main accurate path of `_in`, from the words `xb` of `X` and `tb` of `T`. -/
def gAccMZ (D : L64AccData) (xb tb : ℕ) : Gen ℕ := do
  let r ⇐ Gen.noted "Truncating accurate path: reduce X as log2 does."
    (gRed xb)
  let c ⇐ gCst
  let w ⇐ Gen.noted "\n(a, neg) = |w| * 2^128 and its sign, w the reduced argument with T."
    (gWT c D.Rn r.1 r.2.1 r.2.2 tb)
  let k ⇐ Gen.noted "\nS1 - S2 ~ log2(1 + x) * 2^256, then truncate."
    (gKerA D c r.1 r.2.1 w.1 w.2)
  gFinZ c.1 c.2.1 k.1 k.2

/-- **The main accurate path as a word program.** -/
theorem gAccMZ_spec (ρ₀ : Env Γ₀) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {xb tb WX WT : ℕ} (hWX : WX < 2 ^ 64) (hWT : WT < 2 ^ 64)
    (hP : LpMPre D WX WT) :
    Spec ρ₀ (gAccMZ D xb tb) (fun vs => Has vs xb (ow WX) ∧ Has vs tb (ow WT))
      (fun o vs => Has vs o (ow (lpAccMZ D WX WT))) := by
  obtain ⟨ha, hE, hRn, hT⟩ := hP
  obtain ⟨hK, hJ, hZ⟩ := l64AccRed_bounds WX
  have hA : lpAccMZ D WX WT = l64OutZ (lpS D (l64AccRed WX).1 (l64AccRed WX).2.1 (lpAW D WX WT)).1
      (lpS D (l64AccRed WX).1 (l64AccRed WX).2.1 (lpAW D WX WT)).2 := by unfold lpAccMZ; rfl
  have hAWe : lpAW D WX WT = lpW64 ((l64AccRed WX).2.2 * D.Rn.getD (l64AccRed WX).2.1 0)
      (lpTq (D.Rn.getD (l64AccRed WX).2.1 0) (l64AccRed WX).1 WT) (decide (WT / 2 ^ 63 = 1)) := by
    unfold lpAW; rfl
  rw [hA, hAWe]
  rw [hAWe] at ha hT
  unfold gAccMZ
  refine Spec.start fun vs0 ⟨hx, ht⟩ => ?_
  refine Spec.gen_step (gRed_spec ρ₀ hWX) (fun vs hv => hx.mono hv)
    fun r vs1 e1 ⟨hr1, hr2, hr3⟩ => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs2 e2 hc => ?_
  refine Spec.gen_step (gWT_spec ρ₀ (c := c) (Rn := D.Rn) hJ hZ hRn hK hWT hE ha)
    (fun vs hv => ⟨hc.mono hv, hr1.mono (by ext_tac), hr2.mono (by ext_tac), hr3.mono (by ext_tac),
      ht.mono (by ext_tac)⟩)
    fun w vs3 e3 ⟨hw1, hw2⟩ => ?_
  revert ha hT hw1 hw2
  generalize lpW64 ((l64AccRed WX).2.2 * D.Rn.getD (l64AccRed WX).2.1 0)
      (lpTq (D.Rn.getD (l64AccRed WX).2.1 0) (l64AccRed WX).1 WT) (decide (WT / 2 ^ 63 = 1)) = q
  obtain ⟨AV, nb⟩ := q
  intro ha hT hw1 hw2
  refine Spec.gen_step (gKerA_spec ρ₀ hD hH (c := c) (AV := AV) (nb := nb) hK hJ ha)
    (fun vs hv => ⟨hc.mono (by ext_tac), hr1.mono (by ext_tac), hr2.mono (by ext_tac), hw1.mono hv,
      hw2.mono hv⟩)
    fun k vs4 e4 ⟨hk1, hk2⟩ => ?_
  refine Spec.last (gFinZ_spec ρ₀ hk1.2.1 hk2.2.1 hT)
    (fun vs hv => ⟨hc.1.mono (by ext_tac), hc.2.1.mono (by ext_tac), Limbs.mono hk1.1 hv,
      by rw [lval_mono hk1.1 hv, hk1.2.2], Limbs.mono hk2.1 hv, by rw [lval_mono hk2.1 hv, hk2.2.2]⟩)
    fun o vs hv h => h


/-! ## MathriIR -/

/-- The main accurate path of `_in` on the input words `inp 0` (`X`) and `inp 1` (`T`). -/
def gAccMZX (D : L64AccData) : Gen ℕ := do
  let xb ⇐ Gen.emit (.inp 0)
  let tb ⇐ Gen.emit (.inp 1)
  gAccMZ D xb tb

/-- The main accurate path of `_in` as MathriIR, on the two words on top of the context. -/
def accMZIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccMZX D 0).1 (gAccMZX D 0).2

theorem accMZIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {wx wt : BitVec 64} (h0 : ρ.word 0 = wx)
    (h1 : ρ.word 1 = wt) (hP : LpMPre D wx.toNat wt.toNat) (hlt : lpAccMZ D wx.toNat wt.toNat < 2 ^ 64) :
    (accMZIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lpAccMZ D wx.toNat wt.toNat) := by
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  have hS : Spec ρ (gAccMZX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lpAccMZ D wx.toNat wt.toNat))) := by
    unfold gAccMZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wt) (fun _ _ => by rw [← h1]; rfl) fun tb vs2 e2 htb => ?_
    exact Spec.last (gAccMZ_spec ρ hD hH wx.isLt wt.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac), by rw [ow']; exact htb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gAccMZX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold accMZIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lpAccMZ D wx.toNat wt.toNat)) fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- The small accurate path of `_in` on the input word `inp 0`. -/
def gAccSZX (C : List ℕ) : Gen ℕ := do
  let wb ⇐ Gen.emit (.inp 0)
  gAccSZ C wb

/-- The small accurate path of `_in` as MathriIR, on the word on top of the context. -/
def accSZIR (C : List ℕ) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccSZX C 0).1 (gAccSZX C 0).2

theorem accSZIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {C : List ℕ} {Γ : List Ty} (ρ : Env Γ)
    {w : BitVec 64} (h0 : ρ.word 0 = w) (hP : LpSPre C w.toNat) (hlt : lpAccSZ C w.toNat < 2 ^ 64) :
    (accSZIR C Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lpAccSZ C w.toNat) := by
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  have hS : Spec ρ (gAccSZX C) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lpAccSZ C w.toNat))) := by
    unfold gAccSZX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := w) (fun _ _ => by rw [← h0]; rfl) fun wb vs1 e1 hwb => ?_
    exact Spec.last (gAccSZ_spec ρ w.isLt hP) (fun vs hv => by rw [ow']; exact hwb.mono hv)
      fun _ _ _ h => h
  generalize hG : gAccSZX C 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold accSZIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lpAccSZ C w.toNat)) fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- The first coefficient is near `2^127/log 2`. -/
private theorem c1_boundsZ {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) :
    D.C.getD 0 0 < 2 ^ 130 ∧ 2 ≤ D.C.getD 0 0 := by
  obtain ⟨-, -, -, -, -, hC, -⟩ := L64AccOK_spec hD
  have hC1' := l64CoefOK_spec (by norm_num) (hC 0 (by norm_num))
  have hC1 : |(D.C.getD 0 0 : ℝ) - 2 ^ 127 / Real.log 2| ≤ 1 := by simpa using hC1'
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [hl1]
  have b1 : (2 : ℝ) ^ 127 / Real.log 2 < 2 ^ 129 := by
    rw [div_lt_iff₀ hL0]; nlinarith only [hl1]
  have b2 : (2 : ℝ) ^ 127 ≤ 2 ^ 127 / Real.log 2 := by
    rw [le_div_iff₀ hL0]; nlinarith only [hl2]
  have := abs_le.1 hC1
  constructor
  · have : (D.C.getD 0 0 : ℝ) < 2 ^ 130 := by linarith only [this.2, b1]
    exact_mod_cast this
  · have : (2 : ℝ) ≤ D.C.getD 0 0 := by linarith only [this.1, b2]
    exact_mod_cast this

/-- What the word program needs holds on the word of a finite `x`, `|x| < 2^-8` (without the axiom
of `cr`, unlike `lpSPre_of`). -/
theorem lpSPreZ_of {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h8 : |val x| < 1 / 2 ^ 8) :
    LpSPre D.C (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨c1, c2⟩ := c1_boundsZ hD
  refine ⟨(L64AccOK_spec hD).2.2.2.2.2.2, (L64LinOK_spec hL).2, c1, c2, fun hE => ?_⟩
  obtain ⟨⟨-, h1, h2, h3, h4⟩, -⟩ := lpNormCoreZ hD hx hE h8
  exact ⟨h1, h2, h3, h4⟩

/-! ## As cold calls -/

/-- The small accurate path of `_in` on a word, as its cold call computes it. -/
def accSZF (C : List ℕ) (w : BitVec 64) : Binary64 :=
  (accSZIR C [.u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- The main accurate path of `_in` on the words of `T` and `X`, as its cold call computes it. -/
def accMZF (D : L64AccData) (wT wX : BitVec 64) : Binary64 :=
  (accMZIR D [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons wX (.cons wT .nil))

/-- **The small accurate path of `_in` is a strict truncation** of `log2(1 + x)` on the word of a
finite nonzero `x`, `|x| < 2^-8`. -/
theorem accSZF_spec {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (h8 : |val x| < 1 / 2 ^ 8) :
    TruncOK (accSZF D.C (bits64 x)) (log2p1R (val x)) := by
  obtain ⟨hlt, ht⟩ := lpAccSZ_spec hD hx h0 h8
  unfold accSZF
  rw [accSZIR_eval _ _ (Lin.word_cons_zero _ _) (by rw [sp64_bits]; exact lpSPreZ_of hD hL hx h8)
    (by rw [sp64_bits]; exact hlt), sp64_bits]
  exact ht

/-- **The main accurate path of `_in` is a strict truncation** of `log2(1 + x)` on the words of
`T` and `X`, for finite `x ≥ -1 + 2^-53`, `|x| ≥ 2^-8`, off the `2^n - 1`. -/
theorem accMZF_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true)
    {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h8 : 1 / 2 ^ 8 ≤ |val x|)
    (hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) :
    TruncOK (accMZF D (bits64 (Mathri.Log1p.log1pT x).2) (bits64 (Mathri.Log1p.log1pT x).1))
      (log2p1R (val x)) := by
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  obtain ⟨hlt, ht⟩ := lpAccMZ_spec hI hD hTab hx h1 h8 hne
  unfold accMZF
  rw [accMZIR_eval _ hL hH _ (Lin.word_cons_zero _ _) (by rw [Lin.word_cons_succ, Lin.word_cons_zero])
    (by rw [sp64_bits, sp64_bits]; exact lpMPre_of hI hD hTab hx h1 h8)
    (by rw [sp64_bits, sp64_bits]; exact hlt), sp64_bits, sp64_bits]
  exact ht

end Mathri.Log2p1
