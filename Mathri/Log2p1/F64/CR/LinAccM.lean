/-
The main accurate path of the correctly rounded binary64 `log2p1` in MathriIR (`accMIR`): on the
words of `X` and `T` on top of the context, the binary64 of word `lpAccM D wX wT`, which is
`RN(log2(1 + x))` for `(X, T) = log1pT x`, `|x| ≥ 2^-8` (`accMIR_spec`).
-/
module

public import Mathri.Log2p1.F64.CR.LinMain
public import Mathri.Log2p1.F64.CR.AccMain
public import Mathri.IR.LinInline

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.IR.Lin Mathri.Log2 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The main accurate path on the input words `inp 0` (`X`) and `inp 1` (`T`). -/
def gAccMX (D : L64AccData) : Gen ℕ := do
  let xb ← Gen.emit (.inp 0)
  let tb ← Gen.emit (.inp 1)
  gAccM D xb tb

/-- The main accurate path as MathriIR, on the two words on top of the context. -/
def accMIR (D : L64AccData) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccMX D 0).1 (gAccMX D 0).2

/-- **The main accurate path in MathriIR** computes `lpAccM` under `LpMPre`. -/
theorem accMIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {D : L64AccData} (hD : L64LinOK D = true)
    (hH : l64HorOK D.C = true) {Γ : List Ty} (ρ : Env Γ) {wx wt : BitVec 64} (h0 : ρ.word 0 = wx)
    (h1 : ρ.word 1 = wt) (hP : LpMPre D wx.toNat wt.toNat) :
    (accMIR D Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lpAccM D wx.toNat wt.toNat) := by
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  have hS : Spec ρ (gAccMX D) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lpAccM D wx.toNat wt.toNat)) ∧ lpAccM D wx.toNat wt.toNat < 2 ^ 64) := by
    unfold gAccMX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := wx) (fun _ _ => by rw [← h0]; rfl) fun xb vs1 e1 hxb => ?_
    refine Spec.emit_step (w := wt) (fun _ _ => by rw [← h1]; rfl) fun tb vs2 e2 htb => ?_
    exact Spec.last (gAccM_spec ρ hD hH wx.isLt wt.isLt hP)
      (fun vs hv => ⟨by rw [ow']; exact hxb.mono (by ext_tac), by rw [ow']; exact htb.mono hv⟩)
      fun _ _ _ h => h
  generalize hG : gAccMX D 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas, hlt⟩ := hS0
  unfold accMIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lpAccM D wx.toNat wt.toNat)) fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- What the word program needs holds on the words of `log1pT x`, `|x| ≥ 2^-8`. -/
theorem lpMPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hTab : lpTabOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h8 : 1 / 2 ^ 8 ≤ |val x|) :
    LpMPre D (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
      (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2) := by
  have h := lpAccM_err hI hD hTab hx h1 h8 (word_normal (le_trans (by norm_num) h8))
  have hg := lpMOK_gap h
  obtain ⟨ha, hE, -, -, -, -⟩ := h
  obtain ⟨-, hJ, -⟩ := l64AccRed_bounds (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
  exact ⟨ha, hE, ((lpTabOK_spec hTab).2 _ hJ).2.1, Or.inr hg⟩

/-- **The main accurate path in MathriIR is `RN(log2(1 + x))`** (axiom `Mathri.TMD.log2p1_tmd`)
on the words of `log1pT x`, for finite `x ≥ -1 + 2^-53`, `|x| ≥ 2^-8`. -/
theorem accMIR_spec (pool : ℕ → FloatLib.Floats.Binary32) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {D : L64AccData} (hD : L64AccOK W D = true) (hL : L64LinOK D = true) (hTab : lpTabOK D = true)
    {Γ : List Ty} (ρ : Env Γ) {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (h8 : 1 / 2 ^ 8 ≤ |val x|)
    (h0 : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1))
    (h1' : ρ.word 1 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2)) :
    Fin64 ((accMIR D Γ).evalP pool ρ) ∧
      val ((accMIR D Γ).evalP pool ρ) = Model.roundAt fmt (log2p1R (val x)) := by
  have hH := (L64AccOK_spec hD).2.2.2.2.2.2
  have t0 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)).toNat =
      ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  have t1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2)).toNat =
      ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  rw [accMIR_eval pool hL hH ρ h0 h1' (by rw [t0, t1]; exact lpMPre_of hI hD hTab hx h1 h8), t0, t1]
  exact lpAccM_spec hI hD hTab hx h1 h8

end Mathri.Log2p1
