/-
The small accurate path of the correctly rounded binary64 `log2p1` in MathriIR (`accSIR`): on the
word of `x` on top of the context, the binary64 of word `lpAccS D.C w`, which is `RN(log2(1 + x))`
for finite nonzero `|x| < 2^-8` (`accSIR_spec`).
-/
module

public import Mathri.Log2p1.F64.CR.LinSmall
public import Mathri.Log2p1.F64.CR.AccSmall
public import Mathri.IR.LinInline
import Mathri.Log2.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.IR.Lin Mathri.Log2 Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- The small accurate path on the input word `inp 0`. -/
def gAccSX (C : List ℕ) : Gen ℕ := do
  let wb ⇐ Gen.emit (.inp 0)
  gAccS C wb

/-- The small accurate path as MathriIR, on the word on top of the context. -/
def accSIR (C : List ℕ) (Γ : List Ty) : Exp Γ .f64 :=
  Lin.compile (fun _ e => .ofBits64 e) Γ (gAccSX C 0).1 (gAccSX C 0).2

/-- **The small accurate path in MathriIR** computes `lpAccS` under `LpSPre`. -/
theorem accSIR_eval (pool : ℕ → FloatLib.Floats.Binary32) {C : List ℕ} {Γ : List Ty} (ρ : Env Γ)
    {w : BitVec 64} (h0 : ρ.word 0 = w) (hP : LpSPre C w.toNat) :
    (accSIR C Γ).evalP pool ρ = ExecFloat.Binary.ofNatBits (lpAccS C w.toNat % 2 ^ 64) := by
  have ow' : ∀ w : BitVec 64, ow w.toNat = w := fun w => BitVec.eq_of_toNat_eq (ow_toNat w.isLt)
  have hS : Spec ρ (gAccSX C) (fun vs => vs = [])
      (fun o vs => Has vs o (ow (lpAccS C w.toNat))) := by
    unfold gAccSX
    refine Spec.start fun vs0 _ => ?_
    refine Spec.emit_step (w := w) (fun _ _ => by rw [← h0]; rfl) fun wb vs1 e1 hwb => ?_
    exact Spec.last (gAccS_spec ρ w.isLt hP) (fun vs hv => by rw [ow']; exact hwb.mono hv)
      fun _ _ _ h => h
  generalize hG : gAccSX C 0 = G
  have hS0 := hS [] rfl
  rw [List.length_nil, hG] at hS0
  obtain ⟨ws, hrun, hhas⟩ := hS0
  unfold accSIR
  rw [hG]
  refine Lin.compile_spec pool ρ (fun _ e => .ofBits64 e) G.1 G.2
    (· = ExecFloat.Binary.ofNatBits (lpAccS C w.toNat % 2 ^ 64)) fun Γ' ρ' e hrel => ?_
  simp only [Exp.evalP]
  rw [List.nil_append] at hrun hhas
  rw [hrel, hrun, hhas.2, BitVec.toNat_ofNat]

/-- The first coefficient is near `2^127/log 2`. -/
private theorem c1_bounds {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true) :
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

/-- What the word program needs holds on the word of a finite `x`, `|x| < 2^-8`. -/
theorem lpSPre_of {W : L64Words} {D : L64AccData} (hD : L64AccOK W D = true)
    (hL : L64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h8 : |val x| < 1 / 2 ^ 8) :
    LpSPre D.C (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨c1, c2⟩ := c1_bounds hD
  refine ⟨(L64AccOK_spec hD).2.2.2.2.2.2, (L64LinOK_spec hL).2, c1, c2, fun hE => ?_⟩
  exact (lpNorm_full hD hx hE h8).1

/-- **The small accurate path in MathriIR is `RN(log2(1 + x))`** (axiom `Mathri.TMD.log2p1_tmd`)
on the word of a finite nonzero `x`, `|x| < 2^-8`. -/
theorem accSIR_spec (pool : ℕ → FloatLib.Floats.Binary32) {W : L64Words} {D : L64AccData}
    (hD : L64AccOK W D = true) (hL : L64LinOK D = true) {Γ : List Ty} (ρ : Env Γ) {x : Binary64}
    (hx : Fin64 x) (h0 : val x ≠ 0) (h8 : |val x| < 1 / 2 ^ 8)
    (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) :
    Fin64 ((accSIR D.C Γ).evalP pool ρ) ∧
      val ((accSIR D.C Γ).evalP pool ρ) = Model.roundAt fmt (log2p1R (val x)) := by
  have t0 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  rw [accSIR_eval pool ρ hw (by rw [t0]; exact lpSPre_of hD hL hx h8), t0]
  obtain ⟨hf, hv⟩ := lpAccS_spec hD hx h0 h8
  have hlt : lpAccS D.C (ExecFloat.Binary.toNatBits x) < 2 ^ 64 :=
    lpAccS_lt (toNatBits_lt64 x) (lpSPre_of hD hL hx h8)
  rw [Nat.mod_eq_of_lt hlt]
  exact ⟨hf, hv⟩

end Mathri.Log2p1
