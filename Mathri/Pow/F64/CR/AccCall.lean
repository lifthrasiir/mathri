/-
The accurate path as the core calls it (`pcAcW`, `pcAcFails` around the word program `paAccIR`)
keeps what the core needs of it (`PcAcOK`), for an exact path `ex` that rounds `x^y` to nearest
where it does not fail:

* `pcWW_toNat`: the word the core passes is `l64AccW x`;
* `pcAccF_eq`: the program's word is `paAcc`'s (`PPre` from `l64AccLin_pre` and `paToff_err`);
* `pcAc_ok`: where that is `paUnd` the exact path decides.
-/
import Mathri.Pow.F64.CR.FnEval
import Mathri.Pow.F64.CR.Core
import Mathri.Pow.F64.CR.AccSpec
import Mathri.Pow.F64.CR.LinAcc

namespace Mathri.Pow

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 100000 in
/-- The word the core passes to the accurate path is `l64AccW x`. -/
theorem pcWW_toNat (ax : BitVec 64) : (pcWW ax).toNat = l64AccW (ofW64 ax) := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pcWW pcX l64AccW l64Pre
  simp only [hw]
  by_cases hc : ax.toNat < wMinN.toNat
  · simp only [hc, ite_true, decide_true]
  · simp only [hc, ite_false, decide_false, Bool.false_eq_true]

theorem ow_und {n : ℕ} (h : n < 2 ^ 64) : ow n = wUnd ↔ n = paUnd := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [ow_toNat h] at this
    rw [this]; rfl
  · intro e; rw [e]; rfl

/-- **The accurate path's word program** computes `paAcc` on the domain of the accurate path. -/
theorem pcAccF_eq (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 1100) :
    pcAccF pool (paAccIR D [.u64, .u64]) (pcWW ax) (word64 y) =
      ow (paAcc D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) := by
  have hW : (pcWW ax).toNat = l64AccW (ofW64 ax) := pcWW_toNat ax
  have hY : (word64 y).toNat = ExecFloat.Binary.toNatBits y := ux_toNatD y
  have hP : PPre D (pcWW ax).toNat (word64 y).toNat := by
    rw [hW, hY]
    refine ⟨by rw [hRn]; exact (l64AccLin_pre hI hDL hx hpos).1, hbe1, hbe2, ?_⟩
    exact (paToff_err hbe1 hbe2 (val_of_word' fy (by omega)) hyL
      (paLog_err hI hDL hD hRn hx hpos)).2
  rw [← hW, ← hY]
  exact paAccIR_eval pool hLin _ rfl rfl hP

/-- **The accurate path keeps what the core needs**, for an exact path that rounds to nearest where
it does not fail. -/
theorem pcAc_ok (pool : ℕ → Binary32) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    (hLin : paLinOK D = true) {ex : Exp [.f64, .u64] .u64}
    (hEx : ∀ ax y, Fin64 (ofW64 ax) → 0 < val (ofW64 ax) → Fin64 y →
      pcExFails pool ex ax y = false → RN64 (ofW64 (pcExF pool ex ax y)) (val (ofW64 ax) ^ val y)) :
    PcAcOK (pcAcW pool (paAccIR D [.u64, .u64]) ex) (pcAcFails pool (paAccIR D [.u64, .u64]) ex) := by
  intro ax y hx hpos fy hbe1 hbe2 hyL hf
  have hA := pcAccF_eq pool hI hDL hD hRn hLin hx hpos fy hbe1 hbe2 hyL
  unfold pcAcW pcAccM
  unfold pcAcFails pcAccFails at hf
  rw [hA] at hf ⊢
  by_cases hu : paAcc D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y) = paUnd
  · have e : ow (paAcc D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) = wUnd := by
      rw [hu]; rfl
    rw [ite_eq_left (decide_eq_true e)] at hf ⊢
    exact hEx ax y hx hpos fy hf
  obtain ⟨hlt, hrn⟩ := paAcc_spec hI hDL hD hRn hx hpos fy hbe1 hbe2 hyL hu
  have e : ¬ decide (ow (paAcc D (l64AccW (ofW64 ax)) (ExecFloat.Binary.toNatBits y)) = wUnd) = true :=
    fun h => hu ((ow_und hlt).1 (of_decide_eq_true h))
  rw [ite_eq_right e]
  show RN64 (ExecFloat.Binary.ofNatBits (ow _).toNat) _
  rwa [ow_toNat hlt]

end Mathri.Pow
