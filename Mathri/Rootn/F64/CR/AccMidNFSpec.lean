/-
**The accurate word of `rootn` with the FMA-free mid path in front** (`rtAccMIR`, `rtMidNIR`):
`Mathri.Rootn.AccMidSpec` for the FMA-free mid path, under the same names with `MN`/`InMN`.
`rtDN_mid` (`AccMidSpec`) gives the mid path's hypothesis on the word of `RN(|n|)`.
-/
module

public import Mathri.Rootn.F64.CR.AccMidNFWord
public import Mathri.Rootn.F64.CR.AccMidSpec
public import Mathri.Rootn.F64.CR.Acc4
public import Mathri.Rootn.F64.CR.Side4
public import Mathri.Rootn.F64.CR.Fn
import Mathri.F64.Cvt
import Mathri.F64.EFT
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l64AccW l2TabOKG DdWords ddQOK)
open Mathri.Exp2 (E64Words E64Inst)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## `rootn_cr` -/

section
variable (pool : ℕ → Binary32)

/-- **The accurate word of `rootn_cr` with the mid path in front.** -/
noncomputable def rtAccMN4W (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (W n dw qw : BitVec 64) : BitVec 64 :=
  if rtMidWN L E Q W n dw = wUnd then rtAcc4W pool side4IR D W n dw qw else rtMidWN L E Q W n dw

/-- The wrapped program computes `rtAccMN4W`, where `rtAcc4IR` computes `rtAcc4W`. -/
theorem rtAccMN4IR_eval (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (W n dw qw : BitVec 64)
    (h : (rtAcc4IR D side4IR).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAcc4W pool side4IR D W n dw qw) :
    (rtAccMIR nm na (rtMidNIR L E Q) (rtAcc4IR D side4IR)).evalP pool
        (.cons W (.cons n (.cons dw (.cons qw .nil)))) = rtAccMN4W pool L E Q D W n dw qw := by
  rw [rtAccMIR_eval]
  unfold rtAccMW rtAccMN4W
  dsimp only
  rw [rtMidNIR_eval, h]
  simp only [decide_eq_true_eq]

/-- **The wrapped word is `RN(a^(1/n))`** unless it is `wUnd`. -/
theorem rtAccMN4_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|)
    (hne : rtAccMN4W pool L E Q D (ow (l64AccW x)) n dw qw ≠ wUnd) :
    RN64 (ExecFloat.Binary.ofNatBits (rtAccMN4W pool L E Q D (ow (l64AccW x)) n dw qw).toNat)
      (val x ^ ((1 : ℝ) / n.toInt)) := by
  have hn0 : n.toInt ≠ 0 := by
    intro h
    have : n = 0#64 := BitVec.eq_of_toInt_eq (by rw [h]; rfl)
    have h1 := hw.1
    rw [this] at h1
    exact absurd h1 (by decide)
  unfold rtAccMN4W at hne ⊢
  by_cases hm : rtMidWN L E Q (ow (l64AccW x)) n dw = wUnd
  · rw [ite_eq_left hm] at hne ⊢
    exact rtAcc4_spec pool hI hDL hD hRn hx hpos hw hne
  · rw [ite_eq_right hm] at hne ⊢
    exact rtMidN_spec hI htab hE hQ hx hpos hn0 hdw hm

/-- **`n = -4` never leaves `wUnd`**, and elsewhere `wUnd` comes from `rtAcc`. -/
theorem rtAccMN4_und {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {Q : DdWords} {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hu : rtAccMN4W pool L E Q D (ow (l64AccW x)) n dw qw = wUnd) :
    rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat = paUnd ∧ n.toInt ≠ -4 := by
  unfold rtAccMN4W at hu
  by_cases hm : rtMidWN L E Q (ow (l64AccW x)) n dw = wUnd
  · rw [ite_eq_left hm] at hu
    exact rtAcc4_und pool hI hDL hD hRn hx hpos hw hu
  · rw [ite_eq_right hm] at hu
    exact absurd hu hm

/-- The wrapped program never fails. -/
theorem rtAccMN4_nf (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccMIR nm na (rtMidNIR L E Q) (rtAcc4IR D side4IR)).failsP pool ρ = false := by
  match ρ with
  | .cons W (.cons n (.cons dw (.cons qw .nil))) =>
    rw [rtAccMIR_fails nm na pool W n dw qw (rtMidNIR_fails L E Q pool W n dw qw),
      rtAcc4IR_fails pool D (fun ρ => side4IR_fails pool ρ), Bool.and_false]

/-! ## `rootn_in` -/

/-- **The accurate word of `rootn_in` with the mid path in front.** -/
noncomputable def rtAccInMN4W (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (W n dw qw : BitVec 64) : BitVec 64 :=
  if rtMidInWN L E Q W n dw = wUnd then rtAccIn4W pool side4IR D W n dw qw
  else rtMidInWN L E Q W n dw

/-- The wrapped program computes `rtAccInMN4W`, where `rtAccIn4IR` computes `rtAccIn4W`. -/
theorem rtAccInMN4IR_eval (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords)
    (D : PAccData) (W n dw qw : BitVec 64)
    (h : (rtAccIn4IR D side4IR).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAccIn4W pool side4IR D W n dw qw) :
    (rtAccMIR nm na (rtMidInNIR L E Q) (rtAccIn4IR D side4IR)).evalP pool
        (.cons W (.cons n (.cons dw (.cons qw .nil)))) = rtAccInMN4W pool L E Q D W n dw qw := by
  rw [rtAccMIR_eval]
  unfold rtAccMW rtAccInMN4W
  dsimp only
  rw [rtMidInNIR_eval, h]
  simp only [decide_eq_true_eq]

/-- **The wrapped `_in` word**, as `rtAccIn4_spec`. -/
theorem rtAccInMN4_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|) :
    let w := rtAccInMN4W pool L E Q D (ow (l64AccW x)) n dw qw
    (w.toNat < 2 ^ 63 → InN64 w.toNat (val x ^ ((1 : ℝ) / n.toInt))) ∧
      (2 ^ 63 ≤ w.toNat → w.toNat = rtAccIn D (l64AccW x) n.toNat dw.toNat qw.toNat ∧
        (n.toInt = -4 → val x ^ ((1 : ℝ) / n.toInt) =
          val (ExecFloat.Binary.ofNatBits (w.toNat - 2 ^ 63) : Binary64))) := by
  intro w
  have hn0 : n.toInt ≠ 0 := by
    intro h
    have : n = 0#64 := BitVec.eq_of_toInt_eq (by rw [h]; rfl)
    have h1 := hw.1
    rw [this] at h1
    exact absurd h1 (by decide)
  by_cases hm : rtMidInWN L E Q (ow (l64AccW x)) n dw = wUnd
  · have e : w = rtAccIn4W pool side4IR D (ow (l64AccW x)) n dw qw := ite_eq_left hm
    rw [e]
    exact rtAccIn4_spec pool hI hDL hD hRn hx hpos hw
  · have e : w = rtMidInWN L E Q (ow (l64AccW x)) n dw := ite_eq_right hm
    have h := rtMidInN_spec hI htab hE hQ hx hpos hn0 hdw hm
    rw [e]
    exact ⟨fun _ => h.2, fun c => absurd h.1 (not_lt.2 c)⟩

/-- The wrapped `_in` program never fails. -/
theorem rtAccInMN4_nf (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccMIR nm na (rtMidInNIR L E Q) (rtAccIn4IR D side4IR)).failsP pool ρ = false := by
  match ρ with
  | .cons W (.cons n (.cons dw (.cons qw .nil))) =>
    rw [rtAccMIR_fails nm na pool W n dw qw (rtMidInNIR_fails L E Q pool W n dw qw),
      rtAccIn4IR_fails pool D (fun ρ => side4IR_fails pool ρ), Bool.and_false]

end

end Mathri.Rootn
