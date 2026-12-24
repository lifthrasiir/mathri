/-
**The accurate word of `rootn` with the mid path in front** (`rtAccMIR`, `rtMidIR`): the lemmas of
`Mathri.Rootn.Acc4` for `rtAcc4IR` and `rtAccIn4IR`, for the wrapped programs.

    rtAccM4W    `rtMidW`, or `rtAcc4W` where it is `wUnd`          (`rtAccM4IR_eval`)
    rtAccM4_spec, rtAccM4_und, rtAccM4_nf                          as `rtAcc4_spec`, …
    rtAccInM4W, rtAccInM4_spec, rtAccInM4_nf                       the same for `_in`

`rtDN_mid` gives the mid path's hypothesis on the word of `RN(|n|)`.
-/
module

public import Mathri.Rootn.F64.CR.AccMidWord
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

/-- **The mid path's hypothesis on `dw`**, for the word of `RN(|n|)`. -/
theorem rtDN_mid {n : BitVec 64} (h : (word64 (rtDN n)).toNat < w2p53.toNat) :
    val (ofW64 (word64 (rtDN n))) = |(n.toInt : ℝ)| := by
  have hlt := n.isLt
  have e1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  have e2 : n.toInt = if 2 * n.toNat < 2 ^ 64 then (n.toNat : ℤ) else (n.toNat : ℤ) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond n
  obtain ⟨m, hm⟩ : ∃ m : BitVec 64,
      m = if decide ((0x7fffffffffffffff#64).toNat < n.toNat) = true then 0#64 - n else n :=
    ⟨_, rfl⟩
  have key : (m.toInt = |n.toInt|) ∨ m.toInt = -2 ^ 63 := by
    by_cases c : (0x7fffffffffffffff#64).toNat < n.toNat
    · rw [ite_eq_left (decide_eq_true c)] at hm
      have hy : (0#64 - n).toNat = 2 ^ 64 - n.toNat := by
        rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero,
          Nat.mod_eq_of_lt (by omega)]
      by_cases h63 : n.toNat = 2 ^ 63
      · right
        rw [hm, BitVec.toInt_eq_toNat_cond, hy]
        split_ifs <;> omega
      · left
        rw [hm, BitVec.toInt_eq_toNat_cond, hy, e2,
          ite_eq_right (by omega : ¬ 2 * n.toNat < 2 ^ 64), abs_of_neg (by omega),
          ite_eq_left (by omega)]
        omega
    · rw [ite_eq_right (by simpa using c)] at hm
      left
      rw [hm, e2, ite_eq_left (by omega), abs_of_nonneg (by omega)]
  obtain ⟨fh, vh⟩ := cvt64_spec m
  have e : rtDN n = cvt64F m := by rw [hm]; rfl
  have ew : ofW64 (word64 (rtDN n)) = rtDN n := ofW64_word64 _
  rw [ew, e]
  have hw : ExecFloat.Binary.toNatBits (cvt64F m) < 0x4340000000000000 := by
    have : (word64 (rtDN n)).toNat = ExecFloat.Binary.toNatBits (cvt64F m) := by
      rw [e, word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    rw [this] at h; exact h
  have hsmall : |val (cvt64F m)| < 2 ^ 53 := by
    have := (word_cmp fh (c := 0x4340000000000000) (by norm_num)).1 (by omega)
    have e' : wordAbs 0x4340000000000000 = 2 ^ 53 := by unfold wordAbs; norm_num
    rwa [e'] at this
  have hpos : 0 ≤ val (cvt64F m) := (val_word_sign _ fh).1 (by omega)
  have g53 : OnGrid ((2 : ℝ) ^ 53) := by
    have := onGrid_of_int 1 53 (by norm_num) (by norm_num)
    rwa [Int.cast_one, one_mul] at this
  rcases key with k | k
  · have k' : (m.toInt : ℝ) = |(n.toInt : ℝ)| := by rw [k, Int.cast_abs]
    rw [vh, k'] at hsmall ⊢
    have h2 : |(n.toInt : ℝ)| < 2 ^ 53 := by
      by_contra c
      have := Model.roundAt_mono fmt (not_lt.1 c)
      rw [roundAt_of_onGrid g53] at this
      exact absurd (lt_of_le_of_lt (this.trans (le_abs_self _)) hsmall) (lt_irrefl _)
    have g : OnGrid (|(n.toInt : ℝ)|) := by
      have h3 : |n.toInt| < 2 ^ 53 := by
        rw [← Int.cast_abs] at h2; exact_mod_cast h2
      have := onGrid_of_int |n.toInt| 0 (by rwa [abs_abs]) (by norm_num)
      rwa [Int.cast_abs, zpow_zero, mul_one] at this
    exact roundAt_of_onGrid g
  · exfalso
    have k' : (m.toInt : ℝ) = -(2 ^ 63) := by rw [k]; norm_num
    rw [vh, k', Model.roundAt_neg_nearest] at hpos
    have g63 : OnGrid ((2 : ℝ) ^ 63) := by
      have := onGrid_of_int 1 63 (by norm_num) (by norm_num)
      rwa [Int.cast_one, one_mul] at this
    rw [roundAt_of_onGrid g63] at hpos
    have : (0 : ℝ) < 2 ^ 63 := by positivity
    linarith only [hpos, this]

/-! ## `rootn_cr` -/

section
variable (pool : ℕ → Binary32)

/-- **The accurate word of `rootn_cr` with the mid path in front.** -/
noncomputable def rtAccM4W (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (W n dw qw : BitVec 64) : BitVec 64 :=
  if rtMidW L E Q W n dw = wUnd then rtAcc4W pool side4IR D W n dw qw else rtMidW L E Q W n dw

/-- The wrapped program computes `rtAccM4W`, where `rtAcc4IR` computes `rtAcc4W`. -/
theorem rtAccM4IR_eval (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (W n dw qw : BitVec 64)
    (h : (rtAcc4IR D side4IR).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAcc4W pool side4IR D W n dw qw) :
    (rtAccMIR nm na (rtMidIR L E Q) (rtAcc4IR D side4IR)).evalP pool
        (.cons W (.cons n (.cons dw (.cons qw .nil)))) = rtAccM4W pool L E Q D W n dw qw := by
  rw [rtAccMIR_eval]
  unfold rtAccMW rtAccM4W
  dsimp only
  rw [rtMidIR_eval, h]
  simp only [decide_eq_true_eq]

/-- **The wrapped word is `RN(a^(1/n))`** unless it is `wUnd`. -/
theorem rtAccM4_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|)
    (hne : rtAccM4W pool L E Q D (ow (l64AccW x)) n dw qw ≠ wUnd) :
    RN64 (ExecFloat.Binary.ofNatBits (rtAccM4W pool L E Q D (ow (l64AccW x)) n dw qw).toNat)
      (val x ^ ((1 : ℝ) / n.toInt)) := by
  have hn0 : n.toInt ≠ 0 := by
    intro h
    have : n = 0#64 := BitVec.eq_of_toInt_eq (by rw [h]; rfl)
    have h1 := hw.1
    rw [this] at h1
    exact absurd h1 (by decide)
  unfold rtAccM4W at hne ⊢
  by_cases hm : rtMidW L E Q (ow (l64AccW x)) n dw = wUnd
  · rw [ite_eq_left hm] at hne ⊢
    exact rtAcc4_spec pool hI hDL hD hRn hx hpos hw hne
  · rw [ite_eq_right hm] at hne ⊢
    exact rtMid_spec hI htab hE hQ hx hpos hn0 hdw hm

/-- **`n = -4` never leaves `wUnd`**, and elsewhere `wUnd` comes from `rtAcc`. -/
theorem rtAccM4_und {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {Q : DdWords} {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hu : rtAccM4W pool L E Q D (ow (l64AccW x)) n dw qw = wUnd) :
    rtAcc D (l64AccW x) n.toNat dw.toNat qw.toNat = paUnd ∧ n.toInt ≠ -4 := by
  unfold rtAccM4W at hu
  by_cases hm : rtMidW L E Q (ow (l64AccW x)) n dw = wUnd
  · rw [ite_eq_left hm] at hu
    exact rtAcc4_und pool hI hDL hD hRn hx hpos hw hu
  · rw [ite_eq_right hm] at hu
    exact absurd hu hm

/-- The wrapped program never fails. -/
theorem rtAccM4_nf (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccMIR nm na (rtMidIR L E Q) (rtAcc4IR D side4IR)).failsP pool ρ = false := by
  match ρ with
  | .cons W (.cons n (.cons dw (.cons qw .nil))) =>
    rw [rtAccMIR_fails nm na pool W n dw qw (rtMidIR_fails L E Q pool W n dw qw),
      rtAcc4IR_fails pool D (fun ρ => side4IR_fails pool ρ), Bool.and_false]

/-! ## `rootn_in` -/

/-- **The accurate word of `rootn_in` with the mid path in front.** -/
noncomputable def rtAccInM4W (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (W n dw qw : BitVec 64) : BitVec 64 :=
  if rtMidInW L E Q W n dw = wUnd then rtAccIn4W pool side4IR D W n dw qw
  else rtMidInW L E Q W n dw

/-- The wrapped program computes `rtAccInM4W`, where `rtAccIn4IR` computes `rtAccIn4W`. -/
theorem rtAccInM4IR_eval (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords)
    (D : PAccData) (W n dw qw : BitVec 64)
    (h : (rtAccIn4IR D side4IR).evalP pool (.cons W (.cons n (.cons dw (.cons qw .nil)))) =
      rtAccIn4W pool side4IR D W n dw qw) :
    (rtAccMIR nm na (rtMidInIR L E Q) (rtAccIn4IR D side4IR)).evalP pool
        (.cons W (.cons n (.cons dw (.cons qw .nil)))) = rtAccInM4W pool L E Q D W n dw qw := by
  rw [rtAccMIR_eval]
  unfold rtAccMW rtAccInM4W
  dsimp only
  rw [rtMidInIR_eval, h]
  simp only [decide_eq_true_eq]

/-- **The wrapped `_in` word**, as `rtAccIn4_spec`. -/
theorem rtAccInM4_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData}
    (hDL : L64AccOK L DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {n dw qw : BitVec 64}
    (hw : RtWords (rtN n.toNat) dw.toNat qw.toNat)
    (hdw : dw.toNat < w2p53.toNat → val (ofW64 dw) = |(n.toInt : ℝ)|) :
    let w := rtAccInM4W pool L E Q D (ow (l64AccW x)) n dw qw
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
  by_cases hm : rtMidInW L E Q (ow (l64AccW x)) n dw = wUnd
  · have e : w = rtAccIn4W pool side4IR D (ow (l64AccW x)) n dw qw := ite_eq_left hm
    rw [e]
    exact rtAccIn4_spec pool hI hDL hD hRn hx hpos hw
  · have e : w = rtMidInW L E Q (ow (l64AccW x)) n dw := ite_eq_right hm
    have h := rtMidIn_spec hI htab hE hQ hx hpos hn0 hdw hm
    rw [e]
    exact ⟨fun _ => h.2, fun c => absurd h.1 (not_lt.2 c)⟩

/-- The wrapped `_in` program never fails. -/
theorem rtAccInM4_nf (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (ρ : Env [.u64, .u64, .u64, .u64]) :
    (rtAccMIR nm na (rtMidInIR L E Q) (rtAccIn4IR D side4IR)).failsP pool ρ = false := by
  match ρ with
  | .cons W (.cons n (.cons dw (.cons qw .nil))) =>
    rw [rtAccMIR_fails nm na pool W n dw qw (rtMidInIR_fails L E Q pool W n dw qw),
      rtAccIn4IR_fails pool D (fun ρ => side4IR_fails pool ρ), Bool.and_false]

end

end Mathri.Rootn
