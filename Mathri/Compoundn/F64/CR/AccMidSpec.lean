/-
**The accurate word of `compoundn` with the mid path in front** (`cnAccMIR`, `cnMidIR`): the
lemmas of `Mathri.Compoundn.Acc` for `cnAccP` and `cnAccInP`, for the wrapped programs.

    cnAccMM     `cnMidW`, or `cnAccW` where it is `wUnd`          (`cnAccMIR_cr_eval`)
    cnAccM_spec, cnAccM_nf                                          as `cnAcc_spec`
    cnAccInMM, cnAccInM_spec, cnAccInM_nf                           the same for `_in`

The words `w` are naturals, as `cnAccW`'s are; a mid word is below `2^63`.
-/
module

public import Mathri.Compoundn.F64.CR.AccMidWord
public import Mathri.Compoundn.F64.CR.Core
public import Mathri.Compoundn.F64.IN.Core

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Log2 (L64Words L64Inst L64AccData L64AccOK l2TabOKG DdWords ddQOK)
open Mathri.Exp2 (E64Words E64Inst)
open Mathri.Log1p (log1pT)

section
variable (pool : ℕ → Binary32)

/-! ## `compoundn_cr` -/

/-- **The accurate word of `compoundn_cr` with the mid path in front**, on naturals. -/
noncomputable def cnAccMM (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (x : Binary64) (Xw Tw qw : ℕ) (n : BitVec 64) : ℕ :=
  if cnMidW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n = wUnd then
    cnAccW D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat
  else (cnMidW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat

/-- The wrapped program computes `cnAccMM`, where `cnAccP` computes `cnAccW`. -/
theorem cnAccMIR_cr_eval (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords)
    (D : PAccData) {x : Binary64} {qw : BitVec 64} {n : BitVec 64} {Xw Tw q : ℕ}
    (hw : (ow (cnAccW D (ExecFloat.Binary.toNatBits x) Xw Tw q n.toNat)).toNat =
      cnAccW D (ExecFloat.Binary.toNatBits x) Xw Tw q n.toNat)
    (h : (cnAccP D).evalP pool (.cons (word64 x) (.cons (word64 (log1pT x).1)
        (.cons (word64 (log1pT x).2) (.cons qw (.cons n .nil))))) =
      ow (cnAccW D (ExecFloat.Binary.toNatBits x) Xw Tw q n.toNat)) :
    ((cnAccMIR nm na (cnMidIR L E Q) (cnAccP D)).evalP pool (.cons (word64 x)
        (.cons (word64 (log1pT x).1) (.cons (word64 (log1pT x).2) (.cons qw (.cons n .nil)))))
      ).toNat = cnAccMM L E Q D x Xw Tw q n := by
  rw [cnAccMIR_eval]
  unfold cnAccMW cnAccMM
  dsimp only
  rw [cnMidIR_eval, h]
  simp only [decide_eq_true_eq]
  split_ifs
  · exact hw
  · rfl

/-- **The accurate path of `compoundn_cr`** with the mid path, as `cnAcc_spec`. -/
theorem cnAccM_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} {n : BitVec 64} (hp : CnPre x n) {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    let w := cnAccMM W E Q D x Xw Tw qw n
    (w < 2 ^ 63 → RN64 (ExecFloat.Binary.ofNatBits w) ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → 2 ^ 63 + 1 ≤ w ∧ w - 2 ^ 63 ≤ 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - (val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63 - 1) : Binary64) +
            (if w - 2 ^ 63 = 0x7ff0000000000000 then (2 : ℝ) ^ (1024 : ℤ)
              else val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64))) / 2| <
          (1 + val x) ^ n.toInt / 2 ^ 248) := by
  intro w
  have hn0 : n.toInt ≠ 0 := fun h => hp.2.2.2.1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  by_cases hm : cnMidW W E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n = wUnd
  · have e : w = cnAccW D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat := ite_eq_left hm
    rw [e]
    exact cnAcc_spec hI hDL hD hRn hp hw
  · have e : w = (cnMidW W E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat :=
      ite_eq_right hm
    have h := cnMid_spec hI htab hE hQ hp.1 hp.2.1 hn0 hm
    rw [e]
    exact ⟨fun _ => h.1, fun c => absurd h.2 (not_lt.2 c)⟩

/-- The wrapped program never fails. -/
theorem cnAccM_nf (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (ρ : Env [.u64, .u64, .u64, .u64, .u64])
    (hacc : ∀ ρ, (cnAccP D).failsP pool ρ = false) :
    (cnAccMIR nm na (cnMidIR L E Q) (cnAccP D)).failsP pool ρ = false := by
  match ρ with
  | .cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil)))) =>
    rw [cnAccMIR_fails nm na pool xw Xw Tw qw n (cnMidIR_fails L E Q pool xw Xw Tw qw n), hacc,
      Bool.and_false]

/-! ## `compoundn_in` -/

/-- **The accurate word of `compoundn_in` with the mid path in front**, on naturals. -/
noncomputable def cnAccInMM (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (x : Binary64) (Xw Tw qw : ℕ) (n : BitVec 64) : ℕ :=
  if cnMidInW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n = wUnd then
    cnAccInW D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat
  else (cnMidInW L E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat

/-- The wrapped program computes `cnAccInMM`, where `cnAccInP` computes `cnAccInW`. -/
theorem cnAccMIR_in_eval (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords)
    (D : PAccData) {x : Binary64} {qw : BitVec 64} {n : BitVec 64} {Xw Tw q : ℕ}
    (hw : (ow (cnAccInW D (ExecFloat.Binary.toNatBits x) Xw Tw q n.toNat)).toNat =
      cnAccInW D (ExecFloat.Binary.toNatBits x) Xw Tw q n.toNat)
    (h : (cnAccInP D).evalP pool (.cons (word64 x) (.cons (word64 (log1pT x).1)
        (.cons (word64 (log1pT x).2) (.cons qw (.cons n .nil))))) =
      ow (cnAccInW D (ExecFloat.Binary.toNatBits x) Xw Tw q n.toNat)) :
    ((cnAccMIR nm na (cnMidInIR L E Q) (cnAccInP D)).evalP pool (.cons (word64 x)
        (.cons (word64 (log1pT x).1) (.cons (word64 (log1pT x).2) (.cons qw (.cons n .nil)))))
      ).toNat = cnAccInMM L E Q D x Xw Tw q n := by
  rw [cnAccMIR_eval]
  unfold cnAccMW cnAccInMM
  dsimp only
  rw [cnMidInIR_eval, h]
  simp only [decide_eq_true_eq]
  split_ifs
  · exact hw
  · rfl

/-- **The accurate path of `compoundn_in`** with the mid path, as `cnAccIn_spec`. -/
theorem cnAccInM_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d W.R W.Lh W.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} {n : BitVec 64} (hp : CnPre x n) {Xw Tw qw : ℕ} (hw : CnWords x Xw Tw qw) :
    let w := cnAccInMM W E Q D x Xw Tw qw n
    (w < 2 ^ 63 → InN64 w ((1 + val x) ^ n.toInt)) ∧
      (2 ^ 63 ≤ w → w - 2 ^ 63 < 0x7ff0000000000000 ∧
        |(1 + val x) ^ n.toInt - val (ExecFloat.Binary.ofNatBits (w - 2 ^ 63) : Binary64)| <
          (1 + val x) ^ n.toInt / 2 ^ 248) := by
  intro w
  have hn0 : n.toInt ≠ 0 := fun h => hp.2.2.2.1 (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  by_cases hm : cnMidInW W E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n = wUnd
  · have e : w = cnAccInW D (ExecFloat.Binary.toNatBits x) Xw Tw qw n.toNat := ite_eq_left hm
    rw [e]
    exact cnAccIn_spec hI hDL hD hRn hp hw
  · have e : w = (cnMidInW W E Q (word64 (log1pT x).1) (word64 (log1pT x).2) n).toNat :=
      ite_eq_right hm
    have h := cnMidIn_spec hI htab hE hQ hp.1 hp.2.1 hn0 hm
    rw [e]
    exact ⟨fun _ => h.2, fun c => absurd h.1 (not_lt.2 c)⟩

/-- The wrapped `_in` program never fails. -/
theorem cnAccInM_nf (nm na : String) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData)
    (ρ : Env [.u64, .u64, .u64, .u64, .u64])
    (hacc : ∀ ρ, (cnAccInP D).failsP pool ρ = false) :
    (cnAccMIR nm na (cnMidInIR L E Q) (cnAccInP D)).failsP pool ρ = false := by
  match ρ with
  | .cons xw (.cons Xw (.cons Tw (.cons qw (.cons n .nil)))) =>
    rw [cnAccMIR_fails nm na pool xw Xw Tw qw n (cnMidInIR_fails L E Q pool xw Xw Tw qw n), hacc,
      Bool.and_false]

end

end Mathri.Compoundn
