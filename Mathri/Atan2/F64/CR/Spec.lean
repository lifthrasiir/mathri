/-
The correctly rounded binary64 `atan2` (`Mathri.Atan2.atan2G` around `a2Gen a2TinyCR (a2TailCR …)`,
and its failures `atan2Fails`):

* `atan2CR_exact`, with no axiom: a run that does not fail is `RN(atan2(y, x))`. In the general case
  (`Mathri.Atan2.a2Gen_cases`, on values paired with whether they fail) the tiny branch is
  `RN(arctan Q)` (`a2TinyCR_spec`); the clamps are `RN(π/2 ± t)`, `RN(π - t)` for
  `0 ≤ t ≤ 2^-55` (`a2Clamp_rn`); the tail is the fast path's rounding when Ziv's test passes, and
  otherwise, when the accurate path's word is not `0`, that word (`a2Acc_exact`).
* `atan2CR_noFail`, on the axiom `Mathri.TMD.atan2_tmd`: no run fails, as the accurate path's
  word is `0` only near a midpoint (`a2Acc_ne`).
* `atan2CR_sound`: both, with the special values (`atan2G_ends`).
-/
module

public import Mathri.Atan2.F64.CR.AccSpec
public import Mathri.Atan2.F64.CR.Fn
import Mathri.Atan2.F64.CR.TMD
public import Mathri.Atan2.F64.CR.TinyFn
public import Mathri.Atan2.F64.Spec
import Mathri.IR.LinNoFail
import Mathri.Atan.F64.CR.FastSpecRound
public import Mathri.Atan.F64.CR.FnRun
import Mathri.Sin.F64.CR.Fast

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK a64Ziv a64Pool wE63A wPI2h wPIh)

set_option exponentiation.threshold 2000

/-! ## The accurate path's word program -/

/-- The accurate path as a word program on `[wa, wb, code]`. -/
def a2AccWIR (D : A2AccData) : Exp [.u64, .u64, .u64] .u64 :=
  Lin.compile (fun _ e => e) _ (gA2X D 0).1 (gA2X D 0).2

theorem a2AccWIR_nf (pool : Nat → Binary32) (D : A2AccData) (ρ : Env [.u64, .u64, .u64]) :
    (a2AccWIR D).failsP pool ρ = false :=
  Exp.failsP_of_hasFail pool _ (Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ

/-- Its word: `a2Acc` where the program's precondition holds. -/
private theorem a2AccWIR_eval (pool : Nat → Binary32) {D : A2AccData} (hL : A2LinOK D = true)
    {wa wb : BitVec 64} {xpos inv : Bool} (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    a2WordF pool (a2AccWIR D) wa wb (BitVec.ofNat 64 (a2Code xpos inv)) =
      BitVec.ofNat 64 (a2Acc D wa.toNat wb.toNat xpos inv) := by
  unfold a2WordF a2AccWIR
  refine Lin.compile_spec pool _ (fun _ e => e) _ _ (· = BitVec.ofNat 64 (a2Acc D wa.toNat wb.toNat xpos inv))
    fun _ _ e he => ?_
  rw [he]
  exact gA2X_run _ hL (word_cons_zero _ _) (by rw [word_cons_succ, word_cons_zero])
    (by rw [word_cons_succ, word_cons_succ, word_cons_zero]) hP

set_option maxRecDepth 8000 in
/-- The accurate path's word is below `2^64`. -/
private theorem a2Out_lt {N e : ℕ} (h2 : N < 2 ^ 256) : a2Out N e < 2 ^ 64 := by
  unfold a2Out a2K
  dsimp only
  split_ifs <;> simp only [Nat.reducePow, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] <;> omega

/-! ## The clamps -/

/-- `RN(π - t) = RN(π)` for `0 ≤ t ≤ 2^-55`. -/
private theorem a2_rn_PI_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2 ^ 55) :
    Model.roundAt fmt (Real.pi - t) = val (d64 wPIh) := by
  rw [Mathri.Atan.sp64_PIh.2]
  have hg : OnGrid (884279719003555 / 2 ^ 48 : ℝ) := by
    have := onGrid_of_int 884279719003555 (-48) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  obtain ⟨p1, p2⟩ := Mathri.Real.pi_mem96
  refine Mathri.Atan.fk_rn_near hg 1 (by norm_num [abs_of_pos]) ?_
  rw [show (1 : ℤ) - 52 = -51 by norm_num, zpow_neg]
  have : |Real.pi - t - 884279719003555 / 2 ^ 48| ≤ 1 / 2 ^ 52 * (3 / 4) :=
    abs_le.2 ⟨by linarith only [p1, p2, h0, h1], by linarith only [p1, p2, h0, h1]⟩
  norm_num at this ⊢; linarith only [this]

/-- **The clamps round right**: `RN(π/2 - t)`, `RN(π/2 + t)`, `RN(π - t)` for `0 ≤ t ≤ 2^-55`. -/
private theorem a2Clamp_rn (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2 ^ 55) :
    Fin64 (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) ∧
      val (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) =
        Model.roundAt fmt (a2G xpos inv t) := by
  have f2 := Mathri.Atan.sp64_PI2h.1
  have f1 := Mathri.Atan.sp64_PIh.1
  cases xpos <;> cases inv <;> simp only [a2G, Bool.false_eq_true, ite_true, ite_false]
  · exact ⟨f1, (a2_rn_PI_sub h0 h1).symm⟩
  · refine ⟨f2, (Mathri.Atan.fk_rn_PI2 ?_ ?_).symm⟩
    · linarith only [h0]
    · linarith only [h1, show (0 : ℝ) ≤ 1 / 2 ^ 55 * (1 / 2 ^ 50) by positivity]
  · exact absurd (himp rfl) (by decide)
  · refine ⟨f2, (Mathri.Atan.fk_rn_PI2 ?_ ?_).symm⟩
    · linarith only [h1]
    · linarith only [h0, show (0 : ℝ) ≤ 1 / 2 ^ 55 * (1 + 1 / 2 ^ 50) by positivity]

/-! ## The tail -/

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

omit hK in
/-- The word the tail's accurate path gives. -/
private theorem a2Tail_word {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool) :
    (a2WordF a64Pool (a2AccWIR D) (bits64 A) (bits64 B) (BitVec.ofNat 64 (a2Code xpos inv))).toNat =
      a2Acc D (ExecFloat.Binary.toNatBits A) (ExecFloat.Binary.toNatBits B) xpos inv ∧
    0 < val A ∧ 1 / 2 ^ 57 ≤ val A / val B := by
  have hB : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hA : 0 < val A := by
    have : 0 < val A / val B := lt_of_lt_of_le (by positivity) hq
    exact (div_pos_iff_of_pos_right hB).1 this
  have hq57 : 1 / 2 ^ 57 ≤ val A / val B := le_trans (by norm_num) hq
  obtain ⟨hP, -, -, -⟩ := a2Acc_core hI fA fB hA hAB hB1 hq57 xpos inv
  have hN := hP.2.2
  rw [← sp64_bits A, ← sp64_bits B] at hP
  have hw := a2AccWIR_eval a64Pool hL hP
  rw [sp64_bits, sp64_bits] at hw
  refine ⟨?_, hA, hq57⟩
  rw [hw, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (a2Out_lt hN)

/-- **The tail is correctly rounded** when it does not fail. -/
private theorem a2TailCR_rn {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hB2 : val B < 1) (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool)
    (hf : a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)) A B xpos inv = false) :
    Fin64 (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D))) A B xpos inv) ∧
      val (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D))) A B xpos inv) =
        Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B))) := by
  have hz := a2Fast_zin (fm := fm) hK fA fB hB1 hB2 hAB hq xpos inv
  obtain ⟨hw, hA, hq57⟩ := a2Tail_word hI hL fA fB hB1 hAB hq xpos inv
  unfold a2TailCR Mathri.Atan.a64Sel
  unfold a2TailFails at hf
  by_cases h : 0 < (bits64 (a64Ziv (a2Fast fm W A B xpos inv)).1 ^^^
      bits64 (a64Ziv (a2Fast fm W A B xpos inv)).2).toNat
  · rw [ite_eq_left h]
    rw [decide_eq_true h, Bool.true_and, decide_eq_false_iff_not, hw] at hf
    show Fin64 (d64 _) ∧ val (d64 _) = _
    rw [hw]
    exact a2Acc_exact hI fA fB hA hAB hB1 hq57 xpos inv hf
  · rw [ite_eq_right h]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨fh, fl, hy, hl, hlow, hy1⟩ := hz
    obtain ⟨fE, vE⟩ := Mathri.Atan.fk_E63
    exact Mathri.Sin.c64_ziv fh fl fE vE hy hl hlow hy1 (congrArg val (Mathri.Atan.fk_xor_eq h))

omit hK in
/-- **The tail does not fail** where everything within `2^-224` of its target rounds alike. -/
private theorem a2TailCR_nf {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool)
    (hT : Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B)) -
        |a2G xpos inv (Real.arctan (val A / val B))| / 2 ^ 224) =
      Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B)) +
        |a2G xpos inv (Real.arctan (val A / val B))| / 2 ^ 224)) :
    a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)) A B xpos inv = false := by
  obtain ⟨hw, hA, hq57⟩ := a2Tail_word hI hL fA fB hB1 hAB hq xpos inv
  unfold a2TailFails
  rw [hw, decide_eq_false (a2Acc_ne hI fA fB hA hAB hB1 hq57 xpos inv hT), Bool.and_false]

end

/-! ## The general case -/

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

/-- **The general case**: where it does not fail, `RN(a2F)`; where everything within `2^-224` of
`a2F` rounds alike (on the inputs of the tail), it does not fail. -/
private theorem a2GenCR {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) :
    (a2GenK (fun _ => false) (fun _ _ => false) (a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = false →
      Fin64 (a2Gen a2TinyCR (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D))))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)) ∧
      val (a2Gen a2TinyCR (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D))))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)) =
        Model.roundAt fmt (a2F (val y) (val x))) ∧
    ((1 / 2 ^ 55 ≤ min |val y| |val x| / max |val y| |val x| →
        Model.roundAt fmt (a2F (val y) (val x) - a2F (val y) (val x) / 2 ^ 224) =
          Model.roundAt fmt (a2F (val y) (val x) + a2F (val y) (val x) / 2 ^ 224)) →
      a2GenK (fun _ => false) (fun _ _ => false) (a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = false) := by
  set wF := a2WordF a64Pool (a2AccWIR D)
  set tl := a2TailCR fm W (a2AccM wF)
  set tlF := a2TailFails fm W wF
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, hQm, hF, hout⟩ :=
    a2Gen_cases (fun z => (z, false)) (fun a b => (a2TinyCR a b, false))
      (fun A B xp iv => (tl A B xp iv, tlF A B xp iv)) hy hx hy0 hx0
  set P := a2GenK (fun z => (z, false)) (fun a b => (a2TinyCR a b, false))
      (fun A B xp iv => (tl A B xp iv, tlF A B xp iv)) (bits64 x)
      (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)
  have e1 : a2Gen a2TinyCR tl (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
      (bits64 y &&& 0x7fffffffffffffff#64) = P.1 := by
    rw [a2GenK_map Prod.fst]; rfl
  have e2 : a2GenK (fun _ => false) (fun _ _ => false) tlF (bits64 x)
      (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = P.2 := by
    rw [a2GenK_map Prod.snd]
  rw [e1, e2, hF]
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  have hG0 : 0 ≤ a2G xpos inv (Real.arctan (val a / val b)) := hF ▸ a2F_nonneg _ _
  rcases hout with ⟨rfl, rfl, hQ, hb967, hr⟩ | ⟨himp, hQ, hr⟩ |
      ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
  · rw [hr]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have hb1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hb967
    obtain ⟨f, v⟩ := a2TinyCR_spec fa fb ha hb1022 (hQ.trans (by norm_num))
    exact ⟨f, by rw [v]; simp [a2G]⟩
  · rw [hr]
    exact ⟨fun _ => a2Clamp_rn xpos inv himp (Real.arctan_nonneg.2 hQ0)
      ((Real.arctan_le_self hQ0).trans hQ), fun _ => rfl⟩
  · rw [hr]
    dsimp only
    rw [← hq] at hG0 ⊢
    refine ⟨fun hf => a2TailCR_rn hK hI hL fA fB hB1 hB2 hAB hQ.le xpos inv hf, fun hT => ?_⟩
    refine a2TailCR_nf hI hL fA fB hB1 hAB hQ.le xpos inv ?_
    rw [abs_of_nonneg hG0]
    exact hT (by rw [← hQm, ← hq]; exact hQ.le)

end

/-! ## The whole function -/

/-- The failures of the shell, on finite nonzero `y`, `x`: those of the general case. -/
private theorem atan2Fails_gen (gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool) {y x : Binary64}
    (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    atan2Fails gF y x =
      gF (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) := by
  have h1 := w64_fin hy
  have h2 := w64_nonzero hy hy0
  have h3 := w64_fin hx
  have h4 := w64_nonzero hx hx0
  unfold atan2Fails a2MagFails
  simp only [Mathri.F64.sp64_absW, BitVec.toNat_ofNat]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Where the shell fails: on finite nonzero `y`, `x` whose general case fails. -/
private theorem atan2Fails_true {gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool} {y x : Binary64}
    (h : atan2Fails gF y x = true) :
    Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      gF (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = true := by
  unfold atan2Fails a2MagFails at h
  simp only [Mathri.F64.sp64_absW, BitVec.toNat_ofNat] at h
  have hly := toNatBits_lt64 y
  have hlx := toNatBits_lt64 x
  split_ifs at h with c1 c2 c3 c4 c5
  have fy : Fin64 y := (fin_iff_word64 y).2 (by omega)
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨fy, fx, fun h0 => ?_, fun h0 => ?_, h⟩
  · have := w64_zero fy h0; omega
  · have := w64_zero fx h0; omega

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

/-- **A run that does not fail is correctly rounded**, with no axiom. -/
theorem atan2CR_exact {y x : Binary64}
    (hf : atan2Fails (a2GenK (fun _ => false) (fun _ _ => false)
      (a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)))) y x = false)
    (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    Fin64 (atan2G (a2Gen a2TinyCR (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D))))) y x) ∧
      val (atan2G (a2Gen a2TinyCR (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D))))) y x) =
        Model.roundAt fmt (atan2R (val y) (val x)) := by
  rw [atan2Fails_gen _ hy hx hy0 hx0] at hf
  obtain ⟨f, v⟩ := (a2GenCR hK hI hL hy hx hy0 hx0).1 hf
  exact shell64_rn _ hy hx hy0 hx0 f v rfl

/-- **No run fails**, on the axiom `Mathri.TMD.atan2_tmd`. -/
theorem atan2CR_noFail (y x : Binary64) :
    atan2Fails (a2GenK (fun _ => false) (fun _ _ => false)
      (a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)))) y x = false := by
  cases hf : atan2Fails (a2GenK (fun _ => false) (fun _ _ => false)
      (a2TailFails fm W (a2WordF a64Pool (a2AccWIR D)))) y x
  · rfl
  obtain ⟨hy, hx, hy0, hx0, hg⟩ := atan2Fails_true hf
  rw [(a2GenCR hK hI hL hy hx hy0 hx0).2 fun hQ => ?_] at hg
  · exact absurd hg (by decide)
  have hT := Mathri.TMD.atan2_tmd y x hy hx hy0 hx0 hQ
  rw [atan2R_sgn64 hy hy0 hx0] at hT
  have hF := a2F_nonneg (val y) (val x)
  split_ifs at hT
  · simpa only [one_mul, abs_of_nonneg hF] using hT
  · rw [neg_one_mul, abs_neg, abs_of_nonneg hF, show -a2F (val y) (val x) - a2F (val y) (val x) / 2 ^ 224 =
        -(a2F (val y) (val x) + a2F (val y) (val x) / 2 ^ 224) by ring,
      show -a2F (val y) (val x) + a2F (val y) (val x) / 2 ^ 224 =
        -(a2F (val y) (val x) - a2F (val y) (val x) / 2 ^ 224) by ring,
      Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hT
    exact (neg_inj.1 hT).symm

/-- **Correct rounding**, on the axiom. -/
theorem atan2CR_sound :
    Atan2Spec64CR (atan2G (a2Gen a2TinyCR (a2TailCR fm W (a2AccM (a2WordF a64Pool (a2AccWIR D)))))) :=
  ⟨fun y x hy hx hy0 hx0 => atan2CR_exact hK hI hL (atan2CR_noFail hK hI hL y x) hy hx hy0 hx0,
    atan2G_ends _⟩

end

end Mathri.Atan2
