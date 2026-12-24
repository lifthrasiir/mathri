/-
`mathri_erfc_cr` with FMA in two stages (docs/erfc.md, `Mathri.Erfc.erfcRowFn`): to nearest the
first stage of `Mathri.Erfc.F64.CR.Row.Fn`, whose accepted results are `erfc x` rounded
(`erfcRow_acc`), from the checks of its rows (`ErfcRowOK`) alone; a rejected `x`, the ends and the other
modes take the program of every mode, correctly rounded on `Mathri.TMD.erfc_tmd` and `erf_tmd`.
-/
module

public import Mathri.Erfc.F64.CR.Row.Fn
public import Mathri.Erf.F64.CR.Row.Cell
public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erfc.Spec
public import Mathri.F64.Directed
import Mathri.Erf.F64.CR.Row.Spec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf erfc erf_neg)

set_option exponentiation.threshold 2000

/-- The checks of the rows, for `x > 0` and for `x < 0`. -/
structure ErfcRowOK (T : List (BitVec 64)) : Prop where
  pos : ∀ j : ℕ, j < 33 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4)) C = true ∧
    rowOK 1 (-1) (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4))
      (rwAt T (BitVec.ofNat 32 j <<< 4) 12) C.s0 C.eP F = true
  neg : ∀ j : ℕ, j < 96 → ∃ C F,
    polyOK j (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32)) C = true ∧
    rowOK 1 1 (rowW T (BitVec.ofNat 32 j <<< 4) (BitVec.ofNat 32 j <<< 4 + 3#32))
      (rwAt T (BitVec.ofNat 32 j <<< 4 + 3#32) 12) C.s0 C.eP F = true

/-- What depends on the sign of `x`. -/
private theorem ec_sign (x : Binary64) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ rcM x = 0#64 ∧ (∀ r, rcR x r = r) ∧
        rcSg x = f64w 0xbff0000000000000) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ rcM x = 0xffffffffffffffff#64 ∧
        (∀ r, rcR x r = r + 3#32) ∧ rcSg x = f64w 0x3ff0000000000000) := by
  have hw := toNatBits_lt64 x
  have hs := sp64_sign_mask _ hw
  have hsh : (bits64 x >>> 63).toNat = ExecFloat.Binary.toNatBits x / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, sp64_bits, Nat.shiftRight_eq_div_pow]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h] at hs
    have hm : rcM x = 0#64 := by
      have : bits64 x >>> 63 = 0#64 := BitVec.eq_of_toNat_eq (by
        rw [hsh, BitVec.toNat_ofNat]; omega)
      unfold rcM; rw [this]; rfl
    refine .inl ⟨h, hm, fun r => ?_, ?_⟩
    · unfold rcR; rw [hm]; exact BitVec.add_zero r
    · unfold rcSg; change ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 _ &&& _) ^^^ _).toNat = _
      rw [hs]; rfl
  · rw [ite_eq_right h] at hs
    have hm : rcM x = 0xffffffffffffffff#64 := by
      have : bits64 x >>> 63 = 1#64 := BitVec.eq_of_toNat_eq (by
        rw [hsh, BitVec.toNat_ofNat]; omega)
      unfold rcM; rw [this]; rfl
    refine .inr ⟨not_lt.1 h, hm, fun r => ?_, ?_⟩
    · unfold rcR; rw [hm]; rfl
    · unfold rcSg; change ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 _ &&& _) ^^^ _).toNat = _
      rw [hs]; rfl

/-- A row on the reduced argument. -/
private theorem ec_row {ws : List ℕ} {wc j : ℕ} {C : RowC} {F : RowF} {σ : ℚ} {w : ℕ} {a : Binary64} {v : ℝ}
    (hp : polyOK j ws C = true) (hk : rowOK 1 σ ws wc C.s0 C.eP F = true) (hσ : σ = 1 ∨ σ = -1)
    (hw : decodes w σ = true) (fa : Fin64 a) (a0 : 1 / 2 ^ 60 ≤ val a) (hd : |val a - j / 16| ≤ 1 / 32)
    (fz : Fin64 (rwZ a)) (vz : val (rwZ a) = val a - j / 16) (hv : v = 1 + σ * erf (val a))
    (hacc : rowAcc (rowKer ws (rwZ a) (f64w w * rwZ a)) wc) :
    Fin64 (ztY (rowKer ws (rwZ a) (f64w w * rwZ a)).1 (rowKer ws (rwZ a) (f64w w * rwZ a)).2) ∧
      val (ztY (rowKer ws (rwZ a) (f64w w * rwZ a)).1 (rowKer ws (rwZ a) (f64w w * rwZ a)).2) =
        Model.roundAt fmt v ∧
      val (ztY (rowKer ws (rwZ a) (f64w w * rwZ a)).1 (rowKer ws (rwZ a) (f64w w * rwZ a)).2) ≠ 0 ∧
      |val (ztY (rowKer ws (rwZ a) (f64w w * rwZ a)).1 (rowKer ws (rwZ a) (f64w w * rwZ a)).2)| ≤ 8 := by
  obtain ⟨fw, vw⟩ := of_decodes hw
  change val (f64w w) = _ at vw
  have hσr : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have gz : OnGrid (val (f64w w) * val (rwZ a)) := by
    rw [vw]; rcases hσr with h | h <;> rw [h]
    · rw [one_mul]; exact onGrid_val fz
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fz)
  have fm : Fin64 (f64w w * rwZ a) := mul_fin fw fz (by
    rw [vw, abs_mul, show |(σ : ℝ)| = 1 by rcases hσr with h | h <;> rw [h] <;> norm_num, one_mul, vz]
    exact hd.trans (by norm_num))
  have hg : ∃ k : ℤ, val (rwZ a) * 2 ^ 112 = k := by
    rw [vz]; exact row_grid (onGrid_val fa) (by rw [abs_of_nonneg (le_trans (by positivity) a0)]; exact a0) j
  refine rowOK_spec hp hk hσ fz (by rw [vz]; exact hd) hg fm (by rw [mul_exact fm gz, vw]) (f := v)
    (by rw [hv, vz]; push_cast; congr 3; ring) ?_ hacc
  have h1 := FloatLib.Numerics.erf_lt_one (val a)
  have h2 := FloatLib.Numerics.erf_lt_one (-val a)
  rw [erf_neg] at h2
  rw [hv, abs_le]
  rcases hσr with h | h <;> rw [h] <;> constructor <;> linarith only [h1, h2]

/-- **What the first stage accepts is `erfc x` rounded.** -/
theorem erfcRow_acc {T : List (BitVec 64)} (h : ErfcRowOK T) {x : Binary64}
    (hr : (absW x - BitVec.ofNat 64 rcLo).toNat <
      (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat)
    (hacc : rowAcc (erfcRowK T x (f64w (absW x).toNat))
      (rwAt T (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) 12)) :
    Fin64 x ∧ val x ≠ 0 ∧
      Fin64 (ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2) ∧
      val (ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2) =
        Model.roundAt fmt (erfc (val x)) ∧
      val (ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2) ≠ 0 ∧
      |val (ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2)| ≤ 8 := by
  have e0 : wordAbs rcLo = 1 / 2 ^ 60 := by unfold wordAbs rcLo; norm_num
  have eP : wordAbs 0x4000400000000000 = 65 / 32 := by unfold wordAbs; norm_num
  have eN : wordAbs 0x4017e00000000000 = 191 / 32 := by unfold wordAbs; norm_num
  have lo : 2 ^ 52 ≤ rcLo := by unfold rcLo; norm_num
  unfold rowAcc erfcRowK at hacc
  unfold erfcRowK
  rcases ec_sign x with ⟨hs, hm, hR, hS⟩ | ⟨hs, hm, hR, hS⟩ <;> rw [hR, hS] at hacc ⊢ <;> rw [hm] at hr
  · obtain ⟨hx, fa, va, a0, a1⟩ := row_range (hi := 0x4000400000000000) lo (by unfold rcLo; norm_num)
      (by norm_num) (show _ < 0x4000400000000000 - rcLo from hr)
    rw [e0] at a0
    rw [eP] at a1
    have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at a0; norm_num at a0
    refine ⟨hx, hx0, ?_⟩
    rw [abs_of_nonneg ((val_word_sign x hx).1 hs)] at va a0 a1
    generalize f64w (absW x).toNat = a at *
    rw [← va] at a0 a1
    obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa (le_trans (by positivity) a0) (by linarith only [a1])
    rw [hJ] at hacc ⊢
    have hj33 : j < 33 := by
      have h1 := (abs_le.1 hd).1
      have : (j : ℝ) < 34 := by linarith only [h1, a1]
      have h2 : j < 34 := by exact_mod_cast this
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact h3
      · rw [h3] at h1; push_cast at h1; linarith only [h1, a1]
    obtain ⟨C, F, hp, hk⟩ := h.pos j hj33
    exact ec_row hp hk (Or.inr rfl) (by decide +kernel) fa a0 hd fz vz
      (by rw [va]; push_cast; unfold erfc; ring) hacc
  · obtain ⟨hx, fa, va, a0, a1⟩ := row_range (hi := 0x4017e00000000000) lo (by unfold rcLo; norm_num)
      (by norm_num) (show _ < 0x4017e00000000000 - rcLo from hr)
    rw [e0] at a0
    rw [eN] at a1
    have hx0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at a0; norm_num at a0
    refine ⟨hx, hx0, ?_⟩
    rw [abs_of_nonpos ((val_word_sign x hx).2.1 hs)] at va a0 a1
    generalize f64w (absW x).toNat = a at *
    rw [← va] at a0 a1
    obtain ⟨j, hj, hJ, hd, fz, vz⟩ := row_red fa (le_trans (by positivity) a0) (by linarith only [a1])
    rw [hJ] at hacc ⊢
    have hj96 : j < 96 := by
      have h1 := (abs_le.1 hd).1
      have : (j : ℝ) < 96 := by linarith only [h1, a1]
      exact_mod_cast this
    obtain ⟨C, F, hp, hk⟩ := h.neg j hj96
    exact ec_row hp hk (Or.inl rfl) (by decide +kernel) fa a0 hd fz vz
      (by rw [va, erf_neg]; push_cast; unfold erfc; ring) hacc

/-- The program: to nearest two stages, in the other modes `g`. -/
def erfcRowFn (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) : Fn1D :=
  rowRn name dir (erfcRowIR T g cold) g

theorem erfcRowFn_run (T : List (BitVec 64)) (cold dir : String) (g : Fn1D) (name : String) :
    (erfcRowFn T cold dir g name).run = erfcRowF T g.run := by
  funext x
  unfold erfcRowFn
  rw [rowRn_run, erfcRowIR_eval]

private theorem erfcRowF_cases {T : List (BitVec 64)} (h : ErfcRowOK T) (g : Binary64 → Binary64)
    (x : Binary64) : erfcRowF T g x = g x ∨ (Fin64 x ∧ val x ≠ 0 ∧ Fin64 (erfcRowF T g x) ∧
      val (erfcRowF T g x) = Model.roundAt fmt (erfc (val x)) ∧ val (erfcRowF T g x) ≠ 0 ∧
      |val (erfcRowF T g x)| ≤ 8) := by
  unfold erfcRowF
  split_ifs with h1 h2
  · exact .inr (erfcRow_acc h h1 h2)
  · exact .inl rfl
  · exact .inl rfl

/-- **`mathri_erfc_cr` in round-to-nearest.** -/
theorem erfcRow_spec {T : List (BitVec 64)} (h : ErfcRowOK T) {g : Fn1D} (hg : ErfcSpec64CR g.run)
    (cold dir name : String) : ErfcSpec64CR (erfcRowFn T cold dir g name).run := by
  rw [erfcRowFn_run]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → erfcRowF T g.run x = g.run x := fun x hx => by
    rcases erfcRowF_cases h g.run x with e | ⟨e1, e2, -⟩
    · exact e
    · exact absurd ⟨e1, e2⟩ hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rcases erfcRowF_cases h g.run x with e | ⟨-, -, e1, e2, -⟩
    · rw [e]; exact g1 x hx
    · exact ⟨e1, e2⟩
  · rw [off x fun h => nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide +kernel)]; exact g4
  · rw [off x fun h => h.2 h0]; exact g5 x hx h0

/-- **`mathri_erfc_cr` in every mode.** -/
theorem erfcRow_isRound {T : List (BitVec 64)} (h : ErfcRowOK T) {g : Fn1D}
    (hg : ∀ (m : Mode) {x : Binary64}, Fin64 x → IsRound m (erfc (val x)) (g.runM m x))
    (cold dir name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) :
    IsRound m (erfc (val x)) ((erfcRowFn T cold dir g name).runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1D.runM_nearest, erfcRowFn_run]
    have g0 := hg .nearest hx
    rw [Fn1D.runM_nearest] at g0
    rcases erfcRowF_cases h g.run x with e | ⟨-, -, e1, e2, e3, e4⟩
    · rw [e]; exact g0
    · unfold IsRound
      rw [ite_eq_left (by
        rw [← e2]; refine e4.trans ?_
        rw [maxR, posMax_eq]; norm_num)]
      exact ⟨e1, e2, fun h => absurd (e2.trans h) e3⟩
  · unfold erfcRowFn
    rw [rowRn_runM name dir hm]; exact hg m hx

/-- No run fails if none of `g` does. -/
theorem erfcRowFn_noFail (T : List (BitVec 64)) (cold dir : String) {g : Fn1D} (name : String)
    (hg : ∀ x, g.fails x = false) (x : Binary64) : (erfcRowFn T cold dir g name).fails x = false := by
  unfold Fn1D.fails erfcRowFn rowRn erfcRowIR
  refine noFail_ite rfl ?_ (noFail_dir hg _ rfl)
  refine noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ =>
    noFail_ite rfl ?_ (noFail_cold hg _ rfl)
  refine noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ =>
    noFail_let rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ => ?_
  refine noFail_unpack rfl fun _ => noFail_let rfl fun _ => noFail_let rfl fun _ => ?_
  exact noFail_ite rfl (Exp.failsP_of_hasFail _ _ rfl _) (noFail_cold hg _ rfl)

end Mathri.Erfc
