/-
The CellPoly `sinf` and `cosf` (docs/cellpoly.md, docs/sinf.md) round `f(x)` in every mode
(`scpF_isRound`), from the table-maker's-dilemma axiom in the form `ScpCell` and the checks of
`ScpOK`:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `2^-48·|f(x)|` of `f(x)` (`scpKer_spec`), so in the cell of `f(x)`, with its sign;
* at the listed inputs `x > 0`, the kernel's result lies strictly inside the listed cell in each
  mode (`scpNearOK`, by evaluation), and so does its result at `-x`, the same or its negation
  (`scpKerM_neg`), unless the input is an exception;
* an exception's binary64 lies strictly inside the listed cell, with the sign of `f(x)`, which the
  kernel gives in any mode (`scpExcOK`);
* below `2^-12` the tiny results (`scpTiny_sin`, `scpTiny_cos`).
-/
module

public import Mathri.Sin.F32.CR.CellPoly.Main
public import Mathri.Sin.F32.CR.CellPoly.Sym
public import Mathri.Sin.F32.CR.CellPoly.Tiny
public import Mathri.F32.CellNeg
public import Mathri.F32.CellPoly
public import Mathri.Sin.Spec
import Mathri.F32.Grid
import Mathri.F32.Ends
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Interval
import Mathri.F32.Ops
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)

set_option exponentiation.threshold 2000

/-! ## The axiom's form -/

/-- The table-maker's dilemma for `f` (sin or cos) on the 25-bit grid, from `2^-12`: the form of
`Mathri.TMD.sinf_cell` and `Mathri.TMD.cosf_cell`. -/
def ScpCell (cos : Bool) (near : List (ℕ × ℕ)) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 12 ≤ F32.val x →
    match near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n => F32.g25 n < |scpFun cos (F32.val x)| ∧ |scpFun cos (F32.val x)| < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < |scpFun cos (F32.val x)| - 1 / 2 ^ 48 * |scpFun cos (F32.val x)| ∧
        |scpFun cos (F32.val x)| + 1 / 2 ^ 48 * |scpFun cos (F32.val x)| < F32.g25 (n + 1)

/-! ## The checks -/

/-- A binary64 whose magnitude lies strictly inside the cell `n`, at most the largest binary32. -/
def scpCellO (n : ℕ) (y : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? y with
  | some q => decide (g25Q n < |q|) && decide (|q| < g25Q (n + 1)) && decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Whether the word `w` is an exception. -/
def scpHasExc (E : List (ℕ × ℕ)) (w : ℕ) : Bool := E.any fun p => p.1 == w

/-- At every listed `x > 0` (word `w`, cell `n`) the kernel's result in the mode `m` lies strictly
inside the cell `n` (`scpCellO`), and with it the result at `-x` (`scpKerM_neg`), unless both are
exceptions. -/
noncomputable def scpNearOK (m : Mode) (cos : Bool) (W : ScpWords) (E near : List (ℕ × ℕ)) : Bool :=
  near.all fun p =>
    (scpHasExc E p.1 && scpHasExc E (p.1 + 2 ^ 31)) ||
      scpCellO p.2 (scpKerM m cos W (ExecFloat.Binary.ofNatBits p.1))

/-- Every exception `(w, z)`: a binary32 word whose magnitude is listed with a cell `n` that holds
`|z|` strictly, `z` with the sign of the kernel's result (in `.nearest`), which is that of `f`. -/
noncomputable def scpExcOK (cos : Bool) (W : ScpWords) (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup (p.1 % 2 ^ 31), ExecFloat.Binary.toRat? (f64w p.2),
        ExecFloat.Binary.toRat? (scpKerM .nearest cos W (ExecFloat.Binary.ofNatBits p.1)) with
    | some n, some q, some r =>
      decide (q ≠ 0) && decide (g25Q n < |q|) && decide (|q| < g25Q (n + 1)) &&
        decide (|q| ≤ 16777215 * 2 ^ 104) && decide (q < 0 ↔ r < 0)
    | _, _, _ => false

/-- The checks of one instance of the CellPoly `sinf` or `cosf`, beside the axiom. -/
structure ScpOK (cos : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) (H : ExHash)
    (near : List (ℕ × ℕ)) (cq : List ℚ) (a : ScpAcc) (b : ℚ) (rest : List ℚ) : Prop where
  ker : ScpKerOK W cq a b rest
  hash : cpHashOK H E = true
  excOK : scpExcOK cos W E near = true
  nearOK : ∀ m : Mode, scpNearOK m cos W E near = true

/-- The coefficients' words decode to the rationals `cq`. -/
def scpDecOK : List ℕ → List ℚ → Bool
  | [], [] => true
  | w :: ws, c :: cq => decodes w c && scpDecOK ws cq
  | _, _ => false

theorem scpDec_spec : ∀ (ws : List ℕ) (cq : List ℚ), scpDecOK ws cq = true →
    List.Forall₂ (fun (w : Binary64) (c : ℚ) => Fin64 w ∧ val w = (c : ℝ))
      (ws.map fun w => ExecFloat.Binary.ofNatBits w) cq
  | [], [], _ => List.Forall₂.nil
  | w :: ws, c :: cq, h => by
    simp only [scpDecOK, Bool.and_eq_true] at h
    exact List.Forall₂.cons (of_decodes h.1) (scpDec_spec ws cq h.2)
  | [], _ :: _, h => by simp [scpDecOK] at h
  | _ :: _, [], h => by simp [scpDecOK] at h

/-! ## Their meaning -/

private theorem maxQ : ((16777215 * 2 ^ 104 : ℚ) : ℝ) = F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; push_cast
  rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]

theorem scpCellO_spec {n : ℕ} {y : Binary64} (h : scpCellO n y = true) :
    Fin64 y ∧ F32.g25 n < |val y| ∧ |val y| < F32.g25 (n + 1) ∧ |val y| ≤ F32.maxR := by
  unfold scpCellO at h
  generalize hq : ExecFloat.Binary.toRat? y = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hf : Fin64 y :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel y) hq
    have hv : val y = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have ha : |val y| = ((abs q : ℚ) : ℝ) := by rw [hv, Rat.cast_abs]
    rw [ha, ← g25Q_eq, ← g25Q_eq, ← maxQ]
    exact ⟨hf, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-! ## The words of `x` and `|x|` -/

/-- `x` is the binary32 of its magnitude's word, or its negation. -/
theorem scp_word_split (x : Binary32) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧
        x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31)) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x =
        ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 ∧
        x = -(ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31) : Binary32)) := by
  have hw := F32.bits32_lt x
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · refine Or.inl ⟨h, ?_⟩
    rw [Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits]
  · refine Or.inr ⟨by omega, by omega, ?_⟩
    set a := ExecFloat.Binary.toNatBits x % 2 ^ 31 with ha
    have ha1 : a < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    rw [← F32.ofNatBits_xor_sign, F32.bits_lt32 a (by omega), F32.toNat_xor_sign ha1,
      show a + 2 ^ 31 = ExecFloat.Binary.toNatBits x by omega, ExecFloat.Binary.ofNatBits_toNatBits]

/-- `|f(abs x)| = |f(x)|`. -/
theorem scpFun_abs (cos : Bool) (v : ℝ) : |scpFun cos (abs v)| = |scpFun cos v| := by
  unfold scpFun
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    cases cos
    · simp only [Bool.false_eq_true, ite_false, Real.sin_neg, abs_neg]
    · simp only [ite_true, Real.cos_neg]

/-- The kernel's error gives the sign of `f`, and puts `|y|` within `2^-48·|f|` of `|f|`. -/
private theorem scp_sign_of_err {y f : ℝ}
    (he : |y - f| ≤ (1 / 2 ^ 48 - 1 / 2 ^ 60) * |f| + 2 * η) (hf : 1 / 2 ^ 32 ≤ |f|) :
    (y < 0 ↔ f < 0) ∧ y ≠ 0 ∧ |f| - 1 / 2 ^ 48 * |f| < |y| ∧ |y| < |f| + 1 / 2 ^ 48 * |f| := by
  have hη : 2 * η < 1 / 2 ^ 60 * |f| := by
    have : (2 : ℝ) * η = 2 * 2 ^ (-1075 : ℤ) := rfl
    rw [this, zpow_neg, show (2 : ℝ) ^ (1075 : ℤ) = 2 ^ (1075 : ℕ) by norm_num]
    have h2 : 1 / 2 ^ 60 * (1 / 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 60 * |f| :=
      mul_le_mul_of_nonneg_left hf (by norm_num)
    exact lt_of_lt_of_le (by norm_num) h2
  have hb : |y - f| < 1 / 2 ^ 48 * |f| := by linarith only [he, hη]
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hf0 : 0 < |f| := lt_of_lt_of_le (by norm_num) hf
  have hy1 := abs_sub_abs_le_abs_sub y f
  have hy2 := abs_sub_abs_le_abs_sub f y
  rw [abs_sub_comm] at hy2
  rcases lt_or_gt_of_ne (abs_pos.1 hf0) with hn | hp
  · rw [abs_of_neg hn] at hb b1 b2 hf0 ⊢
    have : y < 0 := by linarith only [b2, hn, hf0]
    refine ⟨⟨fun _ => hn, fun _ => this⟩, this.ne, ?_, ?_⟩
    · rw [abs_of_neg this]; linarith only [b2]
    · rw [abs_of_neg this]; linarith only [b1]
  · rw [abs_of_pos hp] at hb b1 b2 hf0 ⊢
    have : 0 < y := by linarith only [b1, hp, hf0]
    refine ⟨⟨fun h => absurd h (not_lt.2 this.le), fun h => absurd h (not_lt.2 hp.le)⟩,
      this.ne', ?_, ?_⟩
    · rw [abs_of_pos this]; linarith only [b1]
    · rw [abs_of_pos this]; linarith only [b2]

/-! ## The kernel's branch -/

private theorem scp_hasExc_false {E : List (ℕ × ℕ)} {ux : BitVec 32}
    (h : ∀ p ∈ E, ux ≠ BitVec.ofNat 32 p.1) : scpHasExc E ux.toNat = false := by
  unfold scpHasExc
  rw [List.any_eq_false]
  intro p hp he
  apply h p hp
  rw [beq_iff_eq] at he
  rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem maxR_ge : (1 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem scpFun_le (cos : Bool) (v : ℝ) : |scpFun cos v| ≤ 1 := by
  unfold scpFun; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- **The kernel's branch**: a finite `x` with `|x| ≥ 2^-12`. -/
theorem scp_main {cos : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK cos W E H near cq a b rest) (hax : ScpCell cos near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (hs : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    F32.IsRound m (scpFun cos (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (rndM m (scpKerM m cos W x))) := by
  have hw := F32.bits32_lt x
  have hlo : 1 / 4096 ≤ |F32.val x| := by
    have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
    have hw' : F32.wordAbs32 0x39800000 = 1 / 4096 := by unfold F32.wordAbs32; norm_num
    rw [hw'] at hc
    rcases Nat.lt_or_ge 0x39800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc.2.2 h').le
    · exact (hc.2.1 (by omega)).ge
  -- the axiom at `|x|`
  set A := ExecFloat.Binary.toNatBits x % 2 ^ 31 with hA
  have hxa := F32.abs_fin hx
  have hva := F32.val_abs hx
  have hwa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = A := by
    rw [F32.toNatBits_abs, F32.ax_toNat]
  have hF := hax _ hxa (by rw [hva]; linarith only [hlo])
  rw [hwa, hva, scpFun_abs] at hF
  set f := scpFun cos (F32.val x) with hfdef
  have hlo' : (1 : ℝ) / 4096 ≤ |F32.val x| := hlo
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (rndM m (scpKerM m cos W x)) with ⟨he, hne⟩ | ⟨p, hp, hpe, he⟩
  · rw [he]
    obtain ⟨yf, yerr, yflo⟩ := scpKer_spec h.ker m cos hx hlo'
    obtain ⟨hsg, hy0, hy1, hy2⟩ := scp_sign_of_err yerr yflo
    have hnx := scp_hasExc_false hne
    rw [F32.word32_toNat] at hnx
    generalize hlk : near.lookup A = o at hF
    cases o with
    | some n =>
      obtain ⟨f1, f2⟩ := hF
      have hmem := mem_of_lookup hlk
      have hck := List.all_eq_true.1 (h.nearOK m) _ hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hck
      have hyA : |val (scpKerM m cos W x)| =
          |val (scpKerM m cos W (ExecFloat.Binary.ofNatBits A))| := by
        rcases scp_word_split x with ⟨_, hxe⟩ | ⟨_, _, hxe⟩
        · rw [← hxe]
        · rw [hxe, scpKerM_neg]
          cases cos
          · have hyf : Fin64 (scpKerM m false W (ExecFloat.Binary.ofNatBits A)) := by
              rw [hxe, scpKerM_neg] at yf
              simp only [Bool.false_eq_true, ite_false] at yf
              have := neg_fin yf; rwa [scp_neg_neg] at this
            simp only [Bool.false_eq_true, ite_false]; rw [val_neg hyf, abs_neg]
          · simp only [ite_true]; rw [← hA]
      have hc : scpCellO n (scpKerM m cos W (ExecFloat.Binary.ofNatBits A)) = true := by
        rcases hck with ⟨h1, h2⟩ | h1
        · exfalso
          rcases scp_word_split x with ⟨hpos, _⟩ | ⟨_, hneg, _⟩
          · have hAx : A = ExecFloat.Binary.toNatBits x := by rw [hA]; exact Nat.mod_eq_of_lt hpos
            rw [← hAx] at hnx; simp [hnx] at h1
          · rw [← hneg] at h2; simp [hnx] at h2
        · exact h1
      obtain ⟨-, c1, c2, c3⟩ := scpCellO_spec hc
      rw [← hyA] at c1 c2 c3
      exact F32.isRound_of_cell_signed m n yf hy0 hsg c3 c1 c2 f1 f2
    | none =>
      obtain ⟨n, f1, f2⟩ := hF
      have hf1 := scpFun_le cos (F32.val x)
      refine F32.isRound_of_cell_signed m n yf hy0 hsg ?_ (by linarith only [f1, hy1])
        (by linarith only [f2, hy2]) ?_ ?_
      · have : |val (scpKerM m cos W x)| ≤ 1 + 1 / 2 ^ 48 := by
          have := mul_le_mul_of_nonneg_left hf1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 48)
          linarith only [hy2, hf1, this]
        have h2 : (1 + 1 / 2 ^ 48 : ℝ) ≤ F32.maxR := by
          rw [F32.maxR, F32.posMax_eq]; norm_num
        linarith only [this, h2]
      · have : 0 ≤ 1 / 2 ^ 48 * |f| := by positivity
        linarith only [f1, this]
      · have : 0 ≤ 1 / 2 ^ 48 * |f| := by positivity
        linarith only [f2, this]
  · rw [he]
    have hck := List.all_eq_true.1 h.excOK p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨hp32, hck⟩ := hck
    have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpe
      rwa [F32.word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32] at this
    have hxe : x = ExecFloat.Binary.ofNatBits p.1 := by
      rw [← hxw, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [← hxw, ← hA] at hck
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at hck
    generalize hlk : near.lookup A = o at hF hck
    generalize hz : ExecFloat.Binary.toRat? (f64w p.2) = oz at hck
    generalize hr : ExecFloat.Binary.toRat? (scpKerM .nearest cos W x) = orr at hck
    cases o with
    | none => exact absurd hck (by simp)
    | some n =>
    cases oz with
    | none => exact absurd hck (by simp)
    | some q =>
    cases orr with
    | none => exact absurd hck (by simp)
    | some r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨⟨⟨q0, q1⟩, q2⟩, q3⟩, q4⟩ := hck
    obtain ⟨f1, f2⟩ := hF
    have zf : Fin64 (f64w p.2) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (f64w p.2)) hz
    have zv : val (f64w p.2) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hz
    have rv : val (scpKerM .nearest cos W x) = r := ExecFloat.Binary.toReal_of_toRat?_eq_some hr
    obtain ⟨-, yerr, yflo⟩ := scpKer_spec h.ker .nearest cos hx hlo'
    obtain ⟨hsg, -, -, -⟩ := scp_sign_of_err yerr yflo
    rw [rv] at hsg
    have ha : |val (f64w p.2)| = ((abs q : ℚ) : ℝ) := by rw [zv, Rat.cast_abs]
    refine F32.isRound_of_cell_signed m n zf ?_ ?_ ?_ ?_ ?_ f1 f2
    · rw [zv]; exact_mod_cast q0
    · rw [zv, Rat.cast_lt_zero, q4, ← Rat.cast_lt_zero (K := ℝ)]; exact hsg
    · rw [ha, ← maxQ]; exact_mod_cast q3
    · rw [ha, ← g25Q_eq]; exact_mod_cast q1
    · rw [ha, ← g25Q_eq]; exact_mod_cast q2

/-! ## The whole function -/

private theorem one_isRound (m : Mode) :
    F32.IsRound m 1 (ExecFloat.Binary.ofNatBits 0x3f800000) := by
  have hw : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); simpa using this
  have e : (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = rndM m (f64w 0x3ff0000000000000) := by
    cases m <;> float_decide [rndM, f64w]
  rw [e]
  exact rndM_isRound m hw.1 (by rw [hw.2]; norm_num) (by rw [hw.2]; exact maxR_ge) (by norm_num)
    (by rw [hw.2])

/-- **Every finite input** (nonzero for sinf): the program's result in the mode `m` is the
rounding of `f(x)` in `m`. -/
theorem scpF_isRound {cos : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK cos W E H near cq a b rest) (hax : ScpCell cos near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : cos = false → F32.val x ≠ 0) :
    F32.IsRound m (scpFun cos (F32.val x)) (scpF m cos W E x) := by
  have hax' := F32.ax_toNat x
  have hfin := F32.fin_ax hx
  rw [hax', show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hfin
  unfold scpF
  dsimp only
  rw [hax', show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl,
    show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_left hfin]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
  · rw [ite_eq_left hs]
    have h1 : |F32.val x| < 1 / 2 ^ 12 := by
      have hc := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
      have hw : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
      rw [hw] at hc
      exact hc.1 hs
    by_cases hz : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = 0#32
    · rw [ite_eq_left hz]
      have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by rw [← hax', hz]; rfl
      have hv0 := (F32.val_word_sign x hx).2.2.2 hz'
      cases cos
      · exact absurd hv0 (h0 rfl)
      · simp only [ite_true, scpFun, hv0, Real.cos_zero]
        exact one_isRound m
    · rw [ite_eq_right hz]
      have hx0 : F32.val x ≠ 0 := by
        intro hv
        have : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
          intro h'; apply hz; apply BitVec.eq_of_toNat_eq; rw [hax', h']; rfl
        exact (F32.val_word_sign x hx).2.2.1 this hv
      cases cos
      · simp only [Bool.false_eq_true, ite_false, scpFun]
        exact scpTiny_sin m hx hx0 h1
      · simp only [ite_true, scpFun]
        exact scpTiny_cos m hx0 h1
  · rw [ite_eq_right hs]
    exact scp_main h hax m hx hs

/-- Every input that is not finite gives a NaN. -/
theorem scpF_nan (m : Mode) (cos : Bool) (W : ScpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : ¬ F32.Fin32 x) : ExecFloat.Binary.isNaN (scpF m cos W E x) = true := by
  have hw := F32.bits32_lt x
  have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
    by_contra hc; exact hx ((F32.fin_iff_word x).2 hc)
  unfold scpF
  dsimp only
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl, ite_eq_right (by omega)]
  decide

/-- The signed zeros: sinf returns them as they are. -/
theorem scpF_zero (m : Mode) (W : ScpWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : scpF m false W E x = x := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (F32.val_word_sign x hx).2.2.1 hc h0
  have hz' : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) = 0#32 := by
    apply BitVec.eq_of_toNat_eq; rw [F32.ax_toNat, hz]; rfl
  unfold scpF
  dsimp only
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    show (BitVec.ofNat 32 wcpTiny).toNat = 0x39800000 from rfl, hz]
  simp only [hz']
  rfl

/-! ## The promises in every mode -/

/-- What the CellPoly `sinf` promises in the mode `m`: the rounding of `sin x` in `m` on every
finite `x ≠ 0`, NaN on NaN and the infinities, and the signed zeros as they are. -/
def SinSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.IsRound m (Real.sin (F32.val x)) (f x)) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

/-- What the CellPoly `cosf` promises in the mode `m`: the rounding of `cos x` in `m` on every
finite `x`, NaN on NaN and the infinities. -/
def CosSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.IsRound m (Real.cos (F32.val x)) (f x)) ∧
  (∀ x : Binary32, ¬ F32.Fin32 x → ExecFloat.Binary.isNaN (f x) = true)

theorem scpF_sin {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK false W E H near cq a b rest) (hax : ScpCell false near) (m : Mode) :
    SinSpec32RM m (scpF m false W E) :=
  ⟨fun _ hx h0 => scpF_isRound h hax m hx (fun _ => h0), fun _ hx => scpF_nan m false W E hx,
    fun _ hx h0 => scpF_zero m W E hx h0⟩

theorem scpF_cos {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK true W E H near cq a b rest) (hax : ScpCell true near) (m : Mode) :
    CosSpec32RM m (scpF m true W E) :=
  ⟨fun _ hx => scpF_isRound h hax m hx (fun h => absurd h (by decide)),
    fun _ hx => scpF_nan m true W E hx⟩

/-! ## Round-to-nearest -/

private theorem gM (m : Mode) : Model.roundAt F32.fmt F32.maxR m = F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]
  exact Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) m

private theorem gmM (m : Mode) : Model.roundAt F32.fmt (-F32.maxR) m = -F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]
  exact Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨-16777215, 104, by norm_num, by norm_num, by norm_num⟩) m

/-- A rounding in `.nearest` of a `v` with `|v| ≤ 1` is finite: the correctly rounded value. -/
theorem scp_rn {v : ℝ} {y : Binary32} (hr : F32.IsRound .nearest v y) (hv : |v| ≤ 1) :
    F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v .nearest := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hM := maxR_ge
  have u := gM .nearest ▸ Model.roundAt_mono F32.fmt (show v ≤ F32.maxR by linarith only [h2, hM])
    .nearest
  have l := gmM .nearest ▸ Model.roundAt_mono F32.fmt (show -F32.maxR ≤ v by linarith only [h1, hM])
    .nearest
  unfold F32.IsRound at hr
  rw [ite_eq_left (abs_le.2 ⟨l, u⟩)] at hr
  exact ⟨hr.1, hr.2.1⟩

/-- The correctly rounded value in `.nearest` of a `v` with `2^-150 < |v| ≤ 1` is its rounding. -/
theorem scp_isRound_rn {v : ℝ} {y : Binary32} (hv : |v| ≤ 1) (h0 : 2 ^ (-150 : ℤ) < |v|)
    (hy : F32.Fin32 y ∧ F32.val y = Model.roundAt F32.fmt v .nearest) :
    F32.IsRound .nearest v y := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have hM := maxR_ge
  have u := gM .nearest ▸ Model.roundAt_mono F32.fmt (show v ≤ F32.maxR by linarith only [h2, hM])
    .nearest
  have l := gmM .nearest ▸ Model.roundAt_mono F32.fmt (show -F32.maxR ≤ v by linarith only [h1, hM])
    .nearest
  unfold F32.IsRound
  rw [ite_eq_left (abs_le.2 ⟨l, u⟩)]
  exact ⟨hy.1, hy.2, fun h => absurd h (F32.rn_ne_zero h0)⟩

/-- `f(x)` is above `2^-150` in magnitude at a nonzero binary32 `x`. -/
theorem scpFun_gt {cos : Bool} {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash}
    {near : List (ℕ × ℕ)} {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ}
    (h : ScpOK cos W E H near cq a b rest) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) : 2 ^ (-150 : ℤ) < |scpFun cos (F32.val x)| := by
  rw [show (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 by norm_num]
  have e32 : (1 : ℝ) / 2 ^ 150 < 1 / 2 ^ 32 := by norm_num
  by_cases hlo : 1 / 4096 ≤ |F32.val x|
  · obtain ⟨-, -, yflo⟩ := scpKer_spec h.ker .nearest cos hx hlo
    exact lt_of_lt_of_le e32 yflo
  · push Not at hlo
    have hlo' : |F32.val x| < 1 / 2 ^ 12 := by norm_num at hlo ⊢; exact hlo
    cases cos
    · have hpos : 0 < |F32.val x| := abs_pos.2 h0
      obtain ⟨t1, -⟩ := scp_sin_tiny hpos hlo'
      have hg := scp_abs_ge hx h0
      have e : |Real.sin (F32.val x)| = Real.sin |F32.val x| :=
        Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith only [hlo', Real.pi_gt_three])
      norm_num at hg
      have k : |F32.val x| * (1 / 2) ≤ |F32.val x| * (1 - 1 / 2 ^ 25) :=
        mul_le_mul_of_nonneg_left (by norm_num) hpos.le
      simp only [scpFun, Bool.false_eq_true, ite_false]
      rw [e]
      linarith only [t1, k, hg]
    · obtain ⟨t1, -⟩ := scp_cos_tiny h0 hlo'
      simp only [scpFun, ite_true]
      rw [abs_of_pos (by linarith only [t1])]
      linarith only [t1, e32]

/-- **Round-to-nearest from the promise `.cr`**: the current `mathri_sinf_cr` keeps
`SinSpec32RM .nearest`. -/
theorem sinSpecRM_of_CR {W : ScpWords} {E : List (ℕ × ℕ)} {H : ExHash} {near : List (ℕ × ℕ)}
    {cq : List ℚ} {a : ScpAcc} {b : ℚ} {rest : List ℚ} (h : ScpOK false W E H near cq a b rest)
    {f : Binary32 → Binary32} (hf : SinSpecCR f) : SinSpec32RM .nearest f := by
  refine ⟨fun x hx h0 => ?_, hf.2.1, hf.2.2⟩
  have := scpFun_gt h hx h0
  simp only [scpFun, Bool.false_eq_true, ite_false] at this
  exact scp_isRound_rn (Real.abs_sin_le_one _) this (hf.1 x hx)

/-- **Round-to-nearest**: the promise `.cr` of `sinf` (`SinSpecCR`). -/
theorem sinSpecCR_of_RM {f : Binary32 → Binary32} (h : SinSpec32RM .nearest f) : SinSpecCR f := by
  refine ⟨fun x hx => ?_, h.2.1, h.2.2⟩
  by_cases h0 : F32.val x = 0
  · rw [h.2.2 x hx h0, h0, Real.sin_zero]
    refine ⟨hx, ?_⟩
    exact (Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num, by norm_num⟩) _).symm
  · exact scp_rn (h.1 x hx h0) (Real.abs_sin_le_one _)

end Mathri.Sin
