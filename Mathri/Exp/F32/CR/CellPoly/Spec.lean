/-
The CellPoly `mathri_expf_cr` is correctly rounded in every rounding mode (`efCPF_isRound`), from
the axiom `Mathri.TMD.expf_cell` and the checks of `EfCPOK`:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `6·2^-52·e^x` of `e^x` (`efCPKer_spec`, `efCPQ_acc`, and the reduction's error), so in the cell
  of `e^x`;
* every listed input is an exception whose binary64 lies in the cell (`efCPExcOK`), or a hard input
  whose kernel result does in each mode (`efCPHardEval` by evaluation, `efCPHardOK` against the
  cell): `efCPCover`.

Unlike `mathri_exp2f_cr` there is no rational check of the listed inputs: the reduction of `expf`
rounds in the mode, so the program is run on each of them in each mode instead.

A binary64 in the cell of `e^x` on the 25-bit grid rounds like `e^x` in every mode
(`Mathri.F32.roundAt_cell`), and its rounding has the sign and range that `F32.IsRound` asks
(`Mathri.F64.rndM_isRound`).
-/
module

public import Mathri.Exp.F32.CR.CellPoly.Fn
public import Mathri.Exp.F32.CR.CellPoly.Err
public import Mathri.Exp.F32.CR.CellPoly.Poly
public import Mathri.Exp.F32.CR.CellPoly.TMD
public import Mathri.Exp.Spec
public import Mathri.F32.Directed
public import Mathri.F32.Special
import Mathri.F32.Class
import Mathri.Exp.F32.CR.CellPoly.Tiny
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.Exp2.F32.Spec
import Mathri.F32.Cell
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32 zero32)

/-! ## The checks -/

/-- Every exception `(w, z)` is a binary32 word listed in `near` with a cell `n` that holds the
binary64 `z`. -/
def efCPExcOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- A positive binary64 equal to the grid point `g25 s`, at most the largest binary32. -/
def efCPAt (s : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => decide (0 < q) && decide (q = g25Q s) && decide (q ≤ 16777215 * 2 ^ 104)
  | none => false

/-- A binary64 that rounds in the mode `m` like the cell `n`: in the cell `n` or a neighbour that
rounds the same way in `m` (`F32.cellSel`), with the ends that `cpInCellM` admits, or exactly the
binary32 that `m` selects for the cell. In the directed modes two cells round alike; a hard input's
result may lie in either. Rounding to nearest, it may be the binary32 at an end of the cell. -/
def efCPInM (m : Mode) (n : ℕ) (z : Binary64) : Bool :=
  ([n - 1, n, n + 1].any fun n' => decide (F32.cellSel m n' = F32.cellSel m n) && cpInCellM m n' z)
    || efCPAt (F32.cellSel m n) z

/-- Every hard input `(w, ys)` is listed in `near` with a cell `n`, and the binary64 word of `ys`
at `modeIx m` rounds like that cell in each mode `m` (`efCPInM`). -/
def efCPHardOK (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => match near.lookup p.1 with
    | some n => allModes.all fun m => efCPInM m n (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- At every hard input `(w, ys)` the kernel's result in the mode `m` is the word of `ys` at
`modeIx m`: a check by evaluation. -/
def efCPHardEval (m : Mode) (E : EfWords) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p =>
    decide (efKerM m E (ExecFloat.Binary.ofNatBits p.1) = f64w (p.2.getD (modeIx m) 0))

/-- Every listed input is a hard input or an exception. -/
def efCPCover (near X : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  near.all fun p => (hard.map Prod.fst).contains p.1 || (X.map Prod.fst).contains p.1

/-- The checks of one instance of the CellPoly `mathri_expf_cr`, beside the axiom. -/
structure EfCPOK (E : EfWords) (c1 c2 c3 c4 c5 : ℚ) (n : ℕ) (il : ℚ) (X near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  inst : CPInst E.W c1 c2 c3 c4 c5
  red : EfRedInst E n il
  poly : EfPolyOK c1 c2 c3 c4 c5
  cover : efCPCover near X hard = true
  excOK : efCPExcOK X near = true
  hardOK : efCPHardOK near hard = true
  hardEval : ∀ m : Mode, efCPHardEval m E hard = true

/-- What the CellPoly `mathri_expf_cr` promises in the mode `m`: on every finite input the
rounding of `e^x` in `m` (`F32.IsRound`, overflow and the sign of zero included), and the ends of
`expf`. -/
def ExpSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.IsRound m (Real.exp (F32.val x)) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = zero32

private theorem efCPAt_spec {s : ℕ} {z : Binary64} (h : efCPAt s z = true) :
    Fin64 z ∧ 0 < val z ∧ val z = F32.g25 s ∧ val z ≤ F32.maxR := by
  unfold efCPAt at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, by rw [hv]; exact_mod_cast h0, by rw [hv, h1, g25Q_eq], ?_⟩
    rw [hv, F32.maxR, F32.posMax_eq]
    have := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at this
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

/-- `x < 128·log 2` for a binary32 is `x/log 2 ≤ 128 - 2^-17`. -/
private theorem lt128 {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x < 128 * Real.log 2) :
    F32.val x / Real.log 2 ≤ 128 - 1 / 2 ^ 17 := by
  refine ef_hi hx ?_
  rw [wHiE_spec.2]
  have := log2_hi
  have : 128 * (Mathri.Real.ln2Hi : ℝ) ≤ 11629080 / 2 ^ 17 := by unfold Mathri.Real.ln2Hi; norm_num
  linarith

/-- **Round-to-nearest**: a function that rounds `e^x` in `.nearest` keeps the family's promise
`.cr` (`ExpSpec32CR`): `+∞` from `128·log 2` up and `+0` from `-150·log 2` down follow from the
rounding. -/
theorem expSpec32CR_of_RM {f : Binary32 → Binary32} (h : ExpSpec32RM .nearest f) :
    ExpSpec32CR f := by
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, ⟨fun x hx hge => ?_, fun x hx hle => ?_, h.2⟩⟩
  · have hB := Mathri.Real.exp_eq_two_rpow (F32.val x)
    have hv := e2_range (y := Real.exp (F32.val x)) (lt128 hx hlt)
      (by rw [hB]; simpa using (Mathri.Real.two_rpow_pos (F32.val x / Real.log 2)).le)
    rw [abs_of_pos (Real.exp_pos _)] at hv
    have h1 : Model.roundAt F32.fmt (Real.exp (F32.val x)) .nearest ≤ F32.maxR :=
      hM ▸ Model.roundAt_mono F32.fmt hv _
    have h0 : 0 ≤ Model.roundAt F32.fmt (Real.exp (F32.val x)) .nearest :=
      hz ▸ Model.roundAt_mono F32.fmt (Real.exp_pos _).le _
    have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [ite_eq_left (by rw [abs_of_nonneg h0]; exact h1)] at hr
    exact ⟨hr.1, hr.2.1⟩
  · have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
      Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
    have hv : (2 : ℝ) ^ 128 ≤ Real.exp (F32.val x) := by
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e, Mathri.Real.exp_eq_two_rpow]
      refine Mathri.Real.two_rpow_le ?_
      rw [le_div_iff₀ Mathri.Real.log2_pos]; push_cast; exact hge
    have hr' : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt (Real.exp (F32.val x)) .nearest :=
      hg ▸ Model.roundAt_mono F32.fmt hv _
    have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; linarith only [hr', hmax]),
      ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
    exact hr
  · have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [roundAt_exp_tiny hle] at hr
    rw [ite_eq_left (by rw [abs_zero, F32.maxR, F32.posMax_eq]; positivity)] at hr
    obtain ⟨hf, hv0, hs⟩ := hr
    have hs' : F32.signBit (f x) = false := by
      have := (hs rfl).not.2 (not_lt.2 (Real.exp_pos _).le)
      simpa using this
    have hw := F32.word_zero hf (hv0.trans (by rfl))
    unfold F32.signBit at hs'
    simp only [decide_eq_false_iff_not, not_le] at hs'
    have hb : ExecFloat.Binary.toNatBits (f x) = 0 := by omega
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (f x), hb]; rfl

/-! ## The kernel path -/

/-- The kernel's error against `e^x`, from its error against `Q`, that of `Q` against `A`, and the
reduction's. -/
private theorem err_total {Q y A B : ℝ} (hB : 0 < B) (hQA : |Q - A| ≤ 15 / 2 ^ 54 * A)
    (hAB : |A - B| ≤ 14 / 10 / 2 ^ 56 * B) (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) :
    |y - B| ≤ 6 / 2 ^ 52 * B := by
  have hA := (abs_le.1 hAB).2
  have hQ := (abs_le.1 hQA).2
  have e : |y - B| ≤ |y - Q| + |Q - A| + |A - B| := by
    rw [show y - B = (y - Q) + (Q - A) + (A - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _ |>.trans (le_of_eq (by ring)))
  linarith only [e, hy, hQA, hAB, hA, hQ, hB]

/-- The kernel is within `6·2^-52·e^x` of `e^x`, and finite. -/
theorem efCPKer_exp (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : CPInst E.W c1 c2 c3 c4 c5) (hR : EfRedInst E n il) (hP : EfPolyOK c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    Fin64 (efKerM m E x) ∧
      |val (efKerM m E x) - Real.exp (F32.val x)| ≤ 6 / 2 ^ 52 * Real.exp (F32.val x) := by
  obtain ⟨k, r, hra, hrd, hf, hy⟩ := efCPKer_spec m hI hR hx hlo hhi
  refine ⟨hf, ?_⟩
  set X := F32.val x / Real.log 2
  set A := (2 : ℝ) ^ ((k : ℝ) / 64 + r) with hAd
  set B := Real.exp (F32.val x)
  have hB : B = 2 ^ X := Mathri.Real.exp_eq_two_rpow _
  have hB0 : 0 < B := Real.exp_pos _
  have hQ := efCPQ_acc hI hP (x := (k : ℝ) / 64 + r) (k := k)
    (by rw [show (k : ℝ) / 64 + r - k / 64 = r by ring]; exact hra)
  rw [show (k : ℝ) / 64 + r - k / 64 = r by ring] at hQ
  have hd : |(k : ℝ) / 64 + r - X| ≤ 1 / 2 ^ 56 := by
    rw [show (k : ℝ) / 64 + r - X = r - (X - k / 64) by ring]; exact hrd
  have hε := two_rpow_sub_one_small56 hd
  have hAB : A = B * 2 ^ ((k : ℝ) / 64 + r - X) := by
    rw [hB, hAd, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hAB' : |A - B| ≤ 14 / 10 / 2 ^ 56 * B := by
    rw [hAB, show B * 2 ^ ((k : ℝ) / 64 + r - X) - B = B * (2 ^ ((k : ℝ) / 64 + r - X) - 1) by ring,
      abs_mul, abs_of_pos hB0, mul_comm]
    exact mul_le_mul_of_nonneg_right hε hB0.le
  exact err_total hB0 hQ hAB' hy

/-- The cell of `e^x` for a listed input, from the axiom. -/
private theorem cell_of_lookup {near : List (ℕ × ℕ)} (hax : Mathri.TMD.ExpfCell near)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 * Real.log 2 < F32.val x)
    (hhi : F32.val x < 128 * Real.log 2) (hn : 1 / 2 ^ 26 ≤ |F32.val x|) {n : ℕ}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    F32.g25 n < Real.exp (F32.val x) ∧ Real.exp (F32.val x) < F32.g25 (n + 1) := by
  have h := hax x hx hlo hhi hn
  rw [hl] at h
  exact h

/-- **The kernel path**: for `2^-26 ≤ |x|` between the thresholds, the exceptions around the
rounded kernel give the rounding of `e^x` in `m`. -/
theorem efCP_main {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ} {X near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)}
    (h : EfCPOK E c1 c2 c3 c4 c5 n0 il X near hard) (hax : Mathri.TMD.ExpfCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) ≤ F32.val x)
    (hhi : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32))
    (hn : 1 / 2 ^ 26 ≤ |F32.val x|) :
    F32.IsRound m (Real.exp (F32.val x))
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (efKerM m E x))) := by
  have hB0 := Real.exp_pos (F32.val x)
  have hL0 := Mathri.Real.log2_pos
  have hlo1 := ef_lo' hlo
  have hhi1 := ef_hi hx hhi
  have hlo2 : -150 * Real.log 2 < F32.val x := by
    have := (lt_div_iff₀ hL0).1 hlo1; linarith only [this]
  have hhi2 : F32.val x < 128 * Real.log 2 := by
    have := (div_le_iff₀ hL0).1 hhi1
    have : (0 : ℝ) < 1 / 2 ^ 17 * Real.log 2 := by positivity
    linarith
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (efKerM m E x))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    obtain ⟨hyf, hyX⟩ := efCPKer_exp m h.inst h.red h.poly hx hlo1 (by linarith only [hhi1])
    set y := efKerM m E x
    have hmax : val y ≤ F32.maxR := by
      have h45 : |val y - (2 : ℝ) ^ (F32.val x / Real.log 2)| ≤
          1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x / Real.log 2) := by
        rw [← Mathri.Real.exp_eq_two_rpow]
        exact hyX.trans (mul_le_mul_of_nonneg_right (by norm_num) hB0.le)
      exact (le_abs_self _).trans (e2_range45 hhi1 h45)
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none =>
      -- far from the grid: the axiom's cell holds `e^x ± 2^-49·e^x`, and with it `y`
      have hc := hax x hx hlo2 hhi2 hn
      rw [hl] at hc
      obtain ⟨n, h1, h2⟩ := hc
      unfold Mathri.TMD.expfCellB at h1 h2
      have hb : 6 / 2 ^ 52 * Real.exp (F32.val x) < 1 / 2 ^ 49 * Real.exp (F32.val x) :=
        mul_lt_mul_of_pos_right (by norm_num) hB0
      have hb0 : 0 < 1 / 2 ^ 49 * Real.exp (F32.val x) := by positivity
      have hy := abs_le.1 hyX
      exact isRound_of_cell m hyf hmax (n := n) (by linarith only [h1, hy.1, hb])
        (by linarith only [h2, hy.2, hb]) (by linarith only [h1, hb0])
        (by linarith only [h2, hb0])
    | some n =>
      obtain ⟨hv1, hv2⟩ := cell_of_lookup hax hx hlo2 hhi2 hn hl
      -- a listed input that is no exception: a hard input, evaluated in each mode
      have hcov := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
      have hh : (hard.map Prod.fst).contains (ExecFloat.Binary.toNatBits x) = true := by
        simp only [Bool.or_eq_true] at hcov
        refine hcov.resolve_right ?_
        intro hc
        obtain ⟨b, hb⟩ : ∃ b, (ExecFloat.Binary.toNatBits x, b) ∈ X := by simpa using hc
        exact hnone _ hb rfl
      obtain ⟨ys, hp⟩ : ∃ ys, (ExecFloat.Binary.toNatBits x, ys) ∈ hard := by simpa using hh
      have hys := List.all_eq_true.1 h.hardOK _ hp
      simp only [hl] at hys
      have hev := List.all_eq_true.1 (h.hardEval m) _ hp
      simp only [decide_eq_true_eq, ExecFloat.Binary.ofNatBits_toNatBits] at hev
      have hc := List.all_eq_true.1 hys m (mem_allModes m)
      rw [← hev] at hc
      unfold efCPInM at hc
      have hB := F32.roundAt_cell m n hv1 hv2
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · obtain ⟨n', -, hn'⟩ := List.any_eq_true.1 hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn'
        obtain ⟨hsel, hc'⟩ := hn'
        obtain ⟨-, apos, a1, a2, alo, ahi, -⟩ := cpInCellM_spec hc'
        exact rndM_isRound m hyf apos hmax hB0
          ((F32.roundAt_cell_closed m n' a1 a2 alo ahi).trans (by rw [hsel]; exact hB.symm))
      · -- exactly the binary32 selected: it rounds to itself
        obtain ⟨-, apos, ha, -⟩ := efCPAt_spec hc
        refine rndM_isRound m hyf apos hmax hB0 ?_
        rw [ha, hB, ← hB]
        exact Model.roundAt_of_genericFormat F32.fmt
          (Model.genericFormat_roundAt F32.fmt (Real.exp (F32.val x)) m) m
  · -- an exception: its binary64 lies in the cell of `e^x`
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      obtain ⟨hv1, hv2⟩ := cell_of_lookup hax hx hlo2 hhi2 hn hl
      exact isRound_of_cell m zf zmax z1 z2 hv1 hv2

/-! ## The shell -/

/-- **Every finite input**: the program's result in the mode `m` is the rounding of `e^x` in `m`. -/
theorem efCPF_isRound {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : EfCPOK E c1 c2 c3 c4 c5 n0 il X near hard) (hax : Mathri.TMD.ExpfCell near) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.IsRound m (Real.exp (F32.val x)) (efCPF m E X x) := by
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x32800000) (by norm_num)
  have hcv : F32.wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hnear : (BitVec.ofNat 32 wCPNear).toNat = 0x32800000 := rfl
  have hfin := e2_finlt hx
  rw [F32.word_abs_toNat _ hw] at hfin
  obtain ⟨hHf, hHv⟩ := wHiE_spec
  obtain ⟨hLf, hLv⟩ := wLoE_spec
  have hL0 := Mathri.Real.log2_pos
  unfold efCPF
  dsimp only
  rw [F32.word_abs_toNat _ hw, hnear]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000
  · rw [ite_eq_left hs]; exact efCP_tiny m hx (hc.1 hs)
  · rw [ite_eq_right hs, ite_eq_left hfin]
    have hn : 1 / 2 ^ 26 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x32800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    by_cases h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32)
    · rw [ite_eq_left ((F32.lt_iff hx hHf).2 h1)]
      by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)
      · rw [ite_eq_left ((F32.lt_iff hx hLf).2 h2)]
        refine e2CP_under m (Real.exp_pos _) ?_
        -- `x ≤ -(13627828 + 1)·2^-17 < -150·log 2`
        rw [hLv] at h2
        have h3 := f32_succ17 hx (m := 13627828) (by norm_num) (by push_cast; linarith only [h2])
        have h4 : F32.val x / Real.log 2 < -150 := by
          rw [div_lt_iff₀ hL0]
          have := log2_hi
          have : -(13627828 + 1 : ℝ) / 2 ^ 17 < -150 * (Mathri.Real.ln2Hi : ℝ) := by
            unfold Mathri.Real.ln2Hi; norm_num
          push_cast at h3
          linarith
        rw [Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
        exact Mathri.Real.two_rpow_lt (by push_cast; exact h4)
      · rw [ite_eq_right (fun h' => h2 ((F32.lt_iff hx hLf).1 h'))]
        exact efCP_main h hax m hx (not_lt.1 h2) h1 hn
    · rw [ite_eq_right (fun h' => h1 ((F32.lt_iff hx hHf).1 h'))]
      refine e2CP_big m ?_
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e, Mathri.Real.exp_eq_two_rpow]
      refine Mathri.Real.two_rpow_le ?_
      rw [le_div_iff₀ hL0]
      rw [hHv] at h1
      have := log2_hi
      have : 128 * (Mathri.Real.ln2Hi : ℝ) ≤ 11629080 / 2 ^ 17 := by
        unfold Mathri.Real.ln2Hi; norm_num
      push_cast
      linarith

/-- The non-finite inputs: NaN to NaN, `+∞` to `+∞`, `-∞` to `+0`. -/
theorem efCPF_special (m : Mode) (E : EfWords) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (efCPF m E X x) = true) ∧
    efCPF m E X inf32 = inf32 ∧ efCPF m E X ninf32 = zero32 := by
  have hnear : (BitVec.ofNat 32 wCPNear).toNat = 0x32800000 := rfl
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold efCPF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hnear, hinf]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold efCPF inf32; simp +decide only [ite_true, ite_false]
  · unfold efCPF ninf32 zero32; simp +decide only [ite_true, ite_false]

/-- **The CellPoly `mathri_expf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem efCPFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : EfCPOK E c1 c2 c3 c4 c5 n0 il X near hard) (hax : Mathri.TMD.ExpfCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    ExpSpec32RM m ((efCPFn E X H name).runM m) := by
  rw [show (efCPFn E X H name).runM m = efCPF m E X from funext (efCPFn_runM m E hH name)]
  exact ⟨fun x hx => efCPF_isRound h hax m hx, efCPF_special m E X⟩

end Mathri.Exp
