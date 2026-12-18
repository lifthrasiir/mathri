/-
`mathri_exp10f_cr` is correctly rounded in every rounding mode (`e10CPF_isRound`), from
the axiom `Mathri.TMD.exp10f_cell` and the checks of `E10CPOK`:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `6·2^-52·10^x` of `10^x` (`e10CPKer_exp`: the core of `mathri_exp2f_cr` in any mode,
  `Mathri.Exp2.e2CoreCP_spec`, the polynomial's accuracy `Mathri.Exp.efCPQ_acc`, and the
  reduction `e10RedM`), so in the cell of `10^x`;
* every listed input is an exception whose binary64 lies in the cell (`e10CPExcOK`), or a hard input
  whose kernel result does in each mode (`e10CPHardEval` by evaluation, `Mathri.Exp.efCPInM`
  against the cell): `Mathri.Exp.efCPCover`;
* the integers `1 … 10` are exceptions whose binary64 is `10^x` itself (`e10ExactOK`), which every
  mode returns exactly.

A binary64 in the cell of `10^x` on the 25-bit grid rounds like `10^x` in every mode
(`Mathri.F32.roundAt_cell`), and its rounding has the sign and range that `F32.IsRound` asks
(`Mathri.F64.rndM_isRound`).
-/
module

public import Mathri.Exp10.F32.CR.Fn
public import Mathri.Exp10.F32.CR.TMD
public import Mathri.Exp10.F32.Red
public import Mathri.Exp10.F32.Ends
public import Mathri.Exp.F32.CR.Poly
public import Mathri.Exp.F32.CR.Spec
public import Mathri.Exp2.F32.CR.Err
public import Mathri.Exp10.Spec
public import Mathri.F32.Directed
public import Mathri.F32.Special
public import Mathri.F32.Decode
import Mathri.Exp10.F32.CR.Tiny
import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.Exp2.F32.Spec
import Mathri.F32.Cell
import Mathri.F32.Class
import Mathri.Exp.F32.CR.Err
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.F64.ModeRound
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32 zero32)

/-! ## The checks -/

/-- The exact results: `(n, w, z)` with `w` the word of the binary32 `n` and `z` that of the
binary64 `10^n`, `1 ≤ n ≤ 10`. -/
def e10ExactOK (exact : List (ℕ × ℕ × ℕ)) : Bool :=
  exact.all fun t => decide (1 ≤ t.1) && decide (t.1 ≤ 10) &&
    Mathri.F32.decodes t.2.1 (t.1 : ℚ) && decodes t.2.2 ((10 : ℚ) ^ t.1)

/-- Every exception `(w, z)` is a binary32 word listed in `near` with a cell `n` that holds the
binary64 `z` (and not one of the integers `1 … 10`, which the axiom leaves out), or one of the
exact results. -/
def e10CPExcOK (X near : List (ℕ × ℕ)) (exact : List (ℕ × ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => !Mathri.TMD.exp10fExact.contains p.1 && cpInCell n (f64w p.2)
    | none => exact.any fun t => decide (t.2.1 = p.1) && decide (t.2.2 = p.2)

/-- Every word of `Mathri.TMD.exp10fExact` is an exception. -/
def e10ExactCover (X : List (ℕ × ℕ)) : Bool :=
  Mathri.TMD.exp10fExact.all fun w => (X.map Prod.fst).contains w

/-- At every hard input `(w, ys)` the kernel's result in the mode `m` is the word of `ys` at
`modeIx m`: a check by evaluation. -/
def e10CPHardEval (m : Mode) (E : EfWords) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p =>
    decide (efKerM m E (ExecFloat.Binary.ofNatBits p.1) = f64w (p.2.getD (modeIx m) 0))

/-- The checks of one instance of `mathri_exp10f_cr`, beside the axiom. -/
structure E10CPOK (E : EfWords) (c1 c2 c3 c4 c5 : ℚ) (n : ℕ) (il : ℚ) (X near : List (ℕ × ℕ))
    (exact : List (ℕ × ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Prop where
  inst : CPInst E.W c1 c2 c3 c4 c5
  red : E10RedInst E n il
  poly : EfPolyOK c1 c2 c3 c4 c5
  cover : efCPCover near X hard = true
  excOK : e10CPExcOK X near exact = true
  exactOK : e10ExactOK exact = true
  exactCover : e10ExactCover X = true
  hardOK : efCPHardOK near hard = true
  hardEval : ∀ m : Mode, e10CPHardEval m E hard = true

/-- What `mathri_exp10f_cr` promises in the mode `m`: on every finite input the rounding of
`10^x` in `m` (`F32.IsRound`, overflow and the sign of zero included), and the ends of `exp10f`. -/
def Exp10Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.IsRound m ((10 : ℝ) ^ F32.val x) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = zero32

private theorem efCPAt_spec' {s : ℕ} {z : Binary64} (h : efCPAt s z = true) :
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

/-- `10^x` below `128·log10 2` is at most the largest binary32. -/
private theorem exp10_le_max {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x * Real.log 10 < 128 * Real.log 2) : (10 : ℝ) ^ F32.val x ≤ F32.maxR := by
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := e10_hi_ge hc
    have := mul_log10_lt_iff.1 h
    linarith
  have hX := e10_hi hx h1
  have hv := e10_range45 hX (y := (10 : ℝ) ^ F32.val x)
    (by rw [exp10_eq_two_rpow, sub_self, abs_zero]; positivity)
  rw [abs_of_pos (exp10_pos _)] at hv
  rw [F32.maxR]; exact hv

/-- **Round-to-nearest**: a function that rounds `10^x` in `.nearest` keeps the family's promise
`.cr` (`Exp10Spec32CR`): `+∞` from `128·log10 2` up and `+0` from `-150·log10 2` down follow from
the rounding. -/
theorem exp10Spec32CR_of_RM {f : Binary32 → Binary32} (h : Exp10Spec32RM .nearest f) :
    Exp10Spec32CR f := by
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hmax : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, ⟨fun x hx hge => ?_, fun x hx hle => ?_, h.2⟩⟩
  · have hv := exp10_le_max hx hlt
    have h1 : Model.roundAt F32.fmt ((10 : ℝ) ^ F32.val x) .nearest ≤ F32.maxR :=
      hM ▸ Model.roundAt_mono F32.fmt hv _
    have h0 : 0 ≤ Model.roundAt F32.fmt ((10 : ℝ) ^ F32.val x) .nearest :=
      hz ▸ Model.roundAt_mono F32.fmt (exp10_pos _).le _
    have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [ite_eq_left (by rw [abs_of_nonneg h0]; exact h1)] at hr
    exact ⟨hr.1, hr.2.1⟩
  · have hg : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) .nearest = 2 ^ 128 :=
      Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) _
    have hv : (2 : ℝ) ^ 128 ≤ (10 : ℝ) ^ F32.val x := by
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e, exp10_eq_two_rpow]
      refine Mathri.Real.two_rpow_le ?_
      push_cast; exact le_mul_log10_iff.1 hge
    have hr' : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt ((10 : ℝ) ^ F32.val x) .nearest :=
      hg ▸ Model.roundAt_mono F32.fmt hv _
    have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; linarith only [hr', hmax]),
      ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
    exact hr
  · have hr := h.1 x hx
    unfold F32.IsRound at hr
    rw [roundAt_exp10_tiny (mul_log10_le_iff.1 hle)] at hr
    rw [ite_eq_left (by rw [abs_zero, F32.maxR, F32.posMax_eq]; positivity)] at hr
    obtain ⟨hf, hv0, hs⟩ := hr
    have hs' : F32.signBit (f x) = false := by
      have := (hs rfl).not.2 (not_lt.2 (exp10_pos _).le)
      simpa using this
    have hw := F32.word_zero hf (hv0.trans (by rfl))
    unfold F32.signBit at hs'
    simp only [decide_eq_false_iff_not, not_le] at hs'
    have hb : ExecFloat.Binary.toNatBits (f x) = 0 := by omega
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (f x), hb]; rfl

/-! ## The kernel path -/

/-- The kernel's error against `10^x`, from its error against `Q`, that of `Q` against `A`, and
the reduction's. -/
private theorem err_total {Q y A B : ℝ} (hB : 0 < B) (hQA : |Q - A| ≤ 15 / 2 ^ 54 * A)
    (hAB : |A - B| ≤ 14 / 10 / 2 ^ 56 * B) (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) :
    |y - B| ≤ 6 / 2 ^ 52 * B := by
  have hA := (abs_le.1 hAB).2
  have hQ := (abs_le.1 hQA).2
  have e : |y - B| ≤ |y - Q| + |Q - A| + |A - B| := by
    rw [show y - B = (y - Q) + (Q - A) + (A - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _ |>.trans (le_of_eq (by ring)))
  linarith only [e, hy, hQA, hAB, hA, hQ, hB]

/-- The kernel is within `6·2^-52·10^x` of `10^x`, and finite. -/
theorem e10CPKer_exp (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : CPInst E.W c1 c2 c3 c4 c5) (hR : E10RedInst E n il) (hP : EfPolyOK c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x * (Real.log 10 / Real.log 2))
    (hhi : F32.val x * (Real.log 10 / Real.log 2) < 129) :
    Fin64 (efKerM m E x) ∧
      |val (efKerM m E x) - (10 : ℝ) ^ F32.val x| ≤ 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := e10RedM m hR hx hlo hhi
  obtain ⟨hf, hy, -⟩ :=
    e2CoreCP_spec m hI (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  set r := val (add64M m (sub64M m (mul64M m (extM m x) (f64w E.wIH))
    (sub64M m (add64M m (mul64M m (extM m x) (f64w E.wIH)) (f64w wSH)) (f64w wSH)))
      (mul64M m (extM m x) (f64w E.wIL)))
  set X := F32.val x * (Real.log 10 / Real.log 2)
  set A := (2 : ℝ) ^ ((k : ℝ) / 64 + r) with hAd
  set B := (10 : ℝ) ^ F32.val x
  have hB : B = 2 ^ X := exp10_eq_two_rpow _
  have hB0 : 0 < B := exp10_pos _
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

/-- An exact result: the binary32 `x` is an integer `n`, and `z` is `10^n`. -/
private theorem exact_isRound (m : Mode) {exact : List (ℕ × ℕ × ℕ)} (hok : e10ExactOK exact = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ exact) {x : Binary32} (hxw : ExecFloat.Binary.toNatBits x = t.2.1) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x) (rndM m (f64w t.2.2)) := by
  have h := List.all_eq_true.1 hok t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h10⟩, hw⟩, hz⟩ := h
  obtain ⟨-, hxv⟩ := Mathri.F32.of_decodes hw
  obtain ⟨hzf, hzv⟩ := of_decodes hz
  have hx : (ExecFloat.Binary.ofNatBits t.2.1 : Binary32) = x := by
    rw [← hxw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx] at hxv
  push_cast at hxv hzv
  have hv : (10 : ℝ) ^ F32.val x = (10 : ℝ) ^ t.1 := by rw [hxv, Real.rpow_natCast]
  have hpos : (0 : ℝ) < (10 : ℝ) ^ t.1 := by positivity
  refine rndM_isRound m hzf (by rw [show val (f64w t.2.2) = (10 : ℝ) ^ t.1 from hzv]; exact hpos)
    ?_ (exp10_pos _) (by rw [hv, show val (f64w t.2.2) = (10 : ℝ) ^ t.1 from hzv])
  rw [show val (f64w t.2.2) = (10 : ℝ) ^ t.1 from hzv, F32.maxR, F32.posMax_eq]
  calc (10 : ℝ) ^ t.1 ≤ 10 ^ 10 := pow_le_pow_right₀ (by norm_num) h10
    _ ≤ _ := by norm_num

/-- What the kernel path needs of a kernel `K` (`efKerM`, or one with FMA), beside the axiom: its
accuracy, and the checks of `E10CPOK` with `K`'s results at the hard inputs. -/
structure E10CPKerOK (K : Mode → Binary32 → Binary64) (X near : List (ℕ × ℕ))
    (exact : List (ℕ × ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Prop where
  ker : ∀ (m : Mode) (x : Binary32), F32.Fin32 x →
    -150 < F32.val x * (Real.log 10 / Real.log 2) →
    F32.val x * (Real.log 10 / Real.log 2) < 129 →
    Fin64 (K m x) ∧ |val (K m x) - (10 : ℝ) ^ F32.val x| ≤ 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x
  cover : efCPCover near X hard = true
  excOK : e10CPExcOK X near exact = true
  exactOK : e10ExactOK exact = true
  exactCover : e10ExactCover X = true
  hardOK : efCPHardOK near hard = true
  hardEval : ∀ m : Mode, (hard.all fun p =>
    decide (K m (ExecFloat.Binary.ofNatBits p.1) = f64w (p.2.getD (modeIx m) 0))) = true

/-- **The kernel path** for a kernel `K`: for `2^-27 ≤ |x|` between the thresholds, the exceptions
around the rounded kernel give the rounding of `10^x` in `m`. -/
theorem e10K_main {K : Mode → Binary32 → Binary64} {X near : List (ℕ × ℕ)}
    {exact : List (ℕ × ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : E10CPKerOK K X near exact hard) (hax : Mathri.TMD.Exp10fCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) ≤ F32.val x)
    (hhi : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32))
    (hn : 1 / 2 ^ 27 ≤ |F32.val x|) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x)
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (K m x))) := by
  have hB0 := exp10_pos (F32.val x)
  have hlo1 := e10_lo' hlo
  have hhi1 := e10_hi hx hhi
  have hlo2 : -150 * Real.log 2 < F32.val x * Real.log 10 := by
    by_contra hc
    push Not at hc
    have := mul_log10_le_iff.1 hc
    linarith
  have hhi2 : F32.val x * Real.log 10 < 128 * Real.log 2 :=
    mul_log10_lt_iff.2 (by linarith)
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (K m x))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hex : Mathri.TMD.exp10fExact.contains (ExecFloat.Binary.toNatBits x) = false := by
      by_contra hc
      rw [Bool.not_eq_false] at hc
      have := List.all_eq_true.1 h.exactCover _ (List.elem_iff.1 hc)
      obtain ⟨b, hb⟩ : ∃ b, (ExecFloat.Binary.toNatBits x, b) ∈ X := by simpa using this
      exact hnone _ hb rfl
    obtain ⟨hyf, hyX⟩ := h.ker m x hx hlo1 (by linarith only [hhi1])
    set y := K m x
    have hmax : val y ≤ F32.maxR := by
      have h45 : |val y - (2 : ℝ) ^ (F32.val x * (Real.log 10 / Real.log 2))| ≤
          1 / 2 ^ 45 * (2 : ℝ) ^ (F32.val x * (Real.log 10 / Real.log 2)) := by
        rw [← exp10_eq_two_rpow]
        exact hyX.trans (mul_le_mul_of_nonneg_right (by norm_num) hB0.le)
      exact (le_abs_self _).trans (e10_range45 hhi1 h45)
    have hc := hax x hx hlo2 hhi2 hn hex
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none =>
      -- far from the grid: the axiom's cell holds `10^x ± 2^-49·10^x`, and with it `y`
      rw [hl] at hc
      obtain ⟨n, h1, h2⟩ := hc
      unfold Mathri.TMD.exp10fCellB at h1 h2
      have hb : 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x < 1 / 2 ^ 49 * (10 : ℝ) ^ F32.val x :=
        mul_lt_mul_of_pos_right (by norm_num) hB0
      have hb0 : 0 < 1 / 2 ^ 49 * (10 : ℝ) ^ F32.val x := by positivity
      have hy := abs_le.1 hyX
      exact isRound_of_cell m hyf hmax (n := n) (by linarith only [h1, hy.1, hb])
        (by linarith only [h2, hy.2, hb]) (by linarith only [h1, hb0])
        (by linarith only [h2, hb0])
    | some n =>
      rw [hl] at hc
      obtain ⟨hv1, hv2⟩ := hc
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
      · obtain ⟨-, apos, ha, -⟩ := efCPAt_spec' hc
        refine rndM_isRound m hyf apos hmax hB0 ?_
        rw [ha, hB, ← hB]
        exact Model.roundAt_of_genericFormat F32.fmt
          (Model.genericFormat_roundAt F32.fmt ((10 : ℝ) ^ F32.val x) m) m
  · -- an exception: its binary64 lies in the cell of `10^x`, or is `10^x` itself
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none =>
      rw [hl] at hpc
      obtain ⟨t, ht, hte⟩ := List.any_eq_true.1 hpc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hte
      obtain ⟨h1, h2⟩ := hte
      rw [← h2]
      exact exact_isRound m h.exactOK ht h1.symm
    | some n =>
      rw [hl] at hpc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpc
      obtain ⟨hex, hpc⟩ := hpc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      have hc := hax x hx hlo2 hhi2 hn hex
      rw [hl] at hc
      obtain ⟨hv1, hv2⟩ := hc
      exact isRound_of_cell m zf zmax z1 z2 hv1 hv2

/-- The checks of `E10CPOK` for its kernel `efKerM`. -/
theorem E10CPOK.kerOK {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near : List (ℕ × ℕ)} {exact : List (ℕ × ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : E10CPOK E c1 c2 c3 c4 c5 n0 il X near exact hard) :
    E10CPKerOK (fun m => efKerM m E) X near exact hard where
  ker m _ hx hlo hhi := e10CPKer_exp m h.inst h.red h.poly hx hlo hhi
  cover := h.cover
  excOK := h.excOK
  exactOK := h.exactOK
  exactCover := h.exactCover
  hardOK := h.hardOK
  hardEval := h.hardEval

/-- **The kernel path** of `mathri_exp10f_cr`. -/
theorem e10CP_main {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ} {X near : List (ℕ × ℕ)}
    {exact : List (ℕ × ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : E10CPOK E c1 c2 c3 c4 c5 n0 il X near exact hard) (hax : Mathri.TMD.Exp10fCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) ≤ F32.val x)
    (hhi : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32))
    (hn : 1 / 2 ^ 27 ≤ |F32.val x|) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x)
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (efKerM m E x))) :=
  e10K_main h.kerOK hax m hx hlo hhi hn

/-! ## The shell -/

/-- **Every finite input**: the program's result in the mode `m` is the rounding of `10^x` in
`m`. -/
theorem e10CPF_isRound {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near : List (ℕ × ℕ)} {exact : List (ℕ × ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : E10CPOK E c1 c2 c3 c4 c5 n0 il X near exact hard) (hax : Mathri.TMD.Exp10fCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x) (e10CPF m E X x) := by
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x32000000) (by norm_num)
  have hcv : F32.wordAbs32 0x32000000 = 1 / 2 ^ 27 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hnear : (BitVec.ofNat 32 wCPNear10).toNat = 0x32000000 := rfl
  have hfin := e2_finlt hx
  rw [F32.word_abs_toNat _ hw] at hfin
  obtain ⟨hHf, -⟩ := wHiT_spec
  obtain ⟨hLf, -⟩ := wLoT_spec
  unfold e10CPF
  dsimp only
  rw [F32.word_abs_toNat _ hw, hnear]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32000000
  · rw [ite_eq_left hs]; exact e10CP_tiny m hx (hc.1 hs)
  · rw [ite_eq_right hs, ite_eq_left hfin]
    have hn : 1 / 2 ^ 27 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x32000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    by_cases h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32)
    · rw [ite_eq_left ((F32.lt_iff hx hHf).2 h1)]
      by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32)
      · rw [ite_eq_left ((F32.lt_iff hx hLf).2 h2)]
        refine e2CP_under m (exp10_pos _) ?_
        rw [exp10_eq_two_rpow, ← Mathri.Real.two_rpow_int]
        exact Mathri.Real.two_rpow_lt (by push_cast; exact e10_lo hx h2)
      · rw [ite_eq_right (fun h' => h2 ((F32.lt_iff hx hLf).1 h'))]
        exact e10CP_main h hax m hx (not_lt.1 h2) h1 hn
    · rw [ite_eq_right (fun h' => h1 ((F32.lt_iff hx hHf).1 h'))]
      refine e2CP_big m ?_
      have e : (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) := by
        rw [Mathri.Real.two_rpow_int]; norm_num
      rw [e, exp10_eq_two_rpow]
      refine Mathri.Real.two_rpow_le ?_
      push_cast
      exact e10_hi_ge (not_lt.1 h1)

/-- The non-finite inputs: NaN to NaN, `+∞` to `+∞`, `-∞` to `+0`. -/
theorem e10CPF_special (m : Mode) (E : EfWords) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (e10CPF m E X x) = true) ∧
    e10CPF m E X inf32 = inf32 ∧ e10CPF m E X ninf32 = zero32 := by
  have hnear : (BitVec.ofNat 32 wCPNear10).toNat = 0x32000000 := rfl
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
    unfold e10CPF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hnear, hinf]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold e10CPF inf32; simp +decide only [ite_true, ite_false]
  · unfold e10CPF ninf32 zero32; simp +decide only [ite_true, ite_false]

/-- **`mathri_exp10f_cr` in every mode**, from the checks and the axiom's statement. -/
theorem e10CPFn_spec {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ}
    {X near : List (ℕ × ℕ)} {exact : List (ℕ × ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : E10CPOK E c1 c2 c3 c4 c5 n0 il X near exact hard) (hax : Mathri.TMD.Exp10fCell near)
    {H : ExHash} (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    Exp10Spec32RM m ((e10CPFn E X H name).runM m) := by
  rw [show (e10CPFn E X H name).runM m = e10CPF m E X from funext (e10CPFn_runM m E hH name)]
  exact ⟨fun x hx => e10CPF_isRound h hax m hx, e10CPF_special m E X⟩

end Mathri.Exp10
