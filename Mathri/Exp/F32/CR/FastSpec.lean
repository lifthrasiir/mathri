/-
`mathri_expf_cr` with a fast path (`Mathri.Exp.efFastF`, `Mathri.Exp.F32.CR.FastFn`) is correctly
rounded in every rounding mode, for any kernel `K` that is within `6·2^-52·e^x` of `e^x` and whose
results at the inputs the axiom lists in the fast path round like their cells in each mode
(`EfFastOK`): the kernel path of `Mathri.Exp.efCP_main` without its exceptions, which lie outside
the fast path. Every other input runs `mathri_expf_cr`'s program (`Mathri.Exp.efCPF_isRound`).

The kernel of FMA `efKerCPFmaM` is within that bound (`efCPKerFma_exp`), by the core of FMA
`Mathri.Exp2.e2CoreCPFma_spec`, as `efKerM` is (`Mathri.Exp.efCPKer_exp`).
-/
module

public import Mathri.Exp.F32.CR.FastFn
public import Mathri.Exp.F32.CR.Spec
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.Cell
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash Exp)
open Mathri.F32 (inf32 ninf32 zero32)

/-! ## The kernel of FMA -/

/-- **The kernel of FMA in any mode**, against the real value of its polynomial. -/
theorem efCPKerFma_spec (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : CPInst E.W c1 c2 c3 c4 c5) (hR : EfRedInst E n il) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    ∃ k : ℤ, ∃ r : ℝ, |r| ≤ 1 / 63 ∧ |r - (F32.val x / Real.log 2 - k / 64)| ≤ 1 / 2 ^ 56 ∧
      Fin64 (efKerCPFmaM m E x) ∧
      |val (efKerCPFmaM m E x) - e2CPQ E.W c1 c2 c3 c4 c5 k r| ≤
        1 / 2 ^ 51 * e2CPQ E.W c1 c2 c3 c4 c5 k r := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := efRedM m hR hx hlo hhi
  obtain ⟨hf, he, -⟩ := e2CoreCPFma_spec m hI (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  exact ⟨k, _, hra, hrd, hf, he⟩

/-- The kernel's error against `B`, from its error against `Q`, that of `Q` against `A`, and `A`'s against `B`. -/
theorem ef_err_total {Q y A B : ℝ} (hB : 0 < B) (hQA : |Q - A| ≤ 15 / 2 ^ 54 * A)
    (hAB : |A - B| ≤ 14 / 10 / 2 ^ 56 * B) (hy : |y - Q| ≤ 1 / 2 ^ 51 * Q) :
    |y - B| ≤ 6 / 2 ^ 52 * B := by
  have hA := (abs_le.1 hAB).2
  have hQ := (abs_le.1 hQA).2
  have e : |y - B| ≤ |y - Q| + |Q - A| + |A - B| := by
    rw [show y - B = (y - Q) + (Q - A) + (A - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _ |>.trans (le_of_eq (by ring)))
  linarith only [e, hy, hQA, hAB, hA, hQ, hB]

/-- The kernel of FMA is within `6·2^-52·e^x` of `e^x`, and finite. -/
theorem efCPKerFma_exp (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : CPInst E.W c1 c2 c3 c4 c5) (hR : EfRedInst E n il) (hP : EfPolyOK c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    Fin64 (efKerCPFmaM m E x) ∧
      |val (efKerCPFmaM m E x) - Real.exp (F32.val x)| ≤ 6 / 2 ^ 52 * Real.exp (F32.val x) := by
  obtain ⟨k, r, hra, hrd, hf, hy⟩ := efCPKerFma_spec m hI hR hx hlo hhi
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
  exact ef_err_total hB0 hQ hAB' hy

/-! ## The fast path -/

/-- Whether a word lies in the fast path: `2^-17 ≤ |x| < 0x1.62e43p6`. -/
def efFastW (w : ℕ) : Bool := decide (efFastLoW ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x42b17218)

theorem efFastT_iff {w : ℕ} (hw : w < 2 ^ 32) :
    efFastT (BitVec.ofNat 32 w) ↔ efFastW w = true := by
  unfold efFastT efFastW efFastLoW efFastSpanW
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
  simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Every input listed by the axiom in the fast path is a hard input. -/
def efFastCover (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  near.all fun p => !efFastW p.1 || (hard.map Prod.fst).contains p.1

/-- At every hard input `(w, ys)` the kernel `K`'s result is the word of `ys` at `modeIx m`. -/
def efHardEvalK (K : Binary32 → Binary64) (m : Mode) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (K (ExecFloat.Binary.ofNatBits p.1) = f64w (p.2.getD (modeIx m) 0))

/-- What the fast path needs of a kernel `K`, beside the axiom. -/
structure EfFastOK (K : Mode → Binary32 → Binary64) (near : List (ℕ × ℕ))
    (hard : List (ℕ × List ℕ)) : Prop where
  ker : ∀ (m : Mode) (x : Binary32), F32.Fin32 x → -150 < F32.val x / Real.log 2 →
    F32.val x / Real.log 2 < 129 →
    Fin64 (K m x) ∧ |val (K m x) - Real.exp (F32.val x)| ≤ 6 / 2 ^ 52 * Real.exp (F32.val x)
  cover : efFastCover near hard = true
  hardOK : efCPHardOK near hard = true
  hardEval : ∀ m : Mode, efHardEvalK (K m) m hard = true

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

/-- The fast path's inputs: `2^-17 ≤ |x|` and between the thresholds. -/
theorem efFast_range {x : Binary32} (hx : F32.Fin32 x)
    (hf : efFastW (ExecFloat.Binary.toNatBits x) = true) :
    1 / 2 ^ 26 ≤ |F32.val x| ∧
      F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) ≤ F32.val x ∧
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) := by
  unfold efFastW efFastLoW at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h1, h2⟩ := hf
  have hc1 := F32.word_cmp32 hx (c := 0x37000000) (by norm_num)
  have hc2 := F32.word_cmp32 hx (c := 0x42b17218) (by norm_num)
  have hv1 : F32.wordAbs32 0x37000000 = 1 / 2 ^ 17 := by unfold F32.wordAbs32; norm_num
  have hv2 : F32.wordAbs32 0x42b17218 = 11629080 / 2 ^ 17 := by unfold F32.wordAbs32; norm_num
  rw [hv1] at hc1
  rw [hv2] at hc2
  have hlo : 1 / 2 ^ 17 ≤ |F32.val x| := by
    rcases Nat.lt_or_ge 0x37000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc1.2.2 h').le
    · exact (hc1.2.1 (by omega)).ge
  have hhi := hc2.1 h2
  rw [wLoE_spec.2, wHiE_spec.2]
  obtain ⟨a1, a2⟩ := abs_lt.1 hhi
  refine ⟨le_trans (by norm_num) hlo, by linarith, a2⟩

/-- **The fast path**: the kernel `K` rounded in the mode `m` gives the rounding of `e^x` in `m`. -/
theorem efFast_main {K : Mode → Binary32 → Binary64} {near : List (ℕ × ℕ)}
    {hard : List (ℕ × List ℕ)} (h : EfFastOK K near hard) (hax : Mathri.TMD.ExpfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hfw : efFastW (ExecFloat.Binary.toNatBits x) = true) :
    F32.IsRound m (Real.exp (F32.val x)) (rndM m (K m x)) := by
  obtain ⟨hn, hlo, hhi⟩ := efFast_range hx hfw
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
  obtain ⟨hyf, hyX⟩ := h.ker m x hx hlo1 (by linarith only [hhi1])
  set y := K m x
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
    have hv := hax x hx hlo2 hhi2 hn
    rw [hl] at hv
    obtain ⟨hv1, hv2⟩ := hv
    -- a listed input in the fast path: a hard input, evaluated in each mode
    have hcov := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
    have hh : (hard.map Prod.fst).contains (ExecFloat.Binary.toNatBits x) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcov
      exact hcov.resolve_left (by simp [hfw])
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
      obtain ⟨-, apos, ha, -⟩ := efCPAt_spec' hc
      refine rndM_isRound m hyf apos hmax hB0 ?_
      rw [ha, hB, ← hB]
      exact Model.roundAt_of_genericFormat F32.fmt
        (Model.genericFormat_roundAt F32.fmt (Real.exp (F32.val x)) m) m

/-- **`mathri_expf_cr` with a fast path in every mode**, from the checks of the kernel `K`, those of
`mathri_expf_cr`, and the axiom's statement. -/
theorem efFastFn_spec {ker : Exp [.u32, .f32] .f64} {K : Mode → Binary32 → Binary64}
    (hK : ∀ m ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K m x)
    {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ} {X near : List (ℕ × ℕ)}
    {hard hardK : List (ℕ × List ℕ)} (h : EfCPOK E c1 c2 c3 c4 c5 n0 il X near hard)
    (hF : EfFastOK K near hardK) (hax : Mathri.TMD.ExpfCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    ExpSpec32RM m ((efFastFn ker E X H name).runM m) := by
  rw [show (efFastFn ker E X H name).runM m = efFastF m (K m) (efCPF m E X) from
    funext (efFastFn_runM m (hK m) E hH name)]
  have hslow := efCPFn_spec h hax hH name m
  rw [show (efCPFn E X H name).runM m = efCPF m E X from funext (efCPFn_runM m E hH name)] at hslow
  obtain ⟨h1, h2, h3, h4⟩ := hslow
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold efFastF
    by_cases hf : efFastT (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    · rw [ite_eq_left hf]; exact efFast_main hF hax m hx ((efFastT_iff (hw x)).1 hf)
    · rw [ite_eq_right hf]; exact h1 x hx
  · -- NaN: its word is outside the fast path
    unfold efFastF
    have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [ite_eq_right (fun hf => by
      have := (efFastT_iff (hw x)).1 hf
      unfold efFastW efFastLoW at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega)]
    exact h2 x hx
  · unfold efFastF; rw [ite_eq_right (by decide)]; exact h3
  · unfold efFastF; rw [ite_eq_right (by decide)]; exact h4

end Mathri.Exp
