/-
`mathri_exp10f_cr` with a fast path (`Mathri.Exp10.e10FastF`, `Mathri.Exp10.F32.CR.FastFn`) is
correctly rounded in every rounding mode, for any kernel `K` that keeps the checks of
`Mathri.Exp10.E10CPKerOK`: the fast path's inputs run the kernel path `Mathri.Exp10.e10K_main`, every
other input `mathri_exp10f_cr`'s program (`Mathri.Exp10.e10CPF_isRound`).

The kernel of FMA `Mathri.Exp.efKerCPFmaM` is within `6·2^-52·10^x` of `10^x` (`e10CPKerFma_exp`),
by the core of FMA `Mathri.Exp2.e2CoreCPFma_spec`, as `efKerM` is (`Mathri.Exp10.e10CPKer_exp`).
-/
module

public import Mathri.Exp10.F32.CR.FastFn
public import Mathri.Exp10.F32.CR.Spec
public import Mathri.Exp.F32.CR.FastFn
import Mathri.Exp.F32.CR.FastSpec
import Mathri.Exp.F32.CR.Poly
import Mathri.Exp2.F32.CR.CoreFma
import Mathri.Exp2.F32.AnyMode.Red
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.CellPoly FloatLib.Floats
open Mathri.IR (Mode ExHash Exp)

/-- **The kernel of FMA** is within `6·2^-52·10^x` of `10^x`, and finite. -/
theorem e10CPKerFma_exp (m : Mode) {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : CPInst E.W c1 c2 c3 c4 c5) (hR : E10RedInst E n il) (hP : EfPolyOK c1 c2 c3 c4 c5)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x * (Real.log 10 / Real.log 2))
    (hhi : F32.val x * (Real.log 10 / Real.log 2) < 129) :
    Fin64 (efKerCPFmaM m E x) ∧
      |val (efKerCPFmaM m E x) - (10 : ℝ) ^ F32.val x| ≤ 6 / 2 ^ 52 * (10 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := e10RedM m hR hx hlo hhi
  obtain ⟨hf, hy, -⟩ :=
    e2CoreCPFma_spec m hI (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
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
  exact ef_err_total hB0 hQ hAB' hy

/-- Whether a word lies in the fast path: `2^-27 ≤ |x| < 0x1.344136p5`. -/
def e10FastW (w : ℕ) : Bool :=
  decide (e10FastLoW ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x421a209b)

theorem e10FastT_iff {w : ℕ} (hw : w < 2 ^ 32) :
    e10FastT (BitVec.ofNat 32 w) ↔ e10FastW w = true := by
  unfold e10FastT e10FastW e10FastLoW e10FastSpanW
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
  simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The fast path's inputs: `2^-27 ≤ |x|` and between the thresholds. -/
theorem e10Fast_range {x : Binary32} (hx : F32.Fin32 x)
    (hf : e10FastW (ExecFloat.Binary.toNatBits x) = true) :
    1 / 2 ^ 27 ≤ |F32.val x| ∧
      F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) ≤ F32.val x ∧
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) := by
  unfold e10FastW e10FastLoW at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h1, h2⟩ := hf
  have hc1 := F32.word_cmp32 hx (c := 0x32000000) (by norm_num)
  have hc2 := F32.word_cmp32 hx (c := 0x421a209b) (by norm_num)
  have hv1 : F32.wordAbs32 0x32000000 = 1 / 2 ^ 27 := by unfold F32.wordAbs32; norm_num
  have hv2 : F32.wordAbs32 0x421a209b = 10100891 / 2 ^ 18 := by unfold F32.wordAbs32; norm_num
  rw [hv1] at hc1
  rw [hv2] at hc2
  have hlo : 1 / 2 ^ 27 ≤ |F32.val x| := by
    rcases Nat.lt_or_ge 0x32000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc1.2.2 h').le
    · exact (hc1.2.1 (by omega)).ge
  have hhi := hc2.1 h2
  rw [wLoT_spec.2, wHiT_spec.2]
  obtain ⟨a1, a2⟩ := abs_lt.1 hhi
  exact ⟨hlo, by linarith, a2⟩

/-- **`mathri_exp10f_cr` with a fast path in every mode**, from the checks of the kernel `K`, those
of `mathri_exp10f_cr`, and the axiom's statement. -/
theorem e10FastFn_spec {ker : Exp [.u32, .f32] .f64} {K : Mode → Binary32 → Binary64}
    (hK : ∀ m ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K m x)
    {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n0 : ℕ} {il : ℚ} {X near : List (ℕ × ℕ)}
    {exact : List (ℕ × ℕ × ℕ)} {hard hardK : List (ℕ × List ℕ)}
    (h : E10CPOK E c1 c2 c3 c4 c5 n0 il X near exact hard)
    (hF : E10CPKerOK K X near exact hardK) (hax : Mathri.TMD.Exp10fCell near) {H : ExHash}
    (hH : cpHashOK H X = true) (name : String) (m : Mode) :
    Exp10Spec32RM m ((e10FastFn ker E X H name).runM m) := by
  rw [show (e10FastFn ker E X H name).runM m = e10FastF m (K m) E X from
    funext (e10FastFn_runM m (hK m) E hH name)]
  obtain ⟨h2, h3, h4⟩ := e10CPF_special m E X
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold e10FastF
    dsimp only
    by_cases hf : e10FastT (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    · rw [ite_eq_left hf]
      obtain ⟨hn, hlo, hhi⟩ := e10Fast_range hx ((e10FastT_iff (hw x)).1 hf)
      exact e10K_main hF hax m hx hlo hhi hn
    · rw [ite_eq_right hf]; exact e10CPF_isRound h hax m hx
  · -- NaN: its word is outside the fast path
    unfold e10FastF
    dsimp only
    have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [ite_eq_right (fun hf => by
      have := (e10FastT_iff (hw x)).1 hf
      unfold e10FastW e10FastLoW at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega)]
    exact h2 x hx
  · unfold e10FastF; dsimp only; rw [ite_eq_right (by decide)]; exact h3
  · unfold e10FastF; dsimp only; rw [ite_eq_right (by decide)]; exact h4

end Mathri.Exp10
