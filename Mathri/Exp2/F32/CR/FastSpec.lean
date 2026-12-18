/-
`mathri_exp2f_cr` with a fast path (`Mathri.Exp2.e2FastF`, `Mathri.Exp2.F32.CR.FastFn`) is
correctly rounded in every rounding mode, for any kernel `K` that keeps the checks of
`Mathri.Exp2.E2CPKerOK` on the hard inputs of `mathri_exp2f_cr`: the fast path's inputs run the
kernel path `Mathri.Exp2.e2K_main`, every other input `mathri_exp2f_cr`'s program
(`Mathri.Exp2.e2CPF_isRound`). The kernel of FMA `e2KerCPFmaM` keeps the bound of the FMA-free one
(`Mathri.Exp2.e2CPKerFma_spec`).
-/
module

public import Mathri.Exp2.F32.CR.FastFn
public import Mathri.Exp2.F32.CR.Spec
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.IR (Mode ExHash Exp)

/-- At every hard input `(w, ys)` the kernel `K`'s result is the word of `ys` at `modeIx m`
(`E2CPKerOK.hardEval`). -/
def e2HardEvalK (K : Binary32 → Binary64) (m : Mode) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (K (ExecFloat.Binary.ofNatBits p.1) = f64w (p.2.getD (modeIx m) 0))

/-- Whether a word lies in the fast path: `2^-26 ≤ |x| < 128`. -/
def e2FastW (w : ℕ) : Bool :=
  decide (e2FastLoW ≤ w % 2 ^ 31) && decide (w % 2 ^ 31 < 0x43000000)

theorem e2FastT_iff {w : ℕ} (hw : w < 2 ^ 32) :
    e2FastT (BitVec.ofNat 32 w) ↔ e2FastW w = true := by
  unfold e2FastT e2FastW e2FastLoW e2FastSpanW
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
  simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- The fast path's inputs: `2^-26 ≤ |x| < 128`. -/
theorem e2Fast_range {x : Binary32} (hx : F32.Fin32 x)
    (hf : e2FastW (ExecFloat.Binary.toNatBits x) = true) :
    1 / 2 ^ 26 ≤ |F32.val x| ∧ -150 ≤ F32.val x ∧ F32.val x < 128 := by
  unfold e2FastW e2FastLoW at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h1, h2⟩ := hf
  have hc1 := F32.word_cmp32 hx (c := 0x32800000) (by norm_num)
  have hc2 := F32.word_cmp32 hx (c := 0x43000000) (by norm_num)
  have hv1 : F32.wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold F32.wordAbs32; norm_num
  have hv2 : F32.wordAbs32 0x43000000 = 128 := by unfold F32.wordAbs32; norm_num
  rw [hv1] at hc1
  rw [hv2] at hc2
  have hlo : 1 / 2 ^ 26 ≤ |F32.val x| := by
    rcases Nat.lt_or_ge 0x32800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (hc1.2.2 h').le
    · exact (hc1.2.1 (by omega)).ge
  obtain ⟨a1, a2⟩ := abs_lt.1 (hc2.1 h2)
  exact ⟨hlo, by linarith, a2⟩

/-- **`mathri_exp2f_cr` with a fast path in every mode**, from the checks of the kernel `K` (on the
hard inputs of `CPOK`), those of `mathri_exp2f_cr`, and the axiom's statement. -/
theorem e2FastFn_spec {ker : Exp [.u32, .f32] .f64} {K : Mode → Binary32 → Binary64}
    (hK : ∀ m ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K m x)
    {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} {E near : List (ℕ × ℕ)} {hard hardK : List (ℕ × List ℕ)}
    (h : CPOK W c1 c2 c3 c4 c5 E near hard) (hF : E2CPKerOK K W c1 c2 c3 c4 c5 near hardK)
    (hhard : hardK.map Prod.fst = hard.map Prod.fst) (hax : Mathri.TMD.Exp2fCell near)
    {H : ExHash} (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    Exp2Spec32RM m ((e2FastFn ker W E H name).runM m) := by
  rw [show (e2FastFn ker W E H name).runM m = e2FastF m (K m) W E from
    funext (e2FastFn_runM m (hK m) W hH name)]
  obtain ⟨h2, h3, h4⟩ := e2CPF_special m W E
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold e2FastF
    dsimp only
    by_cases hf : e2FastT (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    · rw [ite_eq_left hf]
      obtain ⟨hn, hlo, hhi⟩ := e2Fast_range hx ((e2FastT_iff (hw x)).1 hf)
      exact e2K_main h hF hhard hax m hx hlo hhi hn
    · rw [ite_eq_right hf]; exact e2CPF_isRound h hax m hx
  · -- NaN: its word is outside the fast path
    unfold e2FastF
    dsimp only
    have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [ite_eq_right (fun hf => by
      have := (e2FastT_iff (hw x)).1 hf
      unfold e2FastW e2FastLoW at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega)]
    exact h2 x hx
  · unfold e2FastF; dsimp only; rw [ite_eq_right (by decide)]; exact h3
  · unfold e2FastF; dsimp only; rw [ite_eq_right (by decide)]; exact h4

end Mathri.Exp2
