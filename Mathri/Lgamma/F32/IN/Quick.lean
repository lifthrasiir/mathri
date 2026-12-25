/-
`mathri_lgammaf_in` by the 44 cells of `mathri_lgammaf_cr` and the neighbour test, to nearest
(`Mathri.Tgamma.poleInFn`, `lgQuickIn_spec`). The kernel's error is absolute near the zeros `1` and
`2` of `log |Γ|`, so only `|y| > 2^-13` takes the test. The old program of every mode takes the
rest, called cold.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Fn
public import Mathri.Lgamma.F32.CR.Estrin.Spec
public import Mathri.Tgamma.F32.IN.Quick
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F32 Mathri.Erf Mathri.Tgamma FloatLib.Floats
open Mathri.F64 (rndF extF f64w)

/-- `24·2^52 + 2^44`: the half unit less `2^-9` of it. -/
def wNbrLg : BitVec 64 := 0x0180100000000000#64

/-- The kernel, on `t`, `i`, `s`, `x`. -/
def lgKerIR (M S : ℕ) (T U : List (BitVec 64)) (Q : List ℕ) : Exp PoleCtx .f64 :=
  .note (.rem "v = |t| next to a pole (t = x - n), else 1: its log is subtracted below.") <|
  .let_ "w" (.bits (.ite (.lt (v# 2) (.f32 S)) (.abs (v# 0)) (.ofBits (.word 0x3f800000#32)))) <|
  -- [w, t, i, s, x]
  .note (.rem "h = x - (s - M) is the offset in the cell.") <|
  .let_ "L" (.let_ "i" (v# 2) (.let_ "h" (.ext (.sub (v# 5) (.sub (v# 4) (.f32 M)))) (est12IR T))) <|
  lgOutIR 0x40ce0000#32 0x3f320000#32 0x4330000000000000#64 0x4330000000000100 U Q

theorem lgKerIR_eval (T U : List (BitVec 64)) (Q : List ℕ) (x : Binary32) :
    (lgKerIR (magW 3) (magW 3 + 5) T U Q).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (poleT x) (.cons (magI 3 19 x) (.cons (magS 3 x) (.cons x .nil)))) =
      lgEstKer T U Q x := by
  simp only [lgKerIR, Exp.evalP, Env.get, est12IR_evalP, lgOutIR_evalP, decide_eq_true_eq]
  rfl

/-- `2^-13 < |y|`. -/
def lgTstIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .expect (.lt64 (.f64 0x3f20000000000000)
    (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))) true

def lgTst (y : Binary64) : Bool :=
  decide ((f64w 0x3f20000000000000) < ExecFloat.Binary.abs y)

theorem lgTstIR_eval {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    (lgTstIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y ρ) = lgTst y := by
  simp only [lgTstIR, lgTst, Exp.evalP, Env.get]
  rw [F64.word64_abs_toNat, ← F64.abs_eq_word]

/-- `mathri_lgammaf_in` by the cells. -/
def lgQuickInFn (T U : List (BitVec 64)) (Q : List ℕ) (cold : String) (g : Fn1I) (name : String) :
    Fn1I :=
  poleInFn wNbrLg (lgKerIR (magW 3) (magW 3 + 5) T U Q) lgTstIR cold g name

/-- **The enclosure in every mode**, from the checks of the cells and the program `g` of every
mode. -/
theorem lgQuickIn_spec {T U : List (BitVec 64)} {Q : List ℕ} {W : Mathri.Real.TMod}
    {X : List (ℕ × ℕ)} {near : List (ℕ × ℕ × Bool)} (h : LgEstOK T U Q W X near) {g : Fn1I}
    (hg : ∀ m, LgammaSpec32In (g.runM m)) (cold name : String) (m : IR.Mode) :
    LgammaSpec32In ((lgQuickInFn T U Q cold g name).runM m) := by
  unfold lgQuickInFn
  rw [poleInFn_runM]
  split_ifs with hm
  swap
  · exact hg m
  have hgn := hg .nearest
  rw [show g.runM .nearest = g.run from g.runM_nearest] at hgn
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hgn
  have hrun := poleInRn_run (K := wNbrLg) (fun y ρ => lgTstIR_eval y ρ) (lgKerIR_eval T U Q)
    cold g name
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ ∀ n : ℤ, F32.val x ≠ n) →
      (poleInRn wNbrLg (lgKerIR (magW 3) (magW 3 + 5) T U Q) lgTstIR cold g name).run x =
        g.run x := fun x hx => by
    rw [hrun, ite_eq_right]
    exact fun hi => hx ⟨(poleIn_dom hi.1).1, (poleIn_dom hi.1).2.2.2.2⟩
  have z0 : F32.val F32.zero32 = ((0 : ℤ) : ℝ) :=
    (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2.trans (by norm_num)
  have z1 : F32.val nzero32 = ((0 : ℤ) : ℝ) :=
    (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2.trans (by norm_num)
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g1 x hx hreg
    obtain ⟨hi, ht0⟩ := hi
    refine nbrSel32_enclX (fun ht => ?_) (g1 x hx hreg)
    obtain ⟨yf, y20, ye⟩ := lgEstKer_spec h hi
    set l := lgam (F32.val x)
    set y := F64.val (lgEstKer T U Q x) with hy
    have hlo : 1 / 2 ^ 13 < |y| := by
      obtain ⟨cf, cv⟩ := F64.of_decodes (w := 0x3f20000000000000) (q := 1 / 2 ^ 13)
        (by decide +kernel)
      have := (F64.lt_iff cf (F64.abs_fin yf)).1 (of_decide_eq_true ht0)
      rw [F64.val_abs yf] at this
      rw [cv] at this
      push_cast at this
      exact this
    have hb := abs_sub_abs_le_abs_sub l y
    rw [abs_sub_comm l] at hb
    have hl : |l| ≤ 2 * |y| := by
      have e : (5 * |l| + 49) / 2 ^ 53 = 5 / 2 ^ 53 * |l| + 49 / 2 ^ 53 := by ring
      have c1 : (5 : ℝ) / 2 ^ 53 * |l| ≤ 1 / 4 * |l| :=
        mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      have c2 : (49 : ℝ) / 2 ^ 53 ≤ 1 / 4 * (1 / 2 ^ 13) := by norm_num
      linarith only [hb, ye, e, c1, c2, hlo]
    refine nbr_enclX32 (K := wNbrLg) (D := 2 ^ 44) (ε := 1 / 2 ^ 34 - 1 / 2 ^ 52) (by decide)
      (by norm_num) (by norm_num) yf ?_ ?_ ?_ (by norm_num) ht
    · have : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 13 := by
        rw [zpow_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by norm_num)
      exact this.trans hlo.le
    · exact y20.trans (by
        calc (2 : ℝ) ^ 20 ≤ 2 ^ (126 : ℤ) := by norm_num
          _ ≤ 3 * 2 ^ (126 : ℤ) := by linarith only [show (0 : ℝ) < 2 ^ (126 : ℤ) by positivity])
    · refine ye.trans ?_
      have e : (5 * |l| + 49) / 2 ^ 53 = 5 / 2 ^ 53 * |l| + 49 * 2 ^ 13 / 2 ^ 53 * (1 / 2 ^ 13) := by
        ring
      have c1 := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 5 / 2 ^ 53 by positivity)
      have c2 := mul_le_mul_of_nonneg_left hlo.le (show (0 : ℝ) ≤ 49 * 2 ^ 13 / 2 ^ 53 by positivity)
      have c3 : (5 / 2 ^ 53 * 2 + 49 * 2 ^ 13 / 2 ^ 53 : ℝ) * |y| ≤
          (1 / 2 ^ 34 - 1 / 2 ^ 52) * |y| :=
        mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      linarith only [e, c1, c2, c3]
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g2 x hx
  · rw [off _ fun h => h.2 0 z0]; exact g3
  · rw [off _ fun h => h.2 0 z1]; exact g4
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g5
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g6
  · rw [off x fun h => h.2 (-(n : ℤ)) (by rw [hv]; push_cast; ring)]; exact g7 x hx n hn hv

end Mathri.Lgamma
