/-
The binary32 interval versions of `tgamma` and `lgamma` by the 44 cells of `_cr`
(`Mathri.Tgamma.F32.CR.Estrin.Red`) and the neighbour test (`Mathri.F32.Nbr`), to nearest:

    in a cell:  y = the binary64 kernel,  lo = (float)(y - w),  hi = (float)(y + w)
                w a little less than half a binary32 unit of y
                [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole interval program of every mode, called cold; it takes the other modes too
(`Mathri.F32.dualInFn`). `poleInFn` is the program around a kernel, `tgQuickInFn_spec` the promise of
`tgammaf`'s.
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Fn
public import Mathri.Tgamma.F32.CR.Estrin.Spec
public import Mathri.F32.NbrIR
public import Mathri.F32.DualIn
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F32 Mathri.Erf FloatLib.Floats
open Mathri.F64 (rndF extF f64w)

/-! ## The program around a kernel -/

/-- `slow` called on the variable `x`. -/
def coldIn {Γ : List Ty} (cold : String) (g : Exp [.f32] (.tup [.f32, .f32])) (x : Var Γ .f32) :
    Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (.var x) .tnil)

/-- The body to nearest: the ends of `ker` (on `t`, `i`, `s`, `x`) by the neighbour test with the
word `K`, where the kernel's value passes `tst`. -/
def poleInBody (M I C : ℕ) (K : BitVec 64) (ker : Exp PoleCtx .f64)
    (tst : Exp (.f64 :: PoleCtx) .bool) (cold : String)
    (g : Exp [.f32] (.tup [.f32, .f32])) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "s holds x rounded to 1/8, i is the cell (of 44).") <|
  .let_ "s" (.add (v# 0) (.f32 M)) <|
  .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 I))) <|
  .ite (.expect (.ult (v# 0) (.word (BitVec.ofNat 32 44))) true)
    (.note (.rem "t = x less the nearest integer; beside a pole the slow path") <|
      .let_ "t" (.sub (v# 2) (.sub (.add (v# 1) (.f32 wN1)) (.f32 wN2))) <|
      .ite (.expect (.lt (.f32 C) (.abs (v# 0))) true)
        (.let_ "y" ker <| .ite tst (nbrF32IR K .zero (coldIn cold g
            (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (coldIn cold g (.succ (.succ (.succ (.succ .zero))))))
        (coldIn cold g (.succ (.succ (.succ .zero)))))
    (coldIn cold g (.succ (.succ .zero)))

/-- The program to nearest. -/
def poleInRn (K : BitVec 64) (ker : Exp PoleCtx .f64) (tst : Exp (.f64 :: PoleCtx) .bool)
    (cold : String) (g : Fn1I) (name : String) : Fn1I :=
  ⟨name, poleInBody (magW 3) (magW 3 - 19) wTm K ker tst cold g.body⟩

private theorem coldIn_run {Γ : List Ty} (cold : String) (g : Fn1I) (v : Var Γ .f32) (ρ : Env Γ) :
    (coldIn cold g.body v).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.run (ρ.get v)).1, (g.run (ρ.get v)).2, ()) := by
  simp only [coldIn, Exp.evalP, Env.pushT, Fn1I.run, Exp.eval]
  rfl

/-- **The program to nearest**, from the value `v` of its kernel. -/
theorem poleInRn_run {K : BitVec 64} {ker : Exp PoleCtx .f64} {v : Binary32 → Binary64}
    {tst : Exp (.f64 :: PoleCtx) .bool} {p : Binary64 → Bool}
    (hp : ∀ y ρ, tst.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y ρ) = p y)
    (hv : ∀ x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (poleT x) (.cons (magI 3 19 x) (.cons (magS 3 x) (.cons x .nil)))) = v x)
    (cold : String) (g : Fn1I) (name : String) (x : Binary32) :
    (poleInRn K ker tst cold g name).run x =
      if poleIn x ∧ p (v x) = true then nbrSel32 (nbrF32 K (v x)) (g.run x) else g.run x := by
  set ρ : Env PoleCtx := .cons (poleT x) (.cons (magI 3 19 x) (.cons (magS 3 x) (.cons x .nil)))
    with hρ
  have hn := nbrF32IR_eval (z := g.run x) K (.zero : Var (.f64 :: PoleCtx) .f64)
    (slow := coldIn cold g.body (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.cons (ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ)
    (fun a b c => coldIn_run cold g _ _)
  have e : (poleInRn K ker tst cold g name).body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = if (magI 3 19 x).toNat < 44 then
        if (ExecFloat.Binary.ofNatBits wTm : Binary32) < ExecFloat.Binary.abs (poleT x) then
          if p (v x) = true then
            ((nbrSel32 (nbrF32 K (v x)) (g.run x)).1, (nbrSel32 (nbrF32 K (v x)) (g.run x)).2, ())
          else ((g.run x).1, (g.run x).2, ())
        else ((g.run x).1, (g.run x).2, ())
      else ((g.run x).1, (g.run x).2, ()) := by
    rw [← hv x, ← hρ, ← hp _ ρ]
    unfold poleInRn poleInBody
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    exact ite_congr rfl (fun _ => ite_congr rfl (fun _ => ite_congr rfl (fun _ => hn)
      (fun _ => coldIn_run cold g _ _)) (fun _ => coldIn_run cold g _ _))
      (fun _ => coldIn_run cold g _ _)
  have r : (poleInRn K ker tst cold g name).run x =
      (((poleInRn K ker tst cold g name).body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil)).1, ((poleInRn K ker tst cold g name).body.evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := rfl
  rw [r, e]
  unfold poleIn
  by_cases h1 : (magI 3 19 x).toNat < 44
  · by_cases h2 : (ExecFloat.Binary.ofNatBits wTm : Binary32) < ExecFloat.Binary.abs (poleT x)
    · by_cases h3 : p (v x) = true <;> simp only [h1, h2, h3, and_self, and_false,
        ite_true, ite_false, Bool.false_eq_true]
    · simp only [h1, h2, and_false, false_and, ite_true, ite_false]
  · simp only [h1, false_and, ite_false]

/-- The program: to nearest the cells, in the other modes `g`. -/
def poleInFn (K : BitVec 64) (ker : Exp PoleCtx .f64) (tst : Exp (.f64 :: PoleCtx) .bool)
    (cold : String) (g : Fn1I) (name : String) : Fn1I :=
  F32.dualInFn name (poleInRn K ker tst cold g name)
    ⟨name, coldIn cold g.body .zero⟩

theorem poleInFn_runM (K : BitVec 64) (ker : Exp PoleCtx .f64)
    (tst : Exp (.f64 :: PoleCtx) .bool) (cold : String) (g : Fn1I)
    (name : String) (m : IR.Mode) :
    (poleInFn K ker tst cold g name).runM m =
      if m = .nearest then (poleInRn K ker tst cold g name).run else g.runM m := by
  unfold poleInFn
  rw [F32.dualInFn_runM]
  rfl

/-! ## `tgammaf` -/

/-- `24·2^52 + 2^32`: the half unit less `2^-21` of it. -/
def wNbrTg : BitVec 64 := 0x0180000100000000#64

/-- The kernel, on `t`, `i`, `s`, `x`. -/
def tgKerIR (M S : ℕ) (T : List (BitVec 64)) : Exp PoleCtx .f64 :=
  .note (.rem "d = t next to a pole, else 1; h is the offset in the cell; the result is cell/d.") <|
  .let_ "d" (.ite (.lt (v# 2) (.f32 S)) (v# 0) (.ofBits (.word 0x3f800000#32))) <|
  .let_ "h" (.ext (.sub (v# 4) (.sub (v# 3) (.f32 M)))) <|
  -- [h, d, t, i, s, x]
  .mul64 (.let_ "i" (v# 3) (.let_ "h" (v# 1) (est14IR T)))
    (.div64 (.f64 0x3ff0000000000000) (.ext (v# 1)))

theorem tgKerIR_eval (T : List (BitVec 64)) (x : Binary32) :
    (tgKerIR (magW 3) (magW 3 + 5) T).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (poleT x) (.cons (magI 3 19 x) (.cons (magS 3 x) (.cons x .nil)))) = tgKer T x := by
  have h := tgFastG_evalP (magW 3) (magW 3 + 5) T (fun w => ExecFloat.Binary.ofNatBits w)
    (poleT x) (magS 3 x) x (magI 3 19 x)
  simp only [tgKerIR, Exp.evalP, Env.get, est14IR_evalP, decide_eq_true_eq]
  rfl

/-- `mathri_tgammaf_in` by the cells. -/
def tgQuickInFn (T : List (BitVec 64)) (cold : String) (g : Fn1I) (name : String) : Fn1I :=
  poleInFn wNbrTg (tgKerIR (magW 3) (magW 3 + 5) T) (.bconst true) cold g name

/-- **The enclosure in every mode**, from the checks of the cells and the program `g` of every
mode. -/
theorem tgQuickIn_spec {T : List (BitVec 64)} {G : Mathri.Real.TMod} {near : List (ℕ × ℕ)}
    {g' : Fn1} (h : TgEstOK T G near g') {g : Fn1I} (hg : ∀ m, TgammaSpec32In (g.runM m))
    (cold name : String) (m : IR.Mode) :
    TgammaSpec32In ((tgQuickInFn T cold g name).runM m) := by
  unfold tgQuickInFn
  rw [poleInFn_runM]
  split_ifs with hm
  swap
  · exact hg m
  have hgn := hg .nearest
  rw [show g.runM .nearest = g.run from g.runM_nearest] at hgn
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hgn
  have hrun := poleInRn_run (K := wNbrTg) (tst := .bconst true) (p := fun _ => true)
    (fun _ _ => by simp only [Exp.evalP]) (tgKerIR_eval T)
    cold g name
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ ∀ n : ℤ, F32.val x ≠ n) →
      (poleInRn wNbrTg (tgKerIR (magW 3) (magW 3 + 5) T) (.bconst true) cold g name).run x = g.run x :=
    fun x hx => by
      rw [hrun, ite_eq_right]
      exact fun hi => hx ⟨(poleIn_dom hi.1).1, (poleIn_dom hi.1).2.2.2.2⟩
  have z0 : F32.val F32.zero32 = ((0 : ℤ) : ℝ) :=
    (F32.of_decodes (w := 0) (q := 0) (by decide +kernel)).2.trans (by norm_num)
  have z1 : F32.val nzero32 = ((0 : ℤ) : ℝ) :=
    (F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)).2.trans (by norm_num)
  refine ⟨fun x hx hreg => ?_, ?_, ?_, ?_, fun x hx => ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g1 x hx hreg
    replace hi := hi.1
    refine nbrSel32_enclX (fun ht => ?_) (g1 x hx hreg)
    obtain ⟨yf, y41, ye, hlo⟩ := tgKer_spec h hi
    set F := Real.Gamma (F32.val x) with hF
    set y := F64.val (tgKer T x) with hy
    have hb := abs_sub_abs_le_abs_sub F y
    rw [abs_sub_comm F] at hb
    have c1 : (1 : ℝ) / 2 ^ 48 * |F| ≤ 1 / 2 ^ 40 * |F| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have hFy : |F| ≤ (1 + 1 / 2 ^ 38) * |y| := by
      have c2 : (1 : ℝ) - 1 / 2 ^ 40 ≤ 1 := by norm_num
      have c3 : (1 : ℝ) ≤ (1 - 1 / 2 ^ 40) * (1 + 1 / 2 ^ 38) := by norm_num
      have h1 : (1 - 1 / 2 ^ 40) * |F| ≤ |y| := by linarith only [hb, ye, c1]
      have h2 := mul_le_mul_of_nonneg_right c3 (abs_nonneg F)
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 38 by norm_num)
      linarith only [h2, h3]
    refine nbr_enclX32 (K := wNbrTg) (D := 2 ^ 32) (ε := 2 / 2 ^ 48) (by decide) (by norm_num)
      (by norm_num) yf ?_ ?_ ?_ (by norm_num) ht
    · have : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 11 := by
        rw [zpow_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by norm_num)
      refine this.trans ?_
      change 1 / 2 ^ 11 ≤ |y|
      linarith only [hlo, hb, ye, c1, show (1 : ℝ) / 2 ^ 11 ≤ 1 / 2 ^ 9 / 4 by norm_num,
        show (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 by norm_num, hFy]
    · exact y41.trans (by
        calc (2 : ℝ) ^ 41 ≤ 2 ^ (126 : ℤ) := by norm_num
          _ ≤ 3 * 2 ^ (126 : ℤ) := by linarith only [show (0 : ℝ) < 2 ^ (126 : ℤ) by positivity])
    · refine ye.trans ?_
      have := mul_le_mul_of_nonneg_left hFy (show (0 : ℝ) ≤ 1 / 2 ^ 48 by positivity)
      have c4 : (1 : ℝ) / 2 ^ 48 * ((1 + 1 / 2 ^ 38) * |y|) ≤ 2 / 2 ^ 48 * |y| := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      exact this.trans c4
  · rw [off _ fun h => h.2 0 z0]; exact g2
  · rw [off _ fun h => h.2 0 z1]; exact g3
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g4
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g5 x hx
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g6
  · rw [off x fun h => h.2 (-(n : ℤ)) (by rw [hv]; push_cast; ring)]; exact g7 x hx n hn hv

end Mathri.Tgamma
