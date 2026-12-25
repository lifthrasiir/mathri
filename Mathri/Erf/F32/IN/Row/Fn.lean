/-
The binary32 `erff_in` and `erfcf_in` with FMA with a fast path (docs/erff.md, docs/erfcf.md): the
cells of `mathri_erff_cr` and `mathri_erfcf_cr` (`Mathri.Erf.estKer`) and the neighbour test
(`Mathri.F32.nbrF32`), in round-to-nearest.

    in a cell:  y = the kernel, within 2^-49 of the function, relative
                lo = (float)(y - w);  hi = (float)(y + w)     w a little less than half a unit of y
                [lo, hi] if they are adjacent in one binade, else slow(x)
    elsewhere, and in the other modes: slow(x)

`slow` is a whole interval version proved in every mode, a function of its own that the SPMD versions
run on all lanes. The fast path needs no axiom.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.F32.NbrIR
public import Mathri.F32.DualIn

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.F32 FloatLib.Floats

/-- `24·2^52 + δ·2^53` for `δ = 2^-22`. -/
def wNbrF : BitVec 64 := 0x0180000080000000#64

/-- The interval program `g` as a function `name`, not a cold one. -/
def dirCallI {Γ : List Ty} (g : Fn1I) (name : String) (x : Exp Γ .f32) :
    Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) (params := ["x"]) name .dontCare g.body (.tcons x .tnil)

/-- The model to nearest: `c` whether `x` is in a cell. -/
def estInF (W : EstW) (c : Binary32 → Prop) [DecidablePred c] (g : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if c x then nbrSel32 (nbrF32 wNbrF (estKer W x)) (g x) else g x

/-- The body to nearest, from the words `M` of the addend and `I` of the first cell; `c` is the test on
`[i, s, x]`. -/
def estInBody (f : Bool) (M I : ℕ) (T : List (BitVec 64)) (c : Exp [.u32, .f32, .f32] .bool) (g : Fn1I)
    (slow : String) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Round to nearest only. i = the cell whose center is nearest to x.") <|
  .let_ "s" (.add (v# 0) (.f32 M)) <|
  .let_ "i" (.isub (.bits (v# 0)) (.word (BitVec.ofNat 32 I))) <|
  .ite (.expect c true)
    (.let_ "h" (.ext (.sub (v# 2) (.sub (v# 1) (.f32 M)))) <|
     .let_ "y" (estIR f T) <|
     .note (.rem "\n[y - w, y + w] rounded: the ends if they are neighbours, else the whole program.") <|
     -- [y, h, i, s, x], then [hi, lo, w, y, h, i, s, x]
     nbrF32IR wNbrF .zero (dirCallI g slow (v# 7)))
    (dirCallI g slow (v# 2))

/-- The program: to nearest the cells, in the other modes `g`. -/
def estInFn (W : EstW) (c : Exp [.u32, .f32, .f32] .bool) (g : Fn1I) (slow name : String) : Fn1I :=
  dualInFn name ⟨name, estInBody W.f (magW W.k) (magW W.k - W.J) W.T c g slow⟩
    ⟨name, dirCallI g slow (v# 0)⟩

theorem estInBody_run (W : EstW) {ce : Exp [.u32, .f32, .f32] .bool} {c : Binary32 → Prop}
    [DecidablePred c] (g : Fn1I) (slow name : String) (x : Binary32)
    (hc : ce.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (Env.cons (t := .u32) (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x)
        (Env.cons (t := .f32) x .nil))) = decide (c x)) :
    Fn1I.run ⟨name, estInBody W.f (magW W.k) (magW W.k - W.J) W.T ce g slow⟩ x = estInF W c g.run x := by
  have hs : ∀ (Γ : List Ty) (v : Var Γ .f32) (ρ : Env Γ), ρ.get v = x →
      (dirCallI g slow (.var v)).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.run x).1, (g.run x).2, ()) := fun Γ v ρ h => by subst h; rfl
  have h1 := nbrF32IR_eval (Γ := [.f64, .f64, .u32, .f32, .f32]) wNbrF .zero
    (slow := dirCallI g slow (v# 7))
    (Env.cons (t := .f64) (estKer W x) (Env.cons (t := .f64) (extF (x - magT W.k x))
      (Env.cons (t := .u32) (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x)
        (Env.cons (t := .f32) x .nil))))) (z := g.run x) (fun a b d => hs _ _ _ rfl)
  have h2 := estIR_evalP W.f W.T (fun w => ExecFloat.Binary.ofNatBits w) (extF (x - magT W.k x))
    (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x) (Env.cons (t := .f32) x .nil))
  have key : (estInBody W.f (magW W.k) (magW W.k - W.J) W.T ce g slow).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (Env.cons (t := .f32) x .nil) =
      ((estInF W c g.run x).1, (estInF W c g.run x).2, ()) := by
    change (if ce.evalP _ (Env.cons (t := .u32) (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x)
        (Env.cons (t := .f32) x .nil))) = true then
      (nbrF32IR wNbrF .zero (dirCallI g slow (v# 7))).evalP _
        (Env.cons (t := .f64) ((estIR W.f W.T).evalP _ (Env.cons (t := .f64) (extF (x - magT W.k x))
          (Env.cons (t := .u32) (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x)
            (Env.cons (t := .f32) x .nil))))) (Env.cons (t := .f64) (extF (x - magT W.k x))
              (Env.cons (t := .u32) (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x)
                (Env.cons (t := .f32) x .nil))))) else _) = _
    rw [hc, h2]
    unfold estInF
    by_cases h : c x
    · rw [ite_eq_left (by simpa using h), ite_eq_left h]
      exact h1
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
      exact hs _ _ _ rfl
  exact congrArg (fun r : Ty.denoteL [.f32, .f32] => ((r.1, r.2.1) : Binary32 × Binary32)) key

theorem estInFn_runM (W : EstW) {ce : Exp [.u32, .f32, .f32] .bool} {c : Binary32 → Prop}
    [DecidablePred c] (g : Fn1I) (slow name : String) (m : IR.Mode)
    (hc : ∀ x : Binary32, ce.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (Env.cons (t := .u32) (magI W.k W.J x) (Env.cons (t := .f32) (magS W.k x)
        (Env.cons (t := .f32) x .nil))) = decide (c x)) :
    (estInFn W ce g slow name).runM m = if m = .nearest then estInF W c g.run else g.runM m := by
  unfold estInFn
  rw [dualInFn_runM, show Fn1I.run ⟨name, estInBody W.f (magW W.k) (magW W.k - W.J) W.T ce g slow⟩ =
    estInF W c g.run from funext fun x => estInBody_run W g slow name x (hc x)]
  rfl

/-- The ends of a kernel value: strict when they pass the test, for `y` within `2^-49` of `Y`,
relative. -/
theorem est_nbr {y : Binary64} {Y : ℝ} (fy : F64.Fin64 y) (h0 : (2 : ℝ) ^ (-124 : ℤ) ≤ |Y|)
    (h1 : |Y| ≤ 4) (h : |F64.val y - Y| ≤ 1 / 2 ^ 49 * |Y|)
    (hn : nbrOK32 (nbrF32 wNbrF y).1 (nbrF32 wNbrF y).2) :
    F32.EnclX (nbrF32 wNbrF y).1 (nbrF32 wNbrF y).2 Y := by
  have a1 := abs_sub_abs_le_abs_sub (F64.val y) Y
  have a2 := abs_sub_abs_le_abs_sub Y (F64.val y)
  rw [abs_sub_comm] at a2
  have hp : (0 : ℝ) < |Y| := (F64.two_zpow_pos _).trans_le h0
  have e1 : (2 : ℝ) ^ (-124 : ℤ) = 2 * 2 ^ (-125 : ℤ) := by norm_num
  have e2 : (8 : ℝ) ≤ 3 * 2 ^ (126 : ℤ) := by norm_num
  refine nbr_enclX32 (D := 2 ^ 31) (ε := 1 / 2 ^ 48) (by decide) (by norm_num) (by norm_num) fy ?_ ?_ ?_
    (by norm_num) hn
  · rw [e1] at h0; linarith only [a2, h, h0, hp]
  · linarith only [a1, h, h1, hp, e2]
  · linarith only [a2, h, hp]

/-- Ends that pass the test do not enclose a binary32. -/
theorem est_nbr_ne {p : Binary32 × Binary32} {z : Binary32} (hz : Fin32 z)
    (h : F32.EnclX p.1 p.2 (F32.val z)) : ¬ nbrOK32 p.1 p.2 := by
  intro hn
  refine h.2.1 (fun e => ?_) z hz rfl
  unfold nbrOK32 at hn
  rw [e, BitVec.sub_self] at hn
  have := (BitVec.or_eq_zero_iff.1 hn).1
  exact absurd this (by decide)

end Mathri.Erf
