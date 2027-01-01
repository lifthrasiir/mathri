/-
The binary32 `logf_in`, `log2f_in` and `log10f_in` with a fast path, in every rounding mode: the kernel
`LK` of the correctly rounded functions (`Mathri.Log.F32.CR.LK.Fn`) and the ends by its word
(`Mathri.F32.brkSel`).

    if 0 < x < ∞
      y = the kernel                          y ≤ log_b x ≤ y + 2^-38 (`lkKerM_spec`)
      the binary32 numbers around y, if y and y + 2^-38 agree above the 29 bits that binary32
      drops, else slow(x)
    else the special results

The test fails on few inputs but those near `1`, where a binary32 unit of `y` comes near `2^-38`. `slow`
is a whole interval version, for every rounding mode, called cold. The fast path needs no axiom; the exact
results (`1`, the powers of the base) fail the test.
-/
module

public import Mathri.Log.F32.CR.LK.Spec
public import Mathri.Log.F32.CR.LK.NoFma
public import Mathri.F32.Brk
public import Mathri.IR.ModeIn
public import Mathri.IR.Cold
import Mathri.F32.EFT
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.Log2.F32.Spec
import Mathri.Log2.F32.Red
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

section
variable (m : Mode)

/-- The kernel with FMA, or without (`nf`). -/
def lkKerB (W : Words) (nf : Bool) (v : Binary64) : Binary64 := if nf then lkKerNM m W v else lkKerM m W v

/-- The whole function around the slow `g`. -/
def lkInF (nf : Bool) (W : Words) (g : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  if lkPos x = true then
    F32.brkSel (lkKerB m W nf (extM m x)) (lkHiM m (lkKerB m W nf (extM m x))) (g x)
  else (lkEnd x, lkEnd x)

end

/-! ## The program -/

/-- The kernel at `v`, with FMA or without. -/
def lkKerBIR (nf : Bool) (W : Words) {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  if nf then lkKerNIR W v else lkKerIR W v

/-- The special results, on `[ux, x]`, in line and with no flag. -/
def lkInRestIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x = 0: -inf; x = +inf: +inf; x < 0 or NaN: NaN") <|
  .let_ "y" (.ofBits (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0x7f800000#32) (.word 0x7fc00000#32))))
    (.tcons (v# 0) (.tcons (v# 0) .tnil))

theorem lkInRestIR_evalM (m : Mode) (x : Binary32) :
    lkInRestIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
      (lkEnd x, lkEnd x, ()) := by
  simp only [lkInRestIR, lkEnd, Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

section
variable (m : Mode) {Γ : List Ty} (ρ : Env Γ)
private theorem evalM_let {s t : Ty} (n : String) (a : Exp Γ s) (b : Exp (s :: Γ) t) :
    (Exp.let_ n a b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      b.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ) := rfl
private theorem evalM_ite {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) :
    (Exp.ite c a b).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      if c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = true then
        a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ
      else b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := rfl
private theorem evalM_expect (c : Exp Γ .bool) (e : Bool) :
    (Exp.expect c e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      c.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := rfl
private theorem evalM_note {t : Ty} (r : Note) (a : Exp Γ t) :
    (Exp.note r a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ := rfl
end

/-- The program: the kernel, its ends, and `g` its slow path, printed as the cold
function `cold`. -/
def lkInFn (nf : Bool) (W : Words) (g : Fn1I) (cold name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0))
    (.ite (.expect lkPosIR true)
      (.let_ "y" (lkKerBIR nf W (.ext (v# 1)))
        -- h: [y, ux, x]
        (.note (.rem "y <= the result <= y + 2^-38") <|
         .let_ "h" (.add64 (v# 0) (.f64 wBr)) (F32.brkIR (g.cold cold (v# 4)))))
      lkInRestIR)⟩

private theorem cold_evalM (m : Mode) (g : Fn1I) (name : String) {Γ : List Ty} (x : Exp Γ .f32)
    (ρ : Env Γ) : (g.cold name x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((g.runM m (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (g.runM m (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := rfl

theorem lkInFn_runM (nf : Bool) (m : Mode) (W : Words) (g : Fn1I) (cold name : String) (x : Binary32) :
    (lkInFn nf W g cold name).runM m x = lkInF m nf W (g.runM m) x := by
  have hp : lkPosIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
      lkPos x := rfl
  have hk : (lkKerBIR nf W (.ext (v# 1)) : Exp [.u32, .f32] .f64).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) =
        lkKerB m W nf (extM m x) := by
    cases nf
    · exact lkKerIR_evalM m W _ _
    · exact lkKerNIR_evalM m W _ _
  have hb := F32.brkIR_evalM m (Γ := [.u32, .f32]) (slow := g.cold cold (v# 4)) (lkKerB m W nf (extM m x))
    (lkHiM m (lkKerB m W nf (extM m x))) (.cons (wordF x) (.cons x .nil) : Env [.u32, .f32]) (z := g.runM m x) (fun w => by
      rw [cold_evalM]; simp only [Exp.evalM, Env.get])
  have hh : (Exp.add64 (v# 0) (.f64 wBr) : Exp [.f64, .u32, .f32] .f64).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (lkKerB m W nf (extM m x)) (.cons (wordF x) (.cons x .nil))) =
        lkHiM m (lkKerB m W nf (extM m x)) := rfl
  have hw : (Exp.bits (v# 0) : Exp [.f32] .u32).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = wordF x := rfl
  have h0 : (lkInFn nf W g cold name).runM m x =
      (((lkInFn nf W g cold name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        ((lkInFn nf W g cold name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons x .nil)).2.1) := rfl
  rw [h0]
  unfold lkInFn lkInF
  simp only [evalM_let, evalM_ite, evalM_expect, evalM_note, hw, hp, hk, hh, hb]
  split_ifs
  · rfl
  · rw [lkInRestIR_evalM]

/-! ## The error -/

/-- **The kernel's bracket**, with FMA or without. -/
theorem lkKerB_spec (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64}
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (lkKerB m W nf v) ∧ |val (lkKerB m W nf v)| ≤ 180 ∧
      val (lkKerB m W nf v) + 1 / 2 ^ 43 ≤ lam * Real.log (val v) ∧
      lam * Real.log (val v) ≤ val (lkKerB m W nf v) + 1 / 2 ^ 38 - 1 / 2 ^ 43 := by
  cases nf
  · obtain ⟨f, b, k1, k2⟩ := lkKerM_spec m h fv h1 h2
    have e : (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 ^ 42 := by norm_num
    exact ⟨f, b, by change val (lkKerM m W v) + _ ≤ _; linarith only [k1, e],
      by change _ ≤ val (lkKerM m W v) + _ - _; linarith only [k2, e]⟩
  · exact lkKerNM_spec m h fv h1 h2

/-- **On a positive finite input**, in every mode, given a slow path that encloses. -/
theorem lkInF_pos (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {g : Binary32 → Binary32 × Binary32}
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x)
    (hg : F32.EnclX (g x).1 (g x).2 (lam * Real.log (F32.val x))) :
    F32.EnclX (lkInF m nf W g x).1 (lkInF m nf W g x).2 (lam * Real.log (F32.val x)) := by
  obtain ⟨fv, vv⟩ := extM_spec m hx
  have lo := Mathri.Log2.f32_pos_ge hx hpos
  have hi := F32.abs_val_lt x hx
  rw [abs_of_pos hpos] at hi
  rw [← vv] at lo hi
  obtain ⟨fy, hy, k1, k2⟩ := lkKerB_spec nf m h fv
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans lo)
    (hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [vv] at k1 k2
  unfold lkInF
  rw [ite_eq_left (lkPos_iff.2 ⟨hx, hpos⟩)]
  obtain ⟨fh, eh⟩ := lkHiM_spec m fy hy
  obtain ⟨e1, e2⟩ := abs_le.1 eh
  have b100 : (200 : ℝ) ≤ 2 ^ (100 : ℤ) := by norm_num
  have hb := abs_le_of_sub eh
  have t := abs_add_le (val (lkKerB m W nf (extM m x))) (1 / 2 ^ 38)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 38)] at t
  have p126 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 2 ^ 41 := by
    rw [show (1 : ℝ) / 2 ^ 41 = 2 ^ (-41 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine F32.brkSel_enclX fy fh (by linarith only [k1]) (by linarith only [k2, e1]) ?_
    (by linarith only [hy, b100]) (by linarith only [hb, t, hy, b100]) hg
  -- the ends are `2^-38` apart, so one is not tiny
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  obtain ⟨c1, c2⟩ := hc
  have n1 := (abs_lt.1 (c1.trans_le p126)).1
  have n2 := (abs_lt.1 (c2.trans_le p126)).2
  linarith only [n1, n2, e1]

/-- **The special inputs**. -/
theorem lkInF_ends (nf : Bool) (m : Mode) (W : Words) (g : Binary32 → Binary32 × Binary32) :
    Mathri.Log2.Log2SpecEnds32In (lkInF m nf W g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ends_of_lkEnd (g := lkEnd) fun _ _ => rfl
  have he : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ 0 < F32.val x) → lkInF m nf W g x = (lkEnd x, lkEnd x) :=
    fun x hx => by
      unfold lkInF
      rw [ite_eq_right fun h => hx (lkPos_iff.1 h)]
  refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [he x fun h => by rw [h0] at h; exact lt_irrefl _ h.2, h1 x hx h0]
  · rw [he x fun h => lt_asymm h0 h.2]; exact ⟨h2 x hx h0, h2 x hx h0⟩
  · rw [he x fun hf => ?_]
    · exact ⟨h3 x hx, h3 x hx⟩
    · have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf.1)
  · rw [he _ fun h => absurd h.1 (by decide), h4]
  · rw [he _ fun h => absurd h.1 (by decide)]; exact ⟨h5, h5⟩

/-- **The program in every mode**, for `F = λ·log`. -/
theorem lkInFn_spec (nf : Bool) (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {F : ℝ → ℝ}
    (hF : ∀ X, F X = lam * Real.log X) {g : Fn1I}
    (hg : (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
      F32.EnclX (g.runM m x).1 (g.runM m x).2 (F (F32.val x))) ∧
      Mathri.Log2.Log2SpecEnds32In (g.runM m)) (cold name : String) :
    (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x →
      F32.EnclX ((lkInFn nf W g cold name).runM m x).1 ((lkInFn nf W g cold name).runM m x).2 (F (F32.val x))) ∧
      Mathri.Log2.Log2SpecEnds32In ((lkInFn nf W g cold name).runM m) := by
  rw [show (lkInFn nf W g cold name).runM m = lkInF m nf W (g.runM m) from
    funext (lkInFn_runM nf m W g cold name)]
  refine ⟨fun x hx hpos => ?_, lkInF_ends nf m W _⟩
  have := hg.1 x hx hpos
  rw [hF] at this ⊢
  exact lkInF_pos nf m h hx hpos this

end Mathri.Log.LK
