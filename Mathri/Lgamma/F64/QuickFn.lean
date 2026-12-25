/-
The binary64 `lgamma` in front of a slower program `g` of the same promise (docs/lgamma.md), to
nearest: on `-1.59 < x < 2.4` away from the poles the quick kernel (`Mathri.Lgamma.F64.Quick`), and
`g` elsewhere, where the test of `_cr` or `_in` fails, and for `_in` and `_p0`
where `|q| ≤ t_i`, beside the zeros of `lgamma`.

* `lgQCrFn`, `lgQCr_spec`: `RN(log |Γ(x)|)` for a `g` that is;
* `lgQInFn`: a strict enclosure, `lgQIn_spec` in `Mathri.Lgamma.F64.IN.Quick`;
* `lgQP0Fn`, `lgQP0_spec`: within an ulp, no axiom of its own.
-/
module

public import Mathri.Tgamma.F64.QuickIR
public import Mathri.Lgamma.F64.Quick
public import Mathri.Lgamma.F64.QuickLnIR
public import Mathri.Lgamma.F64.QuickEnd
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.FastIRKer
import Mathri.F64.TwoSum
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Tgamma FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The kernel from the cell, context `[l, h, Dl, r, z, D, …]`. -/
def lgQKerIR (nf : Bool) : Exp TgKCtx ddT :=
  -- [L₂, L₁, l, h, Dl, r, z, D, …]; [t₂, t₁, L₂, L₁, l, h, …]
  .note (.rem "cell - log|D|, D + Dl with the sign of D taken off") <|
  .unpack (names := ["L1", "L2"]) (qLnIR nf (absD (v# 5)) (.ite (.lt64 (v# 5) (.f64 0)) (.neg64 (v# 2)) (v# 2))) <|
  .unpack (names := ["t1", "t2"]) (t2sIR (v# 3) (.neg64 (v# 1))) <|
  .tcons (v# 1) (.tcons (.sub64 (.add64 (v# 0) (v# 4)) (v# 2)) .tnil)

/-- The program: `e` on the kernel's value, `slow` on `x` where the kernel does not apply. -/
def lgQShellIR (nf : Bool) (T : List (BitVec 64)) {τ : Ty} (e : Exp TgQCtx τ)
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) : Exp [.f64] τ :=
  qShellIR nf "gam64_lg_qcell" T (lgQKerIR nf) e slow

theorem lgQShellIR_eval (nf : Bool) (T : List (BitVec 64)) {τ : Ty} (e : Exp TgQCtx τ)
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) (pool : Nat → Binary32) (x : Binary64)
    (ve vs : τ.denote)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64) (ρ : Env Γ), y.evalP pool ρ = x →
      (slow Γ y).evalP pool ρ = vs)
    (he : ∀ ρ : Env TgQCtx, ρ.get .zero = (lgQK nf T x).2 →
      ρ.get (.succ .zero) = (lgQK nf T x).1 →
      ρ.get (.succ (.succ (.succ (.succ (.succ .zero))))) = tgQR x <<< 4 →
      ρ.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero))))))))))))) = x → e.evalP pool ρ = ve) :
    (lgQShellIR nf T e slow).evalP pool (.cons x .nil) = if tgQDom x then ve else vs :=
  qShellIR_eval nf _ T _ e slow pool x (lgQK nf T x) ve vs
    (fun ρ h0 h1 h3 h4 => by
      unfold lgQKerIR
      dsimp only [List.reverseAux]
      simp only [ev_note, ev_un2, qLnIR_eval, t2sIR_eval, absD_eval, ev_ite, ev_lt, ev_neg, ev_f64, ev_var,
        ev_tcons, ev_tnil, ev_sub, ev_add, get0, getS, h0, h1, h3, h4, decide_eq_true_eq]
      rfl) hs he

theorem lgQShellIR_nofail (nf : Bool) (T : List (BitVec 64)) {τ : Ty} (e : Exp TgQCtx τ)
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ τ) (he : e.hasFail = false)
    (hs : ∀ (Γ : List Ty) (y : Exp Γ .f64), y.hasFail = false → (slow Γ y).hasFail = false) :
    (lgQShellIR nf T e slow).hasFail = false := by
  refine qShellIR_nofail nf _ T _ e slow ?_ he hs
  simp only [lgQKerIR, Exp.hasFail, qLnIR_nofail, absD_nofail, t2sIR_nofail, Bool.or_self]

/-- The end of `_cr`: the test with `E_i`. -/
def lgQCrEnd (T : List (BitVec 64)) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ .f64) :
    Exp TgQCtx .f64 :=
  .note (.rem "\nRounding test: q + (o - E) and q + (o + E) are the same binary64.") <|
  .let_ "E" (rowIR T (v# 5) 13) <|
    qCrIR .zero (.succ .zero) (.succ (.succ .zero)) (slow _ (v# 15))

/-- `t_i < |q|`. -/
def lgQFarIR (T : List (BitVec 64)) : Exp TgQCtx .bool :=
  .expect (.lt64 (rowIR T (v# 5) 14) (absD (v# 1))) true

/-- Half the unit of `q`'s binade, less `E`. -/
def lgQHalf (q E : Binary64) : Binary64 := nbrHalf 0x0350000000000001#64 q - E

/-- The end of `_in`. -/
def lgQInEnd (T : List (BitVec 64))
    (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) :
    Exp TgQCtx (.tup [.f64, .f64]) :=
  .ite (lgQFarIR T)
    -- [w, o, q, …]; [lo, w, o, q, …]; [hi, lo, …]
    (.note (.rem "\nThe ends, w half the unit of q's binade less the error, unless q is near 0") <|
      .let_ "w" (.sub64 (nbrHalfIR 0x0350000000000001#64 (v# 1)) (rowIR T (v# 5) 13)) <|
      .let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) <|
      .let_ "hi" (.add64 (v# 3) (.add64 (v# 2) (v# 1))) <|
      nbrEndSIR (slow _ (v# 16)))
    (slow _ (v# 13))

/-- The end of `_p0`. -/
def lgQP0End (T : List (BitVec 64)) (slow : (Γ : List Ty) → Exp Γ .f64 → Exp Γ .f64) :
    Exp TgQCtx .f64 :=
  .ite (lgQFarIR T) (.add64 (v# 1) (v# 0)) (slow _ (v# 13))

/-- `_cr` in front of `g`, the cold function `cold`. -/
def lgQCrFn (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (wide cold name : String) : Fn1D :=
  ⟨name, lgQShellIR nf T (lgQCrEnd T fun _ y => g.cold cold y) fun _ y => wideIR g wide y⟩

/-- `_in` in front of `g`. -/
def lgQInFn (nf : Bool) (T : List (BitVec 64)) (g : Fn1DI) (wide cold name : String) : Fn1DI :=
  ⟨name, lgQShellIR nf T (lgQInEnd T fun _ y => g.cold cold y) fun _ y => wideInIR g wide y⟩

/-- `_p0` in front of `f`, the function `wide`, out of the domain of the kernel, and of `g`, the cold
function `cold`, beside the zeros. -/
def lgQP0Fn (nf : Bool) (T : List (BitVec 64)) (f g : Fn1D) (wide cold name : String) : Fn1D :=
  ⟨name, lgQShellIR nf T (lgQP0End T fun _ y => g.cold cold y) fun _ y => wideIR f wide y⟩

/-! ## Their values -/

/-- `t_i < |q|`. -/
def lgQFar (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Prop :=
  fw (tgQW T 14 x) < ExecFloat.Binary.abs (lgQK nf T x).1

instance (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Decidable (lgQFar nf T x) := by
  unfold lgQFar; infer_instance

private theorem far_eval (nf : Bool) (T : List (BitVec 64)) (x : Binary64) (ρ : Env TgQCtx)
    (h1 : ρ.get (.succ .zero) = (lgQK nf T x).1)
    (h4 : ρ.get (.succ (.succ (.succ (.succ (.succ .zero))))) = tgQR x <<< 4) :
    (lgQFarIR T).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = decide (lgQFar nf T x) := by
  unfold lgQFarIR
  rw [ev_expect, ev_lt, absD_eval, ev_var, h1,
    rowIR_eval T _ (tgQR x) 14 (L := 16) (by norm_num) _ ρ (by rw [ev_var]; exact h4)]
  rfl

theorem lgQCr_run (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (wide cold name : String)
    (x : Binary64) : (lgQCrFn nf T g wide cold name).run x =
      if tgQDom x ∧ qTest (lgQK nf T x).1 (lgQK nf T x).2 (fw (tgQW T 13 x)) then
        (lgQK nf T x).1 + ((lgQK nf T x).2 - fw (tgQW T 13 x)) else g.run x := by
  have h := lgQShellIR_eval nf T (lgQCrEnd T fun _ y => g.cold cold y)
    (fun _ y => wideIR g wide y) (fun w => ExecFloat.Binary.ofNatBits w) x
    (if qTest (lgQK nf T x).1 (lgQK nf T x).2 (fw (tgQW T 13 x)) then
      (lgQK nf T x).1 + ((lgQK nf T x).2 - fw (tgQW T 13 x)) else g.run x) (g.run x)
    (fun Γ y ρ hy => by rw [wideIR_eval, hy])
    (fun ρ h0 h1 h4 h13 => by
      unfold lgQCrEnd
      rw [ev_note, ev_let, rowIR_eval T _ (tgQR x) 13 (L := 16) (by norm_num) _ ρ (by rw [ev_var]; exact h4),
        qCrIR_eval (z := g.run x) _ _ _ _ _ _ (fun a => by
          rw [Fn1D.cold_eval, ev_var]
          simp only [getS]
          rw [h13])]
      simp only [getS, get0, h0, h1]
      rfl)
  refine (show (lgQCrFn nf T g wide cold name).run x = _ from h).trans ?_
  by_cases hd : tgQDom x
  · simp only [hd, true_and, ite_true]
  · simp only [hd, false_and, ite_false]

/-- The ends of `_in`. -/
def lgQEnds (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  let q := (lgQK nf T x).1
  let o := (lgQK nf T x).2
  let w := lgQHalf q (fw (tgQW T 13 x))
  (q + (o - w), q + (o + w))

theorem lgQIn_run (nf : Bool) (T : List (BitVec 64)) (g : Fn1DI) (wide cold name : String)
    (x : Binary64) : (lgQInFn nf T g wide cold name).run x =
      if tgQDom x ∧ lgQFar nf T x then nbrSelS (lgQEnds nf T x) (g.run x) else g.run x := by
  set p := if lgQFar nf T x then nbrSelS (lgQEnds nf T x) (g.run x) else g.run x with hp
  have h := lgQShellIR_eval nf T (lgQInEnd T fun _ y => g.cold cold y)
    (fun _ y => wideInIR g wide y) (fun w => ExecFloat.Binary.ofNatBits w) x
    ((p.1, p.2, ()) : Ty.denote (.tup [.f64, .f64])) ((g.run x).1, (g.run x).2, ())
    (fun Γ y ρ hy => by rw [wideInIR_eval, hy])
    (fun ρ h0 h1 h4 h13 => by
      have hH : (Exp.sub64 (nbrHalfIR 0x0350000000000001#64 (v# 1)) (rowIR T (v# 5) 13)).evalP
          (fun w => ExecFloat.Binary.ofNatBits w) ρ =
          lgQHalf (lgQK nf T x).1 (fw (tgQW T 13 x)) := by
        rw [ev_sub, rowIR_eval T _ (tgQR x) 13 (L := 16) (by norm_num) _ ρ (by
          rw [ev_var]; exact h4)]
        unfold nbrHalfIR
        rw [ev_ofBits, ev_isub, ev_and, ev_bits, ev_var, h1, ev_word, ev_word]
        rfl
      unfold lgQInEnd
      rw [ev_ite, far_eval nf T x ρ h1 h4, hp]
      by_cases hf : lgQFar nf T x
      swap
      · rw [ite_eq_right (by simpa using hf), ite_eq_right hf, Fn1DI.cold_eval, ev_var, h13]
      rw [ite_eq_left (by simpa using hf), ite_eq_left hf, ev_note, ev_let, hH, ev_let, ev_let]
      have e1 : (Exp.add64 (v# 2) (.sub64 (v# 1) (v# 0))).evalP
          (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (t := .f64) (lgQHalf (lgQK nf T x).1 (fw (tgQW T 13 x))) ρ) =
          (lgQEnds nf T x).1 := by
        simp only [ev_add, ev_sub, ev_var, getS, get0, h0, h1]; rfl
      rw [e1]
      have e2 : (Exp.add64 (v# 3) (.add64 (v# 2) (v# 1))).evalP
          (fun w => ExecFloat.Binary.ofNatBits w) (.cons (t := .f64) (lgQEnds nf T x).1
          (.cons (t := .f64) (lgQHalf (lgQK nf T x).1 (fw (tgQW T 13 x))) ρ)) =
          (lgQEnds nf T x).2 := by
        simp only [ev_add, ev_var, getS, get0, h0, h1]; rfl
      rw [e2, nbrEndSIR_eval (z := g.run x) _ _ _ (by
        rw [Fn1DI.cold_eval, ev_var]
        simp only [getS]
        rw [h13])])
  have h' : (lgQInFn nf T g wide cold name).run x =
      ((if tgQDom x then ((p.1, p.2, ()) : Ty.denote (.tup [.f64, .f64]))
          else ((g.run x).1, (g.run x).2, ())).1,
        (if tgQDom x then ((p.1, p.2, ()) : Ty.denote (.tup [.f64, .f64]))
          else ((g.run x).1, (g.run x).2, ())).2.1) := by
    rw [← h]; rfl
  rw [h', hp]
  by_cases hd : tgQDom x
  · simp only [hd, true_and, ite_true]
  · simp only [hd, false_and, ite_false]

theorem lgQP0_run (nf : Bool) (T : List (BitVec 64)) (f g : Fn1D) (wide cold name : String)
    (x : Binary64) : (lgQP0Fn nf T f g wide cold name).run x =
      if tgQDom x then if lgQFar nf T x then (lgQK nf T x).1 + (lgQK nf T x).2 else g.run x
      else f.run x := by
  have h := lgQShellIR_eval nf T (lgQP0End T fun _ y => g.cold cold y)
    (fun _ y => wideIR f wide y) (fun w => ExecFloat.Binary.ofNatBits w) x
    (if lgQFar nf T x then (lgQK nf T x).1 + (lgQK nf T x).2 else g.run x) (f.run x)
    (fun Γ y ρ hy => by rw [wideIR_eval, hy])
    (fun ρ h0 h1 h4 h13 => by
      unfold lgQP0End
      rw [ev_ite, far_eval nf T x ρ h1 h4, ev_add, ev_var, ev_var, h0, h1, Fn1D.cold_eval, ev_var,
        h13]
      simp only [decide_eq_true_eq])
  exact h

/-! ## Their promises -/

theorem val_w1 : val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
  have := (of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)).2
  rw [this]; simp

theorem val_w2 : val (ExecFloat.Binary.ofNatBits 0x4000000000000000 : Binary64) = 2 := by
  have := (of_decodes (w := 0x4000000000000000) (q := 2) (by decide +kernel)).2
  rw [this]; simp

theorem lg_ends_congr {f g : Binary64 → Binary64} (hg : LgammaEnds64 g)
    (h : ∀ x, ¬(Fin64 x ∧ Reg (val x)) → f x = g x)
    (h₁ : f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) =
      g (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))
    (h₂ : f (ExecFloat.Binary.ofNatBits 0x4000000000000000) =
      g (ExecFloat.Binary.ofNatBits 0x4000000000000000)) : LgammaEnds64 f := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  have nf : ∀ x : Binary64, ¬Fin64 x → f x = g x := fun x hx => h x fun c => hx c.1
  have z : ∀ x : Binary64, val x = 0 → f x = g x := fun x hx => h x fun c => c.2 0 (by
    rw [hx]; simp)
  have v0 : val (ExecFloat.Binary.ofNatBits 0 : Binary64) = 0 := by
    have := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2
    rw [this]; simp
  have v1 : val (ExecFloat.Binary.ofNatBits 0x8000000000000000 : Binary64) = 0 := by
    have := (of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel)).2
    rw [this]; simp
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x fx n hn hv => ?_⟩
  · rw [nf x (sp64_nan_not_fin hx)]
    exact g1 x hx
  · rw [z _ v0]; exact g2
  · rw [z _ v1]; exact g3
  · rw [nf _ (by decide +kernel)]; exact g4
  · rw [nf _ (by decide +kernel)]; exact g5
  · rw [h₁]; exact g6
  · rw [h₂]; exact g7
  · rw [h x fun c => c.2 n hv]; exact g8 x fx n hn hv

private theorem e59 : (1 : ℝ) / 2 ^ 59 ≤ 1 / 2 ^ 50 := by norm_num

/-- At `1` and `2`, where `lgamma` is zero, the tests fail. -/
theorem zero_fails (nf : Bool) {T : List (BitVec 64)} (hT : LgQuickOK T) {x : Binary64}
    (hx : val x = 1 ∨ val x = 2) (h : tgQDom x) :
    ¬qTest (lgQK nf T x).1 (lgQK nf T x).2 (fw (tgQW T 13 x)) ∧ ¬lgQFar nf T x := by
  obtain ⟨-, -, fq, fo, hq, μ, d, μ0, μ1, ho, hd, fE, hE, hE59, ft, ht, htE⟩ := lgQK_spec nf hT h
  have hY : Real.log |Real.Gamma (val x)| = 0 := by
    rcases hx with e | e
    · rw [e, Real.Gamma_one, abs_one, Real.log_one]
    · rw [e, Real.Gamma_two, abs_one, Real.log_one]
  rw [hY, sub_zero] at hd
  set q := (lgQK nf T x).1
  set o := (lgQK nf T x).2
  set E := fw (tgQW T 13 x)
  set t := fw (tgQW T 14 x)
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  have E0 : 0 ≤ val E := by
    have : (0 : ℝ) ≤ 2 / 2 ^ 53 * μ := by
      have : (0 : ℝ) ≤ μ := le_trans (by positivity) μ0
      positivity
    linarith only [this, hE, d0]
  constructor
  · intro ht
    have b : |val o| + val E ≤ 1 := by
      have n : (1 : ℝ) / 2 ^ 8 + 1 / 2 ^ 59 ≤ 1 := by norm_num
      linarith only [ho, μ1, hE59, n]
    have one : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
    have b1 : |val o - val E| ≤ |val o| + val E := by
      have := abs_sub (val o) (val E); rwa [abs_of_nonneg E0] at this
    have b2 : |val o + val E| ≤ |val o| + val E := by
      have := abs_add_le (val o) (val E); rwa [abs_of_nonneg E0] at this
    obtain ⟨f1, -, e1⟩ := op_sub fo fE ((b1.trans b).trans one)
    obtain ⟨f2, -, e2⟩ := op_add fo fE ((b2.trans b).trans one)
    have m1 := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have m2 := mul_le_mul_of_nonneg_left b2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have h100 : (100 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 7 ≤ 1000))
    have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have c1 : |val (o - E)| ≤ 3 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num)
        (add_nonneg (abs_nonneg (val o)) E0)
      linarith only [abs_le_of_sub e1, m1, b1, b, this, t0,
        show (1 : ℝ) / 2 ^ 100 ≤ 1 by norm_num]
    have c2 : |val (o + E)| ≤ 3 := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num)
        (add_nonneg (abs_nonneg (val o)) E0)
      linarith only [abs_le_of_sub e2, m2, b2, b, this, t0,
        show (1 : ℝ) / 2 ^ 100 ≤ 1 by norm_num]
    obtain ⟨-, v1, -⟩ := op_add fq f1
      (by linarith only [abs_add_le (val q) (val (o - E)), hq, c1, h100])
    obtain ⟨-, v2, -⟩ := op_add fq f2
      (by linarith only [abs_add_le (val q) (val (o + E)), hq, c2, h100])
    have heq : val (q + (o - E)) = val (q + (o + E)) := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (q + (o - E)), ht,
        ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨y1, y2⟩ := abs_le.1 hd
    obtain ⟨u1, u2⟩ := abs_le.1 e1
    obtain ⟨w1, w2⟩ := abs_le.1 e2
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 59) + 1 / 2 ^ 100 + 1 / 2 ^ 80 ≤
        1 / 2 ^ 53 * (1 / 2 ^ 17) := by norm_num
    have lo : val q + val (o - E) ≤ -(1 / 2 ^ 80) := by
      linarith only [u2, m1, y2, hE, ho, μ0, hE59, n, t0]
    have hi : 0 ≤ val q + val (o + E) := by
      linarith only [w1, m2, y1, hE, ho, μ0, hE59, n, t0, show (0 : ℝ) < 1 / 2 ^ 80 by positivity]
    have g : OnGrid (-(1 / 2 ^ 80) : ℝ) := by
      have := onGrid_of_int (-1) (-80) (by norm_num) (by norm_num)
      rwa [show ((-1 : ℤ) : ℝ) * 2 ^ (-80 : ℤ) = -(1 / 2 ^ 80) by norm_num] at this
    have r1 := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono fmt lo
    have r2 := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono fmt hi
    rw [← v1, roundAt_of_onGrid g] at r1
    rw [← v2, ← heq, roundAt_of_onGrid onGrid_zero] at r2
    linarith only [r1, r2, show (0 : ℝ) < 1 / 2 ^ 80 by positivity]
  · intro hf
    have hf' := (lt_iff ft (abs_fin fq)).1 hf
    rw [val_abs fq] at hf'
    have h1 := abs_sub_abs_le_abs_sub (val q) (-val o)
    rw [abs_neg, sub_neg_eq_add] at h1
    have t0 : 0 < val t := by linarith only [ht, μ0, show (0 : ℝ) < 1 / 2 ^ 17 by positivity]
    have h2 : val E ≤ val t / 2 ^ 56 := by
      have := mul_nonneg E0 (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)
      linarith only [htE, this]
    have h3 : val t / 2 ^ 56 ≤ val t / 4 := div_le_div_of_nonneg_left t0.le (by norm_num) (by norm_num)
    have h4 : (0 : ℝ) ≤ 2 / 2 ^ 53 * μ := by
      have : (0 : ℝ) ≤ μ := le_trans (by positivity) μ0
      positivity
    linarith only [h1, h2, h3, h4, hf', hd, hE, ho, ht, t0]

private theorem p6 : (50 : ℝ) ≤ 2 ^ 900 :=
  le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 6 ≤ 900))

/-- **`_cr`.** -/
theorem lgQCr_spec (nf : Bool) {T : List (BitVec 64)} (hT : LgQuickOK T) {g : Fn1D}
    (hg : LgammaSpec64CR g.run) (wide cold name : String) :
    LgammaSpec64CR (lgQCrFn nf T g wide cold name).run := by
  have zero : ∀ x, val x = 1 ∨ val x = 2 → (lgQCrFn nf T g wide cold name).run x = g.run x :=
    fun x hx => by
      rw [lgQCr_run, ite_eq_right]
      exact fun c => (zero_fails nf hT hx c.1).1 c.2
  refine ⟨fun x fx reg => ?_, lg_ends_congr hg.2 (fun x hx => ?_) (zero _ (.inl val_w1))
    (zero _ (.inr val_w2))⟩
  · rw [lgQCr_run]
    split_ifs with h
    swap
    · exact hg.1 x fx reg
    obtain ⟨hdom, ht⟩ := h
    obtain ⟨-, -, fq, fo, hq, μ, d, μ0, μ1, ho, hd, fE, hE, hE59, -⟩ := lgQK_spec nf hT hdom
    have one : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
    refine quick_rn fq fo fE (hq.trans p6) ((ho.trans (μ1.trans (by norm_num))).trans one)
      ((hE59.trans (by norm_num)).trans one) hd ?_ ht
    have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 59) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 17) := by norm_num
    linarith only [hE, ho, μ0, hE59, t0, n]
  · rw [lgQCr_run, ite_eq_right]
    exact fun c => hx ⟨(lgQK_spec nf hT c.1).1, (lgQK_spec nf hT c.1).2.1⟩

/-- No `fail` of its own. -/
theorem lgQCr_nofail (nf : Bool) (T : List (BitVec 64)) {g : Fn1D} (hg : g.body.hasFail = false)
    (wide cold name : String) : (lgQCrFn nf T g wide cold name).body.hasFail = false := by
  have hc : ∀ (Γ : List Ty) (y : Exp Γ .f64), y.hasFail = false →
      (g.cold cold y).hasFail = false := fun Γ y hy => by
    simp [Fn1D.cold, Exp.hasFail, hg, hy]
  refine lgQShellIR_nofail nf T _ _ ?_ fun Γ y hy => by
    simp [wideIR, Exp.hasFail, hg, hy]
  unfold lgQCrEnd
  simp only [Exp.hasFail, rowIR_nofail, Bool.false_or]
  exact qCrIR_nofail _ _ _ _ (hc _ _ rfl)

/-- **`_p0`.** -/
theorem lgQP0_spec (nf : Bool) {T : List (BitVec 64)} (hT : LgQuickOK T) {f g : Fn1D}
    (hf : LgammaSpec64 f.run 0) (hg : LgammaSpec64 g.run 0) (wide cold name : String) :
    LgammaSpec64 (lgQP0Fn nf T f g wide cold name).run 0 := by
  -- at `1` and `2` both programs give `+0`
  have zero : ∀ x, val x = 1 ∨ val x = 2 → g.run x = f.run x →
      (lgQP0Fn nf T f g wide cold name).run x = f.run x := fun x hx e => by
    rw [lgQP0_run]
    split_ifs with h1 h2
    · exact absurd h2 (zero_fails nf hT hx h1).2
    · exact e
    · rfl
  obtain ⟨-, -, -, -, -, f1, f2, -⟩ := hf.2
  obtain ⟨-, -, -, -, -, g1, g2, -⟩ := hg.2
  refine ⟨fun x fx reg => ?_, lg_ends_congr hf.2 (fun x hx => ?_)
    (zero _ (.inl val_w1) (g1.trans f1.symm)) (zero _ (.inr val_w2) (g2.trans f2.symm))⟩
  · rw [lgQP0_run]
    split_ifs with hdom hf
    rotate_left
    · exact hg.1 x fx reg
    · exact hf.1 x fx reg
    obtain ⟨-, -, fq, fo, hq, μ, d, μ0, μ1, ho, hd, fE, hE, hE59, ft, ht, htE⟩ :=
      lgQK_spec nf hT hdom
    have hf' := (lt_iff ft (abs_fin fq)).1 hf
    rw [val_abs fq] at hf'
    have one : (1 : ℝ) ≤ 2 ^ 900 := one_le_pow₀ (by norm_num)
    refine quick_faithful fq fo (hq.trans p6) ((ho.trans (μ1.trans (by norm_num))).trans one)
      (hd.trans ?_)
    change d ≤ 1 / 2 ^ 54 * |(Real.log |Real.Gamma (val x)|)|
    set q := (lgQK nf T x).1
    set o := (lgQK nf T x).2
    set Y := Real.log |Real.Gamma (val x)|
    set t := val (fw (tgQW T 14 x))
    set E := val (fw (tgQW T 13 x))
    have M0 : (0 : ℝ) ≤ μ := le_trans (by positivity) μ0
    have d0 : 0 ≤ d := (abs_nonneg _).trans hd
    have h4 : (0 : ℝ) ≤ 2 / 2 ^ 53 * μ := by positivity
    have E0 : 0 ≤ E := by linarith only [hE, d0, h4]
    have h2 : E ≤ t / 2 ^ 56 := by
      have := mul_nonneg E0 (show (0 : ℝ) ≤ 1 / 2 ^ 30 by positivity)
      linarith only [htE, this]
    have h1 := abs_sub_abs_le_abs_sub (val q) Y
    have h3 : |val q - Y| ≤ d + μ := by
      have := abs_sub_le (val q) (val q + val o) Y
      rw [show val q - (val q + val o) = -val o by ring, abs_neg] at this
      linarith only [this, hd, ho]
    have h5 : t / 2 ^ 56 ≤ t / 4 :=
      div_le_div_of_nonneg_left (by linarith only [ht, M0]) (by norm_num) (by norm_num)
    have h6 : t / 4 ≤ |Y| := by linarith only [h1, h3, h5, h2, hf', ht, hE, h4]
    linarith only [h6, h2, hE, h4]
  · rw [lgQP0_run, ite_eq_right]
    exact fun c => hx ⟨(lgQK_spec nf hT c).1, (lgQK_spec nf hT c).2.1⟩

end Mathri.Lgamma
