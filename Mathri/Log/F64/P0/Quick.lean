/-
The faithful binary64 `log`, `log2` and `log10` (`p0`) on the kernel of the first stage of the correctly
rounded functions (`Mathri.Log.lfCore`), without its rounding test:

    if x is positive and normal:  h, l  with h + l close to log_b x;  h + l
    else the special results, or slow(x) if x is subnormal and positive

`slow` is a whole faithful function, called cold. The special inputs are in line: a cold function runs
lane by lane in SPMD code. No axiom.
-/
module

public import Mathri.Log.F64.CR.FastKer
public import Mathri.Log.F64.CR.FastSpec
public import Mathri.Log.F64.CR.NoFma.Fn
public import Mathri.IR.Cold
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log

open Mathri.Log.LFN Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The Lean model. -/
noncomputable def lfP0F (e : Bool) (P : LFWords) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  lq64G (fun x => (lfCore e P x).1 + (lfCore e P x).2) slow

/-- The program, `g` its slow path on the positive subnormal inputs, printed as the cold function
`cold`. -/
def lfP0Fn (e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lfCoreIR e P (.add64 (v# 2) (v# 0))) (l64ShellIR (g.cold cold (v# 1)))⟩

theorem lfP0Fn_run (e : Bool) (P : LFWords) (g : Fn1D) (cold name : String) (x : Binary64) :
    (lfP0Fn e P g cold name).run x = lfP0F e P (l64Shell g.run) x := by
  have h := l64ShellIR_eval (main := g.cold cold (v# 1)) (mainF := g.run) (fun _ => rfl) x
  unfold Exp.eval at h
  unfold lfP0Fn Fn1D.run Exp.eval lfP0F lq64G
  simp only [Exp.evalP, lfCoreIR_eval, Env.get, decide_eq_true_eq, h]
  rfl

/-- At `x = 1` the kernel gives `+0`, by the check of the correctly rounded function. -/
theorem lfCore_one {e : Bool} {P : LFWords} (h : lfOneOK e P = true) :
    ExecFloat.Binary.toNatBits ((lfCore e P (d64 wOne64)).1 + (lfCore e P (d64 wOne64)).2) = 0 := by
  have h1 := beq_iff_eq.1 h
  have key : ∀ v s t a : Binary64,
      ExecFloat.Binary.toNatBits (lfEnd P v s t a (d64 0x7ff8000000000000)) = 0 →
      ExecFloat.Binary.toNatBits ((lfHL P v s t a).1 + (lfHL P v s t a).2) = 0 := by
    intro v s t a h
    unfold lfEnd lfEndF at h
    split_ifs at h with hc
    · exact absurd h (by decide +kernel)
    · exact h
  cases e
  · refine key _ _ _ _ ?_
    simpa only [lf64Main, lfLg, lfT, lfRest, lfA, Bool.false_eq_true, ↓reduceIte] using h1
  · refine key _ _ _ _ ?_
    simpa only [lf64Main, lfLn, lfT, lfRest, ↓reduceIte] using h1

/-- `h + l` of a kernel under `LFNearP` is faithful. -/
theorem lfNear_faithful {E : Nat} {hd l v2 : Binary64} {Y c δ M : ℝ} (h : LFNearP E hd l v2 Y c δ M) :
    Fin64 (hd + l) ∧ |val (hd + l) - Y| ≤ ulp Y := by
  have hM0 := h.hM0
  have a1 := abs_add_le (val hd) (val l)
  have hl0 := abs_nonneg (val l)
  have hw := h.hw
  have hδ : δ ≤ M / 9 / 2 ^ 53 + M / 2 ^ 69 := by
    have := h.hδ
    have p : 0 ≤ (|val l| + (val v2 * (c / 2 ^ 53) + |val hd| / 2 ^ 70)) / 2 ^ 53 :=
      div_nonneg (add_nonneg hl0 (add_nonneg hw.1 (by positivity))) (by norm_num)
    linarith only [this, p, hw.2, h.hh.1, hM0]
  have fy := add_fin h.fh h.fl (big64 (a1.trans (by
    linarith only [h.hh.1, h.hl, h.hM1, show (1101 : ℝ) * (1 + 1 / 2 ^ 50) + 1101 / 24 ≤ 2 ^ 64 by
      norm_num])))
  refine ⟨fy, ?_⟩
  rw [add_val fy]
  refine faithful (h.hY.trans ?_)
  have hu := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have a2 := abs_sub_abs_le_abs_sub (val hd) (Y - val l)
  rw [show val hd - (Y - val l) = val hd + val l - Y by ring] at a2
  have a3 := abs_sub Y (val l)
  linarith only [a2, a3, h.hY, hδ, h.hh.2, h.hl, hu, hM0]

/-- **`h + l` is faithful** on every normal `x`. -/
theorem lfP0_fast {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L) (h1 : lfOneOK e P = true) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 ((lfCore e P x).1 + (lfCore e P x).2) ∧
      |val ((lfCore e P x).1 + (lfCore e P x).2) - Real.log (val x) / L| ≤
        ulp (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · have h2 := lfCore_one h1
    rw [← lf_eq_one hx hx1] at h2
    generalize (lfCore e P x).1 + (lfCore e P x).2 = y at h2
    have h3 : y = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h2]
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [h3, hx1, Real.log_one, zero_div]
    refine ⟨f, ?_⟩
    rw [show val (d64 0) = 0 by rw [v]; norm_num, sub_zero, abs_zero]
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0)
  · obtain ⟨c, δ, M, h⟩ := lfCore_near hP he hW hx hn hx1
    exact lfNear_faithful h

/-- **The whole function is faithful**, given a faithful slow path. -/
theorem lfP0Fn_spec {e : Bool} {P : LFWords} {L : ℝ} (hP : LFAll P L) (he : e = true → L = 1)
    (hW : LFWidth P L) (h1 : lfOneOK e P = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (g.run x) ∧
      |val (g.run x) - Real.log (val x) / L| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lfP0Fn e P g cold name).run x) ∧
      |val ((lfP0Fn e P g cold name).run x) - Real.log (val x) / L| ≤
        2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lfP0Fn e P g cold name).run := by
  rw [show (lfP0Fn e P g cold name).run = lfP0F e P (l64Shell g.run) from
    funext (lfP0Fn_run e P g cold name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ (l64Shell_ends _)⟩
  unfold lfP0F lq64G
  split_ifs with hc
  · rw [zpow_zero, one_mul]
    exact lfP0_fast hP he hW h1 hx (lq64_cond hc).2
  · rw [l64Shell_pos _ hx hpos]; exact hg.1 x hx hpos

/-- `lfP0Fn_spec` in base `e`. -/
theorem lfP0Fn_log {P : LFWords} (hP : LFAll P 1) (hW : LFWidth P 1) (h1 : lfOneOK true P = true)
    {g : Fn1D} (hg : LogSpec64 g.run 0) (cold name : String) :
    LogSpec64 (lfP0Fn true P g cold name).run 0 := by
  unfold LogSpec64 at hg ⊢
  have h := lfP0Fn_spec hP (fun _ => rfl) hW h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

/-! ## Without FMA -/

/-- The program on the kernel without FMA. -/
def lfP0FnN (e : Bool) (P : LFWords) (N : LFWordsN) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "Fast path on positive normal x") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word wMinN)) (.word wNormW)) true)
    (lfCoreNIR e P N (.add64 (v# 2) (v# 0))) (l64ShellIR (g.cold cold (v# 1)))⟩

theorem lfP0FnN_run (e : Bool) (P : LFWords) (N : LFWordsN) (g : Fn1D) (cold name : String)
    (x : Binary64) : (lfP0FnN e P N g cold name).run x =
      lq64G (fun x => (lfCoreN e P N x).1 + (lfCoreN e P N x).2) (l64Shell g.run) x := by
  have h := l64ShellIR_eval (main := g.cold cold (v# 1)) (mainF := g.run) (fun _ => rfl) x
  unfold Exp.eval at h
  unfold lfP0FnN Fn1D.run Exp.eval lq64G
  simp only [Exp.evalP, lfCoreNIR_eval, Env.get, decide_eq_true_eq, h]
  rfl

/-- **The function without FMA is faithful**, given a faithful slow path. -/
theorem lfP0FnN_spec {e : Bool} {P : LFWords} {N : LFWordsN} {L : ℝ} (hP : LFAllN P N L)
    (he : e = true → L = 1) (h1 : lfOneOKN e P N = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (g.run x) ∧
      |val (g.run x) - Real.log (val x) / L| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (cold name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lfP0FnN e P N g cold name).run x) ∧
      |val ((lfP0FnN e P N g cold name).run x) - Real.log (val x) / L| ≤
        2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lfP0FnN e P N g cold name).run := by
  rw [show (lfP0FnN e P N g cold name).run =
      lq64G (fun x => (lfCoreN e P N x).1 + (lfCoreN e P N x).2) (l64Shell g.run) from
    funext (lfP0FnN_run e P N g cold name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ (l64Shell_ends _)⟩
  unfold lq64G
  split_ifs with hc
  · rw [zpow_zero, one_mul]
    by_cases hx1 : val x = 1
    · obtain ⟨f, v⟩ := lfCoreN_one h1 hx hx1
      refine ⟨f, ?_⟩
      rw [v, hx1, Real.log_one, zero_div, sub_zero, abs_zero]
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0)
    · obtain ⟨c, δ, M, h⟩ := lfCoreN_near hP he hx (lq64_cond hc).2 hx1
      exact lfNear_faithful h
  · rw [l64Shell_pos _ hx hpos]; exact hg.1 x hx hpos

/-- `lfP0FnN_spec` in base `e`. -/
theorem lfP0FnN_log {P : LFWords} {N : LFWordsN} (hP : LFAllN P N 1) (h1 : lfOneOKN true P N = true)
    {g : Fn1D} (hg : LogSpec64 g.run 0) (cold name : String) :
    LogSpec64 (lfP0FnN true P N g cold name).run 0 := by
  unfold LogSpec64 at hg ⊢
  have h := lfP0FnN_spec hP (fun _ => rfl) h1 (g := g) (by simpa only [div_one] using hg) cold name
  simpa only [div_one] using h

end Mathri.Log
