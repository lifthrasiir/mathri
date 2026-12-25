/-
The shell of the fast `hypot` programs within `2^p` ulp: a kernel `k` where the words of `|x|` and `|y|`
are below that of `2^499` (`nGate`: no undeserved overflow flag) and a test `R` of the sum of the squares
holds, `slow` elsewhere (`gateF`, `gate_spec`); `hypot_cr`'s program without a fast path as `slow`
(`hypotCR_p`).
-/
module

public import Mathri.Hypot.F64.CR.FastN
public import Mathri.Hypot.Promise

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `k` on the range, `slow` elsewhere. -/
def gateF (R : Binary64 → Binary64 → Prop) [∀ x y, Decidable (R x y)]
    (k slow : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  if nGate x y then if R x y then k x y else slow x y else slow x y

/-- **A kernel on a range of finite pairs, not both zero.** -/
theorem gate_spec {R : Binary64 → Binary64 → Prop} [∀ x y, Decidable (R x y)]
    {k slow : Binary64 → Binary64 → Binary64} {p : ℤ}
    (hR : ∀ x y, R x y → Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ Fin64 (k x y) ∧
      |val (k x y) - norm (val x) (val y)| ≤ 2 ^ p * ulp (norm (val x) (val y)))
    (hs : HypotSpec64 slow p) : HypotSpec64 (gateF R k slow) p := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have off : ∀ {x y : Binary64}, ¬ R x y → gateF R k slow x y = slow x y := fun h => by
    unfold gateF; rw [ite_eq_right h, ite_self]
  have nan : ∀ {x : Binary64}, IsInf64 x → ¬ Fin64 x := by
    rintro x (h | h) <;> subst h <;> decide
  have nnan : ∀ {x : Binary64}, ExecFloat.Binary.isNaN x = true → ¬ Fin64 x := fun {x} hx h => by
    have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (h1.symm.trans h)
  refine ⟨fun x y fx fy => ?_, fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩
  · unfold gateF
    split_ifs with hg hr
    · obtain ⟨-, -, -, f, e⟩ := hR x y hr
      exact .inl ⟨f, e⟩
    · exact h1 x y fx fy
    · exact h1 x y fx fy
  · rw [off fun hr => ?_]
    · exact h2 x y h
    · rcases h with h | h
      · exact nan h (hR x y hr).1
      · exact nan h (hR x y hr).2.1
  · rw [off fun hr => ?_]
    · exact h3 x y h h'
    · rcases h with h | h
      · exact nnan h (hR x y hr).1
      · exact nnan h (hR x y hr).2.1
  · rw [off fun hr => ?_]
    · exact h4 x y fx fy hx hy
    · have := (hR x y hr).2.2.1
      rw [hx, hy] at this
      simp [norm] at this

/-- `hypot_cr`'s program without a fast path is within `2^p` ulp. -/
theorem hypotCR_p (nf : Bool) {p : ℤ} (hp : 0 ≤ p) : HypotSpec64 (hypotCR nf) p := by
  obtain ⟨h1, h2, h3⟩ := hypotCR_spec nf
  refine ⟨fun x y hx hy => ?_, h3⟩
  by_cases hl : norm (val x) (val y) < ovf64
  · exact .inl (F64.close_of_rn (h1 x y hx hy hl) hp)
  · have hl := not_lt.1 hl
    refine .inr ⟨h2 x y hx hy hl, ?_⟩
    have := mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) p).le
      (ulp64_nonneg (norm (val x) (val y)))
    linarith only [this, hl, max64_lt_ovf64]

/-- The shell as MathriIR, on the kernel past the test of the arguments. -/
def gateBodyIR (nf : Bool) (body : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "One test on both words for |x|, |y| < 2^499, so that no square overflows.") <|
  .ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0))) (.word 0x8000000000000000#64)) true)
    body (crSlowCall nf (v# 1) (v# 0))

theorem gateBodyIR_eval (nf : Bool) {body : Exp [.f64, .f64] .f64}
    {R : Binary64 → Binary64 → Prop} [∀ x y, Decidable (R x y)] {k : Binary64 → Binary64 → Binary64}
    (h : ∀ x y, body.eval (.cons y (.cons x .nil)) = if R x y then k x y else hypotCR nf x y)
    (x y : Binary64) :
    (gateBodyIR nf body).eval (.cons y (.cons x .nil)) = gateF R k (hypotCR nf) x y := by
  have e : (gateBodyIR nf body).eval (.cons y (.cons x .nil)) =
      if nGate x y then body.eval (.cons y (.cons x .nil))
      else (crSlowCall nf (v# 1) (v# 0) : Exp [.f64, .f64] .f64).eval (.cons y (.cons x .nil)) := rfl
  have s : (crSlowCall nf (v# 1) (v# 0) : Exp [.f64, .f64] .f64).eval (.cons y (.cons x .nil)) =
      hypotCR nf x y := crSlowCall_eval nf (v# 1) (v# 0) (.cons y (.cons x .nil))
  rw [e, h, s]; rfl

end Mathri.Hypot.F64
