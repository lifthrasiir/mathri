/-
The program of `mathri_ctanpi_pe5` and the values it computes. With `s` and `c` the correctly rounded
`sinpi v` and `cospi v`, and `S`, `C` the `sinh πu` and `cosh πu` of `Mathri.Complex.Pi.sinhF` and
`coshF`, the parts of `tanh (π(u + iv))` are, with `D = S² + c²`,

- `S·C/D` and `s·c/D` up to `|u| = 20`; below `2^-30`, `(π/D)·u` for the first, and `1/(πu)` where
  `c = 0`;
- `±1` and `s·c/S/S` up to `|u| = 222`, then `±1` and `s·c·2^-1074`.
-/
module

public import Mathri.Complex.Tanpi.Promise
public import Mathri.Complex.Tanpi.F64.PE5.Parts
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Tanpi.F64.PE5

open FloatLib.Floats Mathri.Complex.Pi Mathri.Complex.Sinh Mathri.Complex.Tanh
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Atanpi (invPi)

/-! ## The program -/

section
open Mathri.IR

/-- `±1` with the sign of `a`. -/
def oneE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 a (.f64 0)) (.f64 0xbff0000000000000) (.f64 0x3ff0000000000000)

/-- `a` where it is a zero, else `b`. -/
def ozE {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 := .ite (isZero64E a) a b

/-- From `|u| = 20` up to `222`, in `[S, C₀, S₀, l, p, c, s, v, u]`. -/
def midE : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "20 < |x| <= 222: re = +-1, and im = s*c/S/S, S = sinh pi*x.") <|
  pairE (oneE (v# 8)) (ozE (v# 7) (.div64 (.div64 (.mul64 (v# 6) (v# 5)) (v# 0)) (v# 0)))

/-- Up to `|u| = 20`, in the same context. -/
def lowE : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| <= 20: D = S^2 + c^2, re = S*C/D, im = s*c/D, S, C = sinh, cosh of pi*x.") <|
  .note (.rem "Below 2^-30: re = pi*x/D, or 1/(pi*x) where c = 0.") <|
  .let_ "D" (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 5) (v# 5))) <|
  .ite (.expect (.lt64 (signE (v# 9) (v# 9)) (.f64 0x3e10000000000000)) false)
    (.ite (isZero64E (v# 6))
      (pairE (.mul64 (.div64 (.f64 0x3fd45f306dc9c883) (.mul64 (v# 9) (.f64 0x4630000000000000)))
          (.f64 0x4630000000000000))
        (.mul64 (v# 7) (v# 6)))
      (pairE (ozE (v# 9) (.mul64 (.div64 (.f64 0x400921fb54442d18) (v# 0)) (v# 9)))
        (ozE (v# 8) (.div64 (.mul64 (v# 7) (v# 6)) (v# 0)))))
    (pairE (.div64 (.mul64 (v# 1) (.add64 (v# 2) (.mul64 (v# 3) (v# 4)))) (v# 0))
      (ozE (v# 8) (.div64 (.mul64 (v# 7) (v# 6)) (v# 0))))

/-- Up to `|u| = 222`, in `[c, s, v, u]`. -/
def nearE (sh ch : Fn1D) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "p + l = pi*x as a double-double; S = sinh(p + l) from sinh and cosh of p.") <|
  .let_ "p" (.mul64 (.f64 0x400921fb54442d18) (v# 3)) <|
  .let_ "l" (.add64 (F64.dkPCall (.f64 0x400921fb54442d18) (v# 4) (v# 0))
    (.mul64 (.f64 0x3ca1a62633145c07) (v# 4))) <|
  .let_ "S0" (call1 sh (v# 1)) <|
  .let_ "C0" (call1 ch (v# 2)) <|
  .let_ "S" (.ite (.lt64 (signE (v# 7) (v# 7)) (.f64 0x3fb0000000000000)) (v# 1)
    (.add64 (v# 1) (.mul64 (v# 0) (v# 2)))) <|
  .ite (.lt64 (.f64 0x4034000000000000) (signE (v# 8) (v# 8))) midE lowE

/-- Beyond `|u| = 222`. -/
def farE : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| > 222: re = +-1, and im = s*c*2^-1074, which keeps only the sign.") <|
  pairE (oneE (v# 3)) (ozE (v# 2) (.mul64 (.mul64 (v# 1) (v# 0)) (.f64 1)))

/-- `u = ±0` and `cos πv = 0`. -/
def atPole : Exp [.f64, .f64, .f64, .f64] .bool :=
  .ite (isZero64E (v# 3)) (isZero64E (v# 0)) (.bconst false)

/-- A pole: the infinity of the sign of `sin πv`. -/
def poleE : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "A pole, x = +-0 and cos pi*y = 0: the infinity of the sign of sin pi*y; divide-by-zero.") <|
  pairE (v# 3) (.flag .divByZero (v# 3)
    (.ite (.lt64 (v# 1) (.f64 0)) (.f64 0xfff0000000000000) (.f64 0x7ff0000000000000)))

/-- Both parts on finite inputs. -/
def mainE (s c sh ch : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "s, c = sinpi y, cospi y.") <|
  .let_ "s" (call1 s (v# 0)) <|
  .let_ "c" (call1 c (v# 1)) <|
  .ite atPole poleE
    (.ite (.expect (.lt64 (.f64 0x406bc00000000000) (signE (v# 3) (v# 3))) false) farE (nearE sh ch))

/-- `v` infinite (invalid) or NaN, `u` finite. -/
def yE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "y infinite or NaN, x finite: NaN, invalid for an infinite y; re = x where x = +-0.") <|
  pairE (.ite (isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)) (nan64E (v# 0))

/-- `v`, times `2^100` below `2^-900`: `Mathri.Complex.Pi.upF`. -/
def upE : Exp [.f64, .f64] .f64 :=
  .note (.rem "y, times 2^100 below 2^-900, for the sine of a tiny argument.") <|
  .ite (.lt64 (signE (v# 0) (v# 0)) (.f64 0x07b0000000000000))
    (.mul64 (v# 0) (.f64 0x4630000000000000)) (v# 0)

/-- `u = ±∞`. -/
def infE (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x = +-inf: re = +-1, im a zero with the sign of sin pi*y cos pi*y, +0 for y not finite.") <|
  pairE (.ite (isPInf64E (v# 1)) (.f64 0x3ff0000000000000) (.f64 0xbff0000000000000))
    (.ite (isZero64E (v# 0)) (v# 0) <|
     .ite (isFin64E (v# 0))
      (zeroOf64E (.mul64 (call1 s upE) (call1 c (v# 0)))) (.f64 0))

/-- `u` NaN. -/
def nanXE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x NaN: NaN, but im = y where y = +-0.") <|
  pairE (.f64 0x7ff8000000000000) (.ite (isZero64E (v# 0)) (v# 0) (.f64 0x7ff8000000000000))

/-- `tanh (π(u + iv))` from `sinpi`, `cospi`, `sinh` and `cosh`. -/
def body (s c sh ch : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 1)) (.ite (isFin64E (v# 0)) (mainE s c sh ch) yE)
    (.ite (isInf64E (v# 1)) (infE s c) nanXE)

end

variable (s c : Mathri.Pi.CertifiedPi64) (sh : Mathri.Sinh.CertifiedSinhCR)
  (ch : Mathri.Sinh.CertifiedCoshCR)

/-- `tanh (π(u + iv))`. -/
def tanhFn : IR.Fn2DI := ⟨"mathri_ctanhpi_pe5", body s.fn c.fn sh.fn ch.fn⟩

/-! ## The program, arm by arm -/

section
variable {s c sh ch} {x y : Binary64}

/-- The arguments, as the body sees them. -/
def env (x y : Binary64) : IR.Env [.f64, .f64] := .cons y (.cons x .nil)

private theorem note_ev {Γ : List IR.Ty} {t : IR.Ty} {n : IR.Note} {b : IR.Exp Γ t} {ρ : IR.Env Γ} :
    (IR.Exp.note n b).eval ρ = b.eval ρ := rfl

theorem ite_t {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

theorem ite_f {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : ¬ b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

theorem let_eval {nm : String} {Γ : List IR.Ty} {a t : IR.Ty} (e : IR.Exp Γ a)
    (b : IR.Exp (a :: Γ) t) (ρ : IR.Env Γ) :
    (IR.Exp.let_ nm e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

/-- A pair of a body's results. -/
def two (r : Binary64 × Binary64 × Unit) : Binary64 × Binary64 := (r.1, r.2.1)

theorem run_eq : (tanhFn s c sh ch).run x y =
    two ((body s.fn c.fn sh.fn ch.fn).eval (env x y)) := rfl

theorem pair_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    two ((IR.pairE a b).eval ρ) = (a.eval ρ, b.eval ρ) := rfl

theorem run_y (hx : Fin64 x) (hy : ¬ Fin64 y) :
    (tanhFn s c sh ch).run x y = two (yE.eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 hx),
    ite_f (fun h => hy ((IR.isFin64E_iff (env x y) (v# 0)).1 h))]

theorem run_main (hx : Fin64 x) (hy : Fin64 y) :
    (tanhFn s c sh ch).run x y = two ((mainE s.fn c.fn sh.fn ch.fn).eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 hx),
    ite_t ((IR.isFin64E_iff (env x y) (v# 0)).2 hy)]

theorem run_inf (hx : Inf64 x) :
    (tanhFn s c sh ch).run x y = two ((infE s.fn c.fn).eval (env x y)) := by
  have hf : ¬ Fin64 x := by rcases hx with rfl | rfl <;> decide
  rw [run_eq, body, ite_f (fun h => hf ((IR.isFin64E_iff (env x y) (v# 1)).1 h)),
    ite_t ((IR.isInf64E_iff (env x y) (v# 1)).2 hx)]

theorem run_nan (hx : NaN64 x) :
    (tanhFn s c sh ch).run x y = two (nanXE.eval (env x y)) := by
  have hi : ¬ (x = F64.inf64 ∨ x = F64.ninf64) := by
    intro h; revert hx; rcases h with rfl | rfl <;> unfold NaN64 <;> decide
  rw [run_eq, body, ite_f (fun h => F64.nan_not_fin hx ((IR.isFin64E_iff (env x y) (v# 1)).1 h)),
    ite_f (fun h => hi ((IR.isInf64E_iff (env x y) (v# 1)).1 h))]


private theorem signE_ev {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    (signE a b).eval ρ = signF (a.eval ρ) (b.eval ρ) := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

private theorem zero_iff {Γ : List IR.Ty} {a : IR.Exp Γ .f64} {ρ : IR.Env Γ} {z : Binary64}
    (h : a.eval ρ = z) : (IR.isZero64E a).eval ρ = true ↔ Fin64 z ∧ val z = 0 := by
  subst h; exact IR.isZero64E_iff ρ a

private theorem abs_ev {Γ : List IR.Ty} {a : IR.Exp Γ .f64} {ρ : IR.Env Γ} (h : Fin64 (a.eval ρ)) :
    Fin64 ((signE a a).eval ρ) ∧ val ((signE a a).eval ρ) = |val (a.eval ρ)| := by
  rw [signE_ev]; exact signF_abs h

private theorem lt_ev {Γ : List IR.Ty} {a b : IR.Exp Γ .f64} {ρ : IR.Env Γ} (ha : Fin64 (a.eval ρ))
    (hb : Fin64 (b.eval ρ)) :
    (IR.Exp.lt64 a b).eval ρ = true ↔ val (a.eval ρ) < val (b.eval ρ) :=
  decide_eq_true_iff.trans (F64.lt_iff ha hb)

private theorem mul_ev {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    (IR.Exp.mul64 a b).eval ρ = a.eval ρ * b.eval ρ := rfl
private theorem div_ev {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    (IR.Exp.div64 a b).eval ρ = a.eval ρ / b.eval ρ := rfl
private theorem add_ev {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    (IR.Exp.add64 a b).eval ρ = a.eval ρ + b.eval ρ := rfl
private theorem const_ev {Γ : List IR.Ty} (w : Nat) (ρ : IR.Env Γ) :
    (IR.Exp.f64 w).eval ρ = d64 w := rfl

private theorem lt_abs {Γ : List IR.Ty} {a : IR.Exp Γ .f64} {ρ : IR.Env Γ} {u : Binary64} {w : Nat}
    {r : ℝ} (ha : a.eval ρ = u) (hu : Fin64 u) (hw : Fin64 (d64 w) ∧ val (d64 w) = r) :
    (IR.Exp.lt64 (.f64 w) (signE a a)).eval ρ = true ↔ r < |val u| := by
  subst ha
  obtain ⟨f, v⟩ := abs_ev hu
  rw [lt_ev (by rw [const_ev]; exact hw.1) f, v, const_ev, hw.2]

private theorem abs_lt {Γ : List IR.Ty} {a : IR.Exp Γ .f64} {ρ : IR.Env Γ} {u : Binary64} {w : Nat}
    {r : ℝ} (ha : a.eval ρ = u) (hu : Fin64 u) (hw : Fin64 (d64 w) ∧ val (d64 w) = r) :
    (IR.Exp.lt64 (signE a a) (.f64 w)).eval ρ = true ↔ |val u| < r := by
  subst ha
  obtain ⟨f, v⟩ := abs_ev hu
  rw [lt_ev f (by rw [const_ev]; exact hw.1), v, const_ev, hw.2]

private theorem expect_ev {Γ : List IR.Ty} (a : IR.Exp Γ .bool) (b : Bool) (ρ : IR.Env Γ) :
    (IR.Exp.expect a b).eval ρ = a.eval ρ := rfl

theorem zero_spec : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := F64.of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem c20_spec : Fin64 (d64 0x4034000000000000) ∧ val (d64 0x4034000000000000) = 20 := by
  have := F64.of_decodes (w := 0x4034000000000000) (q := 20) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

theorem c30_spec : Fin64 (d64 0x3e10000000000000) ∧
    val (d64 0x3e10000000000000) = 2 ^ (-30 : ℤ) := by
  have := F64.of_decodes (w := 0x3e10000000000000) (q := 1 / 2 ^ 30) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- `±1` with the sign of `x`. -/
def oneF (x : Binary64) : Binary64 :=
  if decide (x < d64 0) = true then d64 0xbff0000000000000 else d64 0x3ff0000000000000

private theorem oneE_eval {Γ : List IR.Ty} (a : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    (oneE a).eval ρ = oneF (a.eval ρ) := rfl

/-- `z` at a zero, else `w`. -/
noncomputable def oz (z w : Binary64) : Binary64 := if val z = 0 then z else w

theorem oz_t {z w : Binary64} (h : val z = 0) : oz z w = z := ite_eq_left h
theorem oz_f {z w : Binary64} (h : ¬ val z = 0) : oz z w = w := ite_eq_right h

private theorem oz_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ)
    (h : Fin64 (a.eval ρ)) : (ozE a b).eval ρ = oz (a.eval ρ) (b.eval ρ) := by
  unfold oz
  by_cases h0 : val (a.eval ρ) = 0
  · rw [ite_eq_left h0]; exact ite_t ((IR.isZero64E_iff ρ a).2 ⟨h, h0⟩)
  · rw [ite_eq_right h0]; exact ite_f (fun h' => h0 ((IR.isZero64E_iff ρ a).1 h').2)

/-- The context below `sin πv` and `cos πv`. -/
private def env4 (S C : Binary64) (x y : Binary64) : IR.Env [.f64, .f64, .f64, .f64] :=
  .cons (t := .f64) C (.cons (t := .f64) S (env x y))

/-- The context of the last step. -/
private def env9 (Sh Ch S0 l p : Binary64) (S C : Binary64) (x y : Binary64) :
    IR.Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] :=
  .cons (t := .f64) Sh (.cons (t := .f64) Ch (.cons (t := .f64) S0 (.cons (t := .f64) l
    (.cons (t := .f64) p (env4 S C x y)))))

private theorem main_eval : (mainE s.fn c.fn sh.fn ch.fn).eval (env x y) =
    (IR.Exp.ite atPole poleE (.ite (.expect (.lt64 (.f64 0x406bc00000000000) (signE (v# 3) (v# 3))) false)
      farE (nearE sh.fn ch.fn))).eval (env4 (s.fn.run y) (c.fn.run y) x y) := by
  rw [mainE, note_ev, let_eval, let_eval]; rfl

private theorem pole_iff (S C : Binary64) (hx : Fin64 x) :
    atPole.eval (env4 S C x y) = true ↔ val x = 0 ∧ Fin64 C ∧ val C = 0 := by
  have h1 := IR.isZero64E_iff (env4 S C x y) (v# 3)
  have h2 := IR.isZero64E_iff (env4 S C x y) (v# 0)
  unfold atPole
  by_cases h : val x = 0
  · rw [ite_t (h1.2 ⟨hx, h⟩)]
    exact h2.trans ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · rw [ite_f (fun h' => h (h1.1 h').2)]
    exact ⟨fun h' => absurd h' (by exact Bool.false_ne_true), fun h' => absurd h'.1 h⟩

theorem run_pole (hx : Fin64 x) (hy : Fin64 y)
    (h : val x = 0 ∧ Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0) :
    (tanhFn s c sh ch).run x y =
      (x, if decide (s.fn.run y < d64 0) = true then F64.ninf64 else F64.inf64) := by
  rw [run_main hx hy, main_eval, ite_t ((pole_iff _ _ hx).2 h), poleE, note_ev, pair_eval]
  rfl

private theorem far_iff (S C : Binary64) (hx : Fin64 x) :
    (IR.Exp.expect (.lt64 (.f64 0x406bc00000000000) (signE (v# 3) (v# 3))) false).eval (env4 S C x y) =
      true ↔ 222 < |val x| := by
  rw [expect_ev]; exact lt_abs rfl hx c222_spec

theorem run_far (hx : Fin64 x) (hy : Fin64 y) (h : 222 < |val x|) :
    (tanhFn s c sh ch).run x y = (oneF x, oz y (s.fn.run y * c.fn.run y * d64 1)) := by
  rw [run_main hx hy, main_eval, ite_f (fun h' => by
    have := ((pole_iff _ _ hx).1 h').1; rw [this, abs_zero] at h; norm_num at h),
    ite_t ((far_iff _ _ hx).2 h), farE, note_ev, pair_eval, oneE_eval,
    oz_eval _ _ _ (by exact hy), mul_ev, mul_ev,
    const_ev]
  rfl

private theorem let_ev {nm : String} {Γ : List IR.Ty} {t t' : IR.Ty} {e : IR.Exp Γ t}
    {b : IR.Exp (t :: Γ) t'}
    {ρ : IR.Env Γ} {w : t.denote} (h : e.eval ρ = w) :
    (IR.Exp.let_ nm e b).eval ρ = b.eval (.cons w ρ) := by
  subst h; rfl

private theorem lt_ite {Γ : List IR.Ty} {t : IR.Ty} {a b : IR.Exp Γ .f64} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} : (IR.Exp.ite (.lt64 a b) p q).eval ρ =
      if a.eval ρ < b.eval ρ then p.eval ρ else q.eval ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]

private theorem near_ev' (p l Z S C : Binary64) (hp : piH * x = p)
    (hl : l = F64.dkP piH x p + piL * x)
    (hS : Z = if signF x x < c16th then sh.fn.run p else sh.fn.run p + ch.fn.run p * l) :
    (nearE sh.fn ch.fn).eval (env4 S C x y) =
    (IR.Exp.ite (.lt64 (.f64 0x4034000000000000) (signE (v# 8) (v# 8))) midE lowE).eval
      (env9 Z (ch.fn.run p) (sh.fn.run p) l p S C x y) := by
  refine (let_ev (w := p) (by rw [mul_ev]; exact hp)).trans ?_
  refine (let_ev (w := l)
    (by rw [add_ev, hl]; exact congrArg (· + piL * x) (F64.dkPCall_eval _ _ _ _ _))).trans ?_
  refine (let_ev (w := sh.fn.run p) rfl).trans ?_
  refine (let_ev (w := ch.fn.run p) rfl).trans ?_
  have e : (IR.Exp.ite (.lt64 (signE (v# 7) (v# 7)) (.f64 0x3fb0000000000000)) (v# 1)
      (.add64 (v# 1) (.mul64 (v# 0) (v# 2)))).eval
        (.cons (t := .f64) (ch.fn.run p) (.cons (t := .f64) (sh.fn.run p)
          (.cons (t := .f64) l (.cons (t := .f64) p (env4 S C x y))))) = Z := by
    rw [lt_ite, signE_ev, add_ev, mul_ev, const_ev, hS]; rfl
  refine (let_ev (w := Z) e).trans ?_
  rfl

/-- Below `222`: the last step, on `sinhF` and the parts of `coshF`. -/
private theorem near_eval (S C : Binary64) : (nearE sh.fn ch.fn).eval (env4 S C x y) =
    (IR.Exp.ite (.lt64 (.f64 0x4034000000000000) (signE (v# 8) (v# 8))) midE lowE).eval
      (env9 (sinhF sh.fn.run ch.fn.run x) (ch.fn.run (piH * x)) (sh.fn.run (piH * x)) (lowF x) (piH * x)
        S C x y) :=
  near_ev' (piH * x) (lowF x) (sinhF sh.fn.run ch.fn.run x) S C rfl (by unfold lowF; rfl)
    (by unfold sinhF; rfl)

/-- The context below `D`. -/
private def env10 (D Z A B l p S C : Binary64) (x y : Binary64) :
    IR.Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] :=
  .cons (t := .f64) D (env9 Z A B l p S C x y)

private theorem c_iff (D Z A B l p S C : Binary64) :
    (IR.isZero64E (v# 6)).eval (env10 D Z A B l p S C x y) = true ↔ Fin64 C ∧ val C = 0 :=
  zero_iff rfl

private theorem mid_iff (Z A B l p S C : Binary64) (hx : Fin64 x) :
    (IR.Exp.lt64 (.f64 0x4034000000000000) (signE (v# 8) (v# 8))).eval (env9 Z A B l p S C x y) =
      true ↔ 20 < |val x| := by
  exact lt_abs rfl hx c20_spec

theorem run_mid (hx : Fin64 x) (hy : Fin64 y) (h1 : 20 < |val x|) (h2 : ¬ 222 < |val x|) :
    (tanhFn s c sh ch).run x y = (oneF x, oz y (s.fn.run y * c.fn.run y /
      sinhF sh.fn.run ch.fn.run x / sinhF sh.fn.run ch.fn.run x)) := by
  rw [run_main hx hy, main_eval, ite_f (fun h' => by
    have := ((pole_iff _ _ hx).1 h').1; rw [this, abs_zero] at h1; norm_num at h1),
    ite_f (fun h => h2 ((far_iff _ _ hx).1 h)), near_eval,
    ite_t ((mid_iff _ _ _ _ _ _ _ hx).2 h1), midE, note_ev, pair_eval, oneE_eval, oz_eval _ _ _ (by exact hy),
    div_ev, div_ev, mul_ev]
  rfl

private theorem low_eval (Z A B l p S C : Binary64) : lowE.eval (env9 Z A B l p S C x y) =
    (IR.Exp.ite (.expect (.lt64 (signE (v# 9) (v# 9)) (.f64 0x3e10000000000000)) false)
    (.ite (IR.isZero64E (v# 6))
      (IR.pairE (.mul64 (.div64 (.f64 0x3fd45f306dc9c883) (.mul64 (v# 9) (.f64 0x4630000000000000)))
          (.f64 0x4630000000000000))
        (.mul64 (v# 7) (v# 6)))
      (IR.pairE (ozE (v# 9) (.mul64 (.div64 (.f64 0x400921fb54442d18) (v# 0)) (v# 9)))
        (ozE (v# 8) (.div64 (.mul64 (v# 7) (v# 6)) (v# 0)))))
    (IR.pairE (.div64 (.mul64 (v# 1) (.add64 (v# 2) (.mul64 (v# 3) (v# 4)))) (v# 0))
      (ozE (v# 8) (.div64 (.mul64 (v# 7) (v# 6)) (v# 0))))).eval
      (env10 (Z * Z + C * C) Z A B l p S C x y) := by
  rw [lowE, note_ev, note_ev, let_eval]; rfl

private theorem tiny_iff (D Z A B l p S C : Binary64) (hx : Fin64 x) :
    (IR.Exp.expect (.lt64 (signE (v# 9) (v# 9)) (.f64 0x3e10000000000000)) false).eval
      (env10 D Z A B l p S C x y) = true ↔ |val x| < 2 ^ (-30 : ℤ) := by
  rw [expect_ev]; exact abs_lt rfl hx c30_spec

private theorem run_low (hx : Fin64 x) (hy : Fin64 y)
    (h : ¬ (val x = 0 ∧ Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0)) (h1 : ¬ 20 < |val x|) :
    (tanhFn s c sh ch).run x y = two (lowE.eval (env9 (sinhF sh.fn.run ch.fn.run x)
      (ch.fn.run (piH * x)) (sh.fn.run (piH * x)) (lowF x) (piH * x) (s.fn.run y) (c.fn.run y) x y)) := by
  rw [run_main hx hy, main_eval, ite_f (fun h' => h ((pole_iff _ _ hx).1 h')),
    ite_f (fun h => h1 (lt_trans (by norm_num) ((far_iff _ _ hx).1 h))), near_eval,
    ite_f (fun h => h1 ((mid_iff _ _ _ _ _ _ _ hx).1 h))]

private theorem low_coth (Z A B l p S C : Binary64) (hx : Fin64 x) (h2 : |val x| < 2 ^ (-30 : ℤ))
    (hc : Fin64 C ∧ val C = 0) : two (lowE.eval (env9 Z A B l p S C x y)) =
      (d64 0x3fd45f306dc9c883 / (x * d64 0x4630000000000000) * d64 0x4630000000000000, S * C) := by
  rw [low_eval, ite_t ((tiny_iff _ _ _ _ _ _ _ _ hx).2 h2), ite_t ((c_iff _ _ _ _ _ _ _ _).2 hc),
    pair_eval]
  rfl

private theorem low_tiny (Z A B l p S C : Binary64) (hx : Fin64 x) (hy : Fin64 y)
    (h2 : |val x| < 2 ^ (-30 : ℤ)) (hc : ¬ (Fin64 C ∧ val C = 0)) :
    two (lowE.eval (env9 Z A B l p S C x y)) =
      (oz x (d64 0x400921fb54442d18 / (Z * Z + C * C) * x), oz y (S * C / (Z * Z + C * C))) := by
  rw [low_eval, ite_t ((tiny_iff _ _ _ _ _ _ _ _ hx).2 h2),
    ite_f (fun h => hc ((c_iff _ _ _ _ _ _ _ _).1 h)), pair_eval, oz_eval _ _ _ (by exact hx),
    oz_eval _ _ _ (by exact hy)]
  rfl

private theorem low_near (Z A B l p S C : Binary64) (hx : Fin64 x) (hy : Fin64 y)
    (h2 : ¬ |val x| < 2 ^ (-30 : ℤ)) : two (lowE.eval (env9 Z A B l p S C x y)) =
      (Z * (A + B * l) / (Z * Z + C * C), oz y (S * C / (Z * Z + C * C))) := by
  rw [low_eval, ite_f (fun h => h2 ((tiny_iff _ _ _ _ _ _ _ _ hx).1 h)), pair_eval,
    oz_eval _ _ _ (by exact hy)]
  rfl

theorem run_coth (hx : Fin64 x) (hy : Fin64 y) (h0 : val x ≠ 0) (h1 : ¬ 20 < |val x|)
    (h2 : |val x| < 2 ^ (-30 : ℤ)) (hc : Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0) :
    (tanhFn s c sh ch).run x y = (cothF x, s.fn.run y * c.fn.run y) := by
  rw [run_low hx hy (fun h => h0 h.1) h1, low_coth _ _ _ _ _ _ _ hx h2 hc]
  unfold cothF invPi cUp; rfl

theorem run_tiny (hx : Fin64 x) (hy : Fin64 y) (h1 : ¬ 20 < |val x|)
    (h2 : |val x| < 2 ^ (-30 : ℤ)) (hc : ¬ (Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0)) :
    (tanhFn s c sh ch).run x y = (oz x (piH / dF sh.fn.run ch.fn.run c.fn.run x y * x),
      oz y (s.fn.run y * c.fn.run y / dF sh.fn.run ch.fn.run c.fn.run x y)) := by
  rw [run_low hx hy (fun h => hc h.2) h1, low_tiny _ _ _ _ _ _ _ hx hy h2 hc]
  unfold dF piH; rfl

theorem run_near (hx : Fin64 x) (hy : Fin64 y) (h1 : ¬ 20 < |val x|)
    (h2 : ¬ |val x| < 2 ^ (-30 : ℤ)) :
    (tanhFn s c sh ch).run x y =
      (sinhF sh.fn.run ch.fn.run x * coshF sh.fn.run ch.fn.run x / dF sh.fn.run ch.fn.run c.fn.run x y,
      oz y (s.fn.run y * c.fn.run y / dF sh.fn.run ch.fn.run c.fn.run x y)) := by
  have h : ¬ (val x = 0 ∧ Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0) := fun h => h2 (by
    rw [h.1, abs_zero]; positivity)
  rw [run_low hx hy h h1, low_near _ _ _ _ _ _ _ hx hy h2]
  unfold dF coshF; rfl

theorem upE_eval : upE.eval (env x y) = upF y := by
  rw [upE, note_ev, lt_ite, signE_ev, mul_ev, const_ev]; rfl

end

end Mathri.Complex.Tanpi.F64.PE5
