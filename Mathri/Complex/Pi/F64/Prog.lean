/-
The programs of `sinh(π(u + iv))` and `cosh(π(u + iv))` in binary64 and the values they compute.
-/
module

public import Mathri.Complex.Pi.F64.Far

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-! ## The programs -/

/-- `u` and `v` are finite and in `[v, u]`; `o` for `sinh`, whose real part is odd in `u`. -/
def cutE : Exp [.f64, .f64] .f64 := clampE 0x407e000000000000 0xc07e000000000000 (v# 1)

/-- `|v| < 2^-900`. -/
def tinyE {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .bool :=
  .lt64 (signE v v) (.f64 0x07b0000000000000)

/-- The last step for `|u| ≤ 222`, in `[k, s, c, l, p, a]`. -/
def smallE (o : Bool) (sh ch : Fn1D) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "S0" (call1 sh (v# 4)) (.let_ "C0" (call1 ch (v# 5))
    -- [C₀, S₀, k, s, c, l, p, a]
    (.let_ "S" (.ite (.lt64 (signE (v# 7) (v# 7)) (.f64 0x3fb0000000000000)) (v# 1)
        (.add64 (v# 1) (.mul64 (v# 0) (v# 5))))
      (.let_ "C" (.add64 (v# 1) (.mul64 (v# 2) (v# 6)))
        -- [C, S, C₀, S₀, k, s, c, l, p, a]
        (if o then pairE (.mul64 (v# 1) (v# 6)) (.mul64 (.mul64 (v# 0) (v# 5)) (v# 4))
          else pairE (.mul64 (v# 0) (v# 6)) (.mul64 (.mul64 (v# 1) (v# 5)) (v# 4))))))

/-- The last step for `|u| > 222`, in `[k, s, c, l, p, a]`. -/
def farE (o : Bool) (e : Fn1D) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "A" (call1 e (.f64 0x4079000000000000))
    (.let_ "B0" (call1 e (.sub64 (signE (v# 5) (v# 5)) (.f64 0x4089000000000000)))
      -- [B₀, A, k, s, c, l, p, a]
      (.let_ "B" (.add64 (v# 0) (.mul64 (v# 0) (signE (v# 7) (v# 5))))
        (.let_ "H" (.mul64 (v# 2) (.f64 0x3fe0000000000000))
          -- [H, B, B₀, A, k, s, c, l, p, a]
          (pairE
            (.mul64 (.mul64 (.mul64 (if o then signE (v# 9) (v# 6) else v# 6) (v# 3)) (v# 1)) (v# 0))
            (.mul64 (.mul64 (.mul64 (if o then v# 5 else signE (v# 9) (v# 5)) (v# 3)) (v# 1))
              (.mul64 (v# 0) (v# 4)))))))

/-- `sinh(π(u + iv))` (`o`) or `cosh(π(u + iv))` for finite `u = v# 1` and `v = v# 0`; `s` is `sinpi`, `c`
is `cospi` and `e` is `exp`. -/
def mainPi64 (o : Bool) (sh ch s c e : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "" cutE (.let_ "" (.mul64 (.f64 0x400921fb54442d18) (v# 0))
    (.let_ "" (.add64 (F64.dkPCall (.f64 0x400921fb54442d18) (v# 1) (v# 0))
        (.mul64 (.f64 0x3ca1a62633145c07) (v# 1)))
      (.let_ "" (call1 c (v# 3))
        (.let_ "" (call1 s (.ite (.expect (tinyE (v# 4)) false) (.mul64 (v# 4) (.f64 0x4630000000000000))
            (v# 4)))
          (.let_ "" (.ite (.expect (tinyE (v# 5)) false) (.f64 0x39b0000000000000) (.f64 0x3ff0000000000000))
            (.ite (.expect (.lt64 (.f64 0x406bc00000000000) (signE (v# 5) (v# 5))) false)
              (farE o e) (smallE o sh ch)))))))

/-- `sinh(π(u + iv))` where `u` or `v` is infinite or NaN; `s` and `c` are `sinpi` and `cospi`. -/
def sinhPiSpecial64 (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 0))
    (.ite (isZero64E (v# 0)) (pairE (v# 1) (v# 0))
      (.let_ "" (call1 c (v# 0)) (.let_ "" (call1 s (v# 1))
        (pairE (zmulE (v# 1) (v# 3)) (zmulE (v# 0) (.mul64 (v# 3) (v# 3)))))))
    (.let_ "" (.sub64 (v# 0) (v# 0))
      (pairE (.ite (isZero64E (v# 2)) (v# 2) (.ite (isFin64E (v# 2)) (v# 0) (v# 2))) (v# 0)))

/-- `cosh(π(u + iv))` where `u` or `v` is infinite or NaN. -/
def coshPiSpecial64 (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 0))
    (.ite (isZero64E (v# 0))
      (pairE (.mul64 (v# 1) (v# 1)) (.ite (isNeg64E (v# 1)) (.neg64 (v# 0)) (v# 0)))
      (.let_ "" (call1 c (v# 0)) (.let_ "" (call1 s (v# 1))
        (pairE (zmulE (v# 1) (.mul64 (v# 3) (v# 3))) (zmulE (v# 0) (v# 3))))))
    (.let_ "" (.sub64 (v# 0) (v# 0))
      (pairE (.ite (isFin64E (v# 2)) (v# 0) (.mul64 (v# 2) (v# 2)))
        (.ite (isZero64E (v# 2)) (v# 2) (v# 0))))

/-! ## Their values -/

private theorem signE_ev {Γ : List Ty} (a b : Exp Γ .f64) (ρ : Env Γ) :
    (signE a b).eval ρ = signF (a.eval ρ) (b.eval ρ) := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]
  rfl

private theorem let_ev {nm : String} {Γ : List Ty} {t t' : Ty} {e : Exp Γ t} {b : Exp (t :: Γ) t'} {ρ : Env Γ}
    {w : t.denote} (h : e.eval ρ = w) : (Exp.let_ nm e b).eval ρ = b.eval (.cons w ρ) := by
  subst h; rfl

private theorem lt_ev {Γ : List Ty} {t : Ty} {a b : Exp Γ .f64} {x y : Exp Γ t} {ρ : Env Γ} :
    (Exp.ite (.lt64 a b) x y).eval ρ = if a.eval ρ < b.eval ρ then x.eval ρ else y.eval ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]

private theorem ltx_ev {Γ : List Ty} {t : Ty} {a b : Exp Γ .f64} {x y : Exp Γ t} {ρ : Env Γ} {q : Bool} :
    (Exp.ite (.expect (.lt64 a b) q) x y).eval ρ =
      if a.eval ρ < b.eval ρ then x.eval ρ else y.eval ρ := by
  show (if decide _ = true then _ else _) = _
  simp only [decide_eq_true_iff]

section

variable {Γ : List Ty} (f : Fn1D) (a b : Exp Γ .f64) (ρ : Env Γ)

private theorem call_ev : (call1 f a).eval ρ = f.run (a.eval ρ) := rfl
private theorem sub_ev : (Exp.sub64 a b).eval ρ = a.eval ρ - b.eval ρ := rfl
private theorem add_ev : (Exp.add64 a b).eval ρ = a.eval ρ + b.eval ρ := rfl
private theorem mul_ev : (Exp.mul64 a b).eval ρ = a.eval ρ * b.eval ρ := rfl
private theorem pair_ev : ((pairE a b).eval ρ).1 = a.eval ρ ∧ ((pairE a b).eval ρ).2.1 = b.eval ρ :=
  ⟨rfl, rfl⟩

end

section

variable (o : Bool) (sh ch s c e : Fn1D) (u v : Binary64)

/-- The pairs of parts. -/
def smallF (a k s c : Binary64) : Binary64 × Binary64 :=
  if o then (sinhF sh.run ch.run a * c, coshF sh.run ch.run a * s * k)
  else (coshF sh.run ch.run a * c, sinhF sh.run ch.run a * s * k)

def farP (a k s c : Binary64) : Binary64 × Binary64 :=
  if o then (farF e.run a (signF a c) (e.run c400 * chalf), farF e.run a s (e.run c400 * chalf * k))
  else (farF e.run a c (e.run c400 * chalf), farF e.run a (signF a s) (e.run c400 * chalf * k))

/-- The environment of the last step. -/
private def envL (a p l k s c : Binary64) : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] :=
  .cons (t := .f64) k (.cons (t := .f64) s (.cons (t := .f64) c (.cons (t := .f64) l
    (.cons (t := .f64) p (.cons (t := .f64) a (env64 u v))))))

/-- A pair of IR as a pair. -/
private def out (r : Ty.denote (.tup [.f64, .f64])) : Binary64 × Binary64 := (r.1, r.2.1)

/-- The last steps for any `p` and `l`. -/
private theorem small_ev' (a p l k s c S C : Binary64)
    (hS : S = if signF a a < c16th then sh.run p else sh.run p + ch.run p * l)
    (hC : C = ch.run p + sh.run p * l) :
    out ((smallE o sh ch).eval (envL u v a p l k s c)) =
      if o then (S * c, C * s * k) else (C * c, S * s * k) := by
  refine (congrArg out (let_ev (w := sh.run p) rfl)).trans ?_
  refine (congrArg out (let_ev (w := ch.run p) rfl)).trans ?_
  refine (congrArg out (let_ev (w := S) (lt_ev.trans (by rw [signE_ev, hS]; rfl)))).trans ?_
  refine (congrArg out (let_ev (w := C) (by rw [hC]; rfl))).trans ?_
  cases o
  · simp only [Bool.false_eq_true, ite_false]; rfl
  · simp only [ite_true]; rfl

private theorem far_ev' (a p l k s c A B0 B H : Binary64) (hA : A = e.run c400)
    (h0 : B0 = e.run (signF p p - c800)) (hB : B = B0 + B0 * signF a l) (hH : H = A * chalf) :
    out ((farE o e).eval (envL u v a p l k s c)) =
      if o then (signF a c * A * B * H, s * A * B * (H * k))
      else (c * A * B * H, signF a s * A * B * (H * k)) := by
  refine (congrArg out (let_ev (w := A) (by rw [hA]; rfl))).trans ?_
  refine (congrArg out (let_ev (w := B0)
    (by rw [call_ev, sub_ev, signE_ev, h0]; rfl))).trans ?_
  refine (congrArg out (let_ev (w := B)
    (by rw [add_ev, mul_ev, signE_ev, hB]; rfl))).trans ?_
  refine (congrArg out (let_ev (w := H) (by rw [hH]; rfl))).trans ?_
  cases o
  · simp only [Bool.false_eq_true, ite_false]
    refine Prod.ext rfl ((pair_ev _ _ _).2.trans ?_)
    rw [mul_ev, mul_ev, mul_ev, signE_ev]; rfl
  · simp only [ite_true]
    refine Prod.ext ((pair_ev _ _ _).1.trans ?_) rfl
    rw [mul_ev, mul_ev, mul_ev, signE_ev]; rfl

/-- **What the main arm computes.** -/
theorem mainPi64_ev : ev64 u v (mainPi64 o sh ch s c e) =
    if c222 < signF (cutU u) (cutU u) then
      farP o e (cutU u) (downF v) (s.run (upF v)) (c.run v)
    else smallF o sh ch (cutU u) (downF v) (s.run (upF v)) (c.run v) := by
  show out ((mainPi64 o sh ch s c e).eval (env64 u v)) = _
  refine (congrArg out (let_ev (w := cutU u) (clampE_eval _ _ _ _))).trans ?_
  have hl : lowF (cutU u) = F64.dkP piH (cutU u) (piH * cutU u) + piL * cutU u := rfl
  have hS : sinhF sh.run ch.run (cutU u) = if signF (cutU u) (cutU u) < c16th then sh.run (piH * cutU u)
      else sh.run (piH * cutU u) + ch.run (piH * cutU u) * lowF (cutU u) := rfl
  have hC : coshF sh.run ch.run (cutU u) =
      ch.run (piH * cutU u) + sh.run (piH * cutU u) * lowF (cutU u) := rfl
  have hB : ∀ z h, farF e.run (cutU u) z h = z * e.run c400 *
      (e.run (signF (piH * cutU u) (piH * cutU u) - c800) +
        e.run (signF (piH * cutU u) (piH * cutU u) - c800) * signF (cutU u) (lowF (cutU u))) * h :=
    fun _ _ => rfl
  unfold smallF farP
  simp only [hB]
  generalize sinhF sh.run ch.run (cutU u) = S at hS ⊢
  generalize coshF sh.run ch.run (cutU u) = C at hC ⊢
  generalize lowF (cutU u) = l at hl hS hC ⊢
  generalize hp : piH * cutU u = p at hl hS hC ⊢
  generalize cutU u = a at hp hl hS hC ⊢
  refine (congrArg out (let_ev (w := p) (by rw [mul_ev]; exact hp))).trans ?_
  refine (congrArg out (let_ev (w := l)
    (by rw [add_ev, hl]; exact congrArg (· + piL * a) (F64.dkPCall_eval _ _ _ _ _)))).trans ?_
  refine (congrArg out (let_ev (w := c.run v) rfl)).trans ?_
  refine (congrArg out (let_ev (w := s.run (upF v))
    (by rw [call_ev, tinyE, ltx_ev, signE_ev]; rfl))).trans ?_
  refine (congrArg out (let_ev (w := downF v) (by rw [tinyE, ltx_ev, signE_ev]; rfl))).trans ?_
  refine (congrArg out ltx_ev).trans ((apply_ite out _ _ _).trans ?_)
  refine if_congr (by rw [signE_ev]; rfl) ?_ ?_
  · exact far_ev' o e u v a p l _ _ _ _ _ _ _ rfl rfl rfl rfl
  · exact small_ev' o sh ch u v a p l _ _ _ S C hS hC

end

end Mathri.Complex.Pi
