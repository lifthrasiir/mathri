/-
Horner's rule in binary32 without FMA: each step `fl(fl(s·q) + c)` rounds twice. Its error bound
`hornerME` is an explicit real function of `S` (with `|s - S| ≤ es`), as `Mathri.Kernel.hornerE`
is for the FMA steps; a kernel instance checks its inequalities with `interval`.
-/
module

public import Mathri.Sin.F32.OddPoly
public import Mathri.IR
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Sinh.NoFma

open Mathri.F32 Mathri.Kernel Mathri.IR FloatLib.Floats

/-- `c + s·(d + s·(…))`, coefficients from the lowest degree, a product and a sum per step. -/
def hornerM (s : Binary32) : Binary32 → List Binary32 → Binary32
  | c, [] => c
  | c, d :: ds => s * hornerM s d ds + c

/-- The error of the product `s·q` before rounding, when `q` is within `E` of `Q`. -/
noncomputable def mD (S es E Q : ℝ) : ℝ := (|S| + es) * E + es * |Q|

/-- The error of the rounded product. -/
noncomputable def mD' (S es E Q : ℝ) : ℝ := mD S es E Q + u * (|S * Q| + mD S es E Q) + η

/-- A bound on the error of `hornerM` when `|s - S| ≤ es`. -/
noncomputable def hornerME (S es : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | c, d :: ds =>
    mD' S es (hornerME S es d ds) (hornerR S d ds) +
      u * (|S * hornerR S d ds + c| + mD' S es (hornerME S es d ds) (hornerR S d ds)) + η

/-- No step of `hornerM` overflows. -/
def hornerMSafe (S es : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | c, d :: ds => hornerMSafe S es d ds ∧
      |S * hornerR S d ds| + mD S es (hornerME S es d ds) (hornerR S d ds) ≤ 2 ^ (127 : ℤ) ∧
      |S * hornerR S d ds + c| + mD' S es (hornerME S es d ds) (hornerR S d ds) ≤ 2 ^ (127 : ℤ)

theorem add_err32 {a b : Binary32} (h : Fin32 (a + b)) :
    |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η := by
  rw [add_val h]; exact round_err _

theorem mD_nonneg {S es E Q : ℝ} (hes : 0 ≤ es) (hE : 0 ≤ E) : 0 ≤ mD S es E Q := by
  unfold mD; positivity

theorem hornerME_nonneg (S es : ℝ) (hes : 0 ≤ es) :
    ∀ (c : ℝ) (cs : List ℝ), 0 ≤ hornerME S es c cs
  | _, [] => le_refl _
  | c, d :: ds => by
    have := mD_nonneg (S := S) (Q := hornerR S d ds) hes (hornerME_nonneg S es hes d ds)
    unfold hornerME mD'
    have : (0 : ℝ) ≤ η := by positivity
    have : (0 : ℝ) ≤ u := by positivity
    positivity

/-- One step: `fl(fl(s·q) + c)` against `S·Q + c`. -/
theorem mstep {s q c : Binary32} {S es E Q : ℝ} (hs : Fin32 s) (hq : Fin32 q) (hc : Fin32 c)
    (hes : |val s - S| ≤ es) (he : |val q - Q| ≤ E)
    (h1 : |S * Q| + mD S es E Q ≤ 2 ^ (127 : ℤ))
    (h2 : |S * Q + val c| + mD' S es E Q ≤ 2 ^ (127 : ℤ)) :
    Fin32 (s * q + c) ∧
      |val (s * q + c) - (S * Q + val c)| ≤
        mD' S es E Q + u * (|S * Q + val c| + mD' S es E Q) + η := by
  have hu : (0 : ℝ) ≤ u := by positivity
  have hE0 : 0 ≤ E := (abs_nonneg _).trans he
  have hes0 : 0 ≤ es := (abs_nonneg _).trans hes
  have hsS : |val s| ≤ |S| + es := by
    have := abs_sub_abs_le_abs_sub (val s) S; linarith only [this, hes]
  -- the exact product
  have hD : |val s * val q - S * Q| ≤ mD S es E Q := by
    have e : val s * val q - S * Q = val s * (val q - Q) + (val s - S) * Q := by ring
    rw [e]; unfold mD
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hsS he (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hes (abs_nonneg _))
  have hpz : |val s * val q| ≤ |S * Q| + mD S es E Q := by
    have := abs_sub_abs_le_abs_sub (val s * val q) (S * Q); linarith only [this, hD]
  have hpf : Fin32 (s * q) := mul_fin hs hq (hpz.trans h1)
  have hp := mul_err hpf
  have hD' : |val (s * q) - S * Q| ≤ mD' S es E Q := by
    unfold mD'
    have k := abs_sub_le (val (s * q)) (val s * val q) (S * Q)
    have k2 := mul_le_mul_of_nonneg_left hpz hu
    linarith only [k, hp, hD, k2]
  -- the sum
  have hsz : |val (s * q) + val c| ≤ |S * Q + val c| + mD' S es E Q := by
    have := abs_sub_abs_le_abs_sub (val (s * q) + val c) (S * Q + val c)
    have e : val (s * q) + val c - (S * Q + val c) = val (s * q) - S * Q := by ring
    rw [e] at this; linarith only [this, hD']
  have hf : Fin32 (s * q + c) := add_fin hpf hc (hsz.trans h2)
  refine ⟨hf, ?_⟩
  have ha := add_err32 hf
  have k := abs_sub_le (val (s * q + c)) (val (s * q) + val c) (S * Q + val c)
  have e : val (s * q) + val c - (S * Q + val c) = val (s * q) - S * Q := by ring
  rw [e] at k
  have k2 := mul_le_mul_of_nonneg_left hsz hu
  linarith only [k, ha, hD', k2]

theorem hornerM_spec (s : Binary32) (S es : ℝ) (hs : Fin32 s) (hes : |val s - S| ≤ es) :
    ∀ (c : Binary32) (cs : List Binary32), Fin32 c → (∀ d ∈ cs, Fin32 d) →
      hornerMSafe S es (val c) (cs.map val) →
      Fin32 (hornerM s c cs) ∧
        |val (hornerM s c cs) - hornerR S (val c) (cs.map val)| ≤
          hornerME S es (val c) (cs.map val)
  | c, [], hc, _, _ => ⟨hc, by simp [hornerM, hornerR, hornerME]⟩
  | c, d :: ds, hc, hcs, hsafe => by
    obtain ⟨hsafe', h1, h2⟩ := hsafe
    obtain ⟨hq, he⟩ := hornerM_spec s S es hs hes d ds (hcs d (by simp))
      (fun e he => hcs e (by simp [he])) hsafe'
    simp only [List.map_cons, hornerM, hornerR, hornerME]
    exact mstep hs hq hc hes he h1 h2

/-- Horner's rule in `s` (variable 0) without FMA, from the coefficient words. -/
def hornerMIR {Γ : List Ty} : Nat → List Nat → Exp (.f32 :: Γ) .f32
  | c, [] => .f32 c
  | c, d :: ds => .add (.mul (v# 0) (hornerMIR d ds)) (.f32 c)

theorem hornerMIR_eval {Γ : List Ty} (pool : Nat → Binary32) (s : Binary32) (ρ : Env Γ) :
    ∀ (c : Nat) (cs : List Nat),
      (hornerMIR c cs).evalP pool (.cons s ρ) = hornerM s (pool c) (cs.map pool)
  | _, [] => rfl
  | c, d :: ds => by
    simp only [hornerMIR, Exp.evalP, Env.get, hornerM, List.map_cons]
    rw [hornerMIR_eval pool s ρ d ds]

end Mathri.Sinh.NoFma
